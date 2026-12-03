"""Reproducible Python/Rust verdict comparison; run with uv run python.

The generator and Python oracle are outside the Rust verifier's trust boundary.
Failures retain input bytes, policy and reports in --output for reproduction.
"""

from __future__ import annotations

import argparse
import contextlib
import copy
import gzip
import importlib
import io
import json
import pkgutil
import random
import runpy
import subprocess
from pathlib import Path
from typing import Any

from axiomweave import EXTENSIONAL_AXIOMS, Theory
from axiomweave.kernel import check_bundle, load_bundle
from axiomweave.kernel.certificate import bundle_hash, declaration_hash
from axiomweave.language.sharing import share

ROOT = Path(__file__).resolve().parents[1]


def encode(obj: Any) -> bytes:
    return json.dumps(obj, separators=(",", ":")).encode("ascii")


def rust_report(binary: Path, data: bytes, policy: dict[str, str]) -> dict[str, Any]:
    args = [str(binary), "-"]
    # Override the built-in policy by passing exact hashes. The verifier also supports
    # an empty policy for differential tests through the library-facing CLI option.
    args.append("--no-standard")
    for name, digest in sorted(policy.items()):
        args.extend(["--allow", f"{name}={digest}"])
    p = subprocess.run(args, input=data, capture_output=True, timeout=60, check=False)
    if p.returncode not in (0, 1):
        raise AssertionError(f"Rust verifier crashed ({p.returncode}): {p.stderr!r}")
    report = json.loads(p.stdout)
    assert (p.returncode == 0) == report["ok"]
    errors = [report.get("bundle_error"), *(r.get("error") for r in report["results"])]
    assert not any(e and e.get("code") == "E_INTERNAL" for e in errors), report
    return report


def signature(report: Any) -> Any:
    if isinstance(report, dict):
        return (
            report["bundle_ok"],
            report["ok"],
            [(r["name"], r["status"], tuple(r["axioms"])) for r in report["results"]],
        )
    return (
        report.bundle_ok,
        report.ok,
        [(r.name, r.status, tuple(r.axioms or ())) for r in report.results],
    )


def compare(binary: Path, data: bytes, policy: dict[str, str], output: Path, label: str) -> Any:
    py = check_bundle(data, policy)
    try:
        rs = rust_report(binary, data, policy)
    except (AssertionError, subprocess.TimeoutExpired, json.JSONDecodeError) as exc:
        output.mkdir(parents=True, exist_ok=True)
        (output / f"{label}.axwp").write_bytes(data)
        (output / f"{label}.policy.json").write_bytes(encode(policy))
        (output / f"{label}.failure.txt").write_text(str(exc), encoding="utf-8")
        raise

    # Rejected declarations have no derived dependency set to compare.
    def normalized(s: Any) -> Any:
        return s[0], s[1], [(n, t, a if t != "REJECTED" else ()) for n, t, a in s[2]]

    if normalized(signature(py)) != normalized(signature(rs)):
        output.mkdir(parents=True, exist_ok=True)
        stem = output / label
        Path(f"{stem}.axwp").write_bytes(data)
        Path(f"{stem}.policy.json").write_bytes(encode(policy))
        Path(f"{stem}.reports.json").write_text(
            json.dumps({"python": signature(py), "rust": rs}, indent=2), encoding="utf-8"
        )
        raise AssertionError(f"verdict mismatch: {stem}")
    return py


def theories() -> list[Theory]:
    import axiomweave.lib

    found: dict[str, Theory] = {}

    def collect(values: Any) -> None:
        for value in values:
            if isinstance(value, Theory):
                found[value.name] = value

    for module in pkgutil.walk_packages(axiomweave.lib.__path__, "axiomweave.lib."):
        collect(vars(importlib.import_module(module.name)).values())
    for path in sorted((ROOT / "examples").rglob("*.py")):
        with contextlib.redirect_stdout(io.StringIO()):
            collect(runpy.run_path(str(path)).values())
    return [found[n] for n in sorted(found)]


def rehash(b: Any) -> Any:
    # Repair references to changed earlier declarations, so fuzzing reaches inference.
    hashes: dict[str, str] = {}

    def refs(x: Any) -> None:
        if isinstance(x, dict):
            if (
                "rule" in x
                and "hash" in x
                and isinstance(x.get("name"), str)
                and x["name"] in hashes
            ):
                x["hash"] = hashes[x["name"]]
            for v in x.values():
                refs(v)
        elif isinstance(x, list):
            for v in x:
                refs(v)

    for d in b["declarations"]:
        if not isinstance(d, dict):
            continue
        refs(d)
        if isinstance(d.get("exists"), str) and d["exists"] in hashes:
            d["exists_hash"] = hashes[d["exists"]]
        d["hash"] = declaration_hash(d)
        if isinstance(d.get("name"), str):
            hashes[d["name"]] = d["hash"]
    b["bundle_hash"] = bundle_hash(b)
    return b


def mutate(b: Any, rng: random.Random) -> Any:
    b = copy.deepcopy(b)
    slots: list[tuple[Any, Any]] = []

    def visit(x: Any) -> None:
        if isinstance(x, dict):
            for k, v in x.items():
                if k not in ("hash", "bundle_hash"):
                    slots.append((x, k))
                    visit(v)
        elif isinstance(x, list):
            for k, v in enumerate(x):
                slots.append((x, k))
                visit(v)

    visit(b["declarations"])
    parent, key = rng.choice(slots)
    old = parent[key]
    op = rng.randrange(7)
    if op == 0:
        parent[key] = ["false"]
    elif op == 1:
        parent[key] = ["var", rng.randrange(8)]
    elif op == 2:
        parent[key] = rng.choice(["missing.name", "h", "prop", "eq_refl", "and_i"])
    elif op == 3:
        parent[key] = rng.randrange(6)
    elif op == 4 and isinstance(old, list):
        old.reverse()
    elif op == 5 and isinstance(old, dict):
        old["extra"] = "invalid"
    else:
        parent[key] = []
    return rehash(b)


def semantic_mutation(b: Any, rng: random.Random) -> Any:
    """Keep the encoding valid, so hash-repaired inputs reach logical checks."""
    b = copy.deepcopy(b)
    proofs: list[dict[str, Any]] = []

    def visit(x: Any) -> None:
        if isinstance(x, dict):
            if "rule" in x:
                proofs.append(x)
            for v in x.values():
                visit(v)
        elif isinstance(x, list):
            for v in x:
                visit(v)

    visit(b)
    if proofs and rng.randrange(2):
        node = rng.choice(proofs)
        if node["rule"] == "hyp":
            node["name"] = "missing_hypothesis"
        elif "term" in node:
            node["term"] = ["var", rng.choice([0, 1, 100, 2**80])]
        elif "hash" in node:
            node["hash"] = "sha256:" + "0" * 64
        else:
            node.clear()
            node.update(rule="hyp", name="missing_hypothesis")
    else:
        candidates = [d for d in b["declarations"] if d["kind"] == "theorem"]
        if candidates:
            rng.choice(candidates)["statement"] = ["false"]
    return rehash(b)


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=ROOT / "rust/axw-check/target/release/axw-check")
    p.add_argument("--output", type=Path, default=ROOT / "build/m15c")
    p.add_argument("--seed", type=int, default=1503)
    p.add_argument("--cases", type=int, default=1000)
    p.add_argument("--corpus", action="store_true", help="Export every library/example Theory")
    p.add_argument(
        "--replay-corpus", action="store_true", help="Recheck an already exported corpus"
    )
    args = p.parse_args()
    binary = args.binary.resolve()
    if not binary.exists() and binary.with_suffix(".exe").exists():
        binary = binary.with_suffix(".exe")
    args.output.mkdir(parents=True, exist_ok=True)
    corpus = args.output / "corpus"
    corpus.mkdir(exist_ok=True)
    policy = dict(EXTENSIONAL_AXIOMS)
    summary: dict[str, Any] = {"seed": args.seed, "fuzz_cases": args.cases, "theories": []}
    if args.corpus:
        for theory in theories():
            report = theory.check(allowed_axioms=EXTENSIONAL_AXIOMS)
            assert report.ok, (theory.name, report)
            path = theory.export(corpus / f"{theory.name}.axwp", format_version=1)
            data = path.read_bytes()
            b = load_bundle(data)
            for suffix, raw in [
                ("v1", data),
                ("v2", encode(share(b))),
                ("gzip", gzip.compress(encode(share(b)), mtime=0)),
            ]:
                compare(binary, raw, policy, args.output, f"{theory.name}-{suffix}")
            summary["theories"].append(
                {"name": theory.name, "declarations": len(b["declarations"])}
            )
            print(f"corpus {theory.name}: {len(b['declarations'])} declarations", flush=True)
    files = sorted(corpus.glob("*.axwp"))
    if args.replay_corpus:
        for path in files:
            b = load_bundle(path.read_bytes())
            shared = encode(share(b))
            for suffix, raw in [
                ("v1", encode(b)),
                ("v2", shared),
                ("gzip", gzip.compress(shared, mtime=0)),
            ]:
                compare(binary, raw, policy, args.output, f"{path.stem}-{suffix}")
            summary["theories"].append({"name": path.stem, "declarations": len(b["declarations"])})
            print(f"replay {path.stem}", flush=True)
    # Fuzz small complete bundles as well as all fragments from the real corpus.
    atom = ["atom", "P"]
    base = rehash(
        {
            "format": "axwp",
            "format_version": 1,
            "spec_version": "0.1",
            "kernel_version": "fuzz",
            "fragment": "L0",
            "theory": "fuzz.logic",
            "declarations": [
                {
                    "kind": "theorem",
                    "name": "fuzz.logic.id",
                    "statement": ["imp", atom, atom],
                    "axioms": [],
                    "proof": {
                        "rule": "imp_i",
                        "name": "h",
                        "hyp": atom,
                        "body": {"rule": "hyp", "name": "h"},
                    },
                }
            ],
        }
    )
    seeds = [base]
    kinds_seen: set[tuple[str, str]] = set()
    # Bound per-case cost while retaining every declaration kind in prefix bundles.
    for path in files:
        b = load_bundle(path.read_bytes())
        for index, decl in enumerate(b["declarations"]):
            key = (b["fragment"], decl["kind"])
            if key not in kinds_seen:
                kinds_seen.add(key)
                prefix = {**b, "declarations": copy.deepcopy(b["declarations"][: index + 1])}
                seeds.append(rehash(prefix))
        b["declarations"] = b["declarations"][: min(len(b["declarations"]), 40)]
        seeds.append(rehash(b))
    rng = random.Random(args.seed)
    counts = {"accepted": 0, "bundle_rejected": 0, "declaration_rejected": 0}
    for i in range(args.cases):
        seed = rng.choice(seeds)
        b = (
            mutate(seed, rng)
            if i % 5 == 0
            else semantic_mutation(seed, rng)
            if i % 5 in (1, 2)
            else seed
        )
        raw = encode(b)
        if i % 3 and all(isinstance(d, dict) for d in b["declarations"]):
            raw = encode(share(b))
        if i % 3 == 2:
            raw = gzip.compress(raw, mtime=0)
        if i % 5 == 3:
            cut = rng.randrange(len(raw) + 1)
            raw = raw[:cut] + bytes([rng.randrange(256)]) + raw[cut + 1 :]
        report = compare(binary, raw, policy, args.output, f"seed-{args.seed}-case-{i}")
        counts[
            "accepted"
            if report.ok
            else "declaration_rejected"
            if report.bundle_ok
            else "bundle_rejected"
        ] += 1
        if i % 100 == 0:
            print(f"fuzz {i}/{args.cases}", flush=True)
    summary["mismatches"] = 0
    summary["verdicts"] = counts
    summary["seed_kinds"] = sorted(kinds_seen)
    (args.output / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary), flush=True)


if __name__ == "__main__":
    main()
