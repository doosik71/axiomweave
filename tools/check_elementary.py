"""Reproduce M16 certificate, Rust and Lean checks with uv run python.

Generated certificates, Lean source and a machine-readable report stay in build/.
No external verifier's success is used as an AxiomWeave inference rule.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
from pathlib import Path
from typing import Any

from axiomweave import EXTENSIONAL_AXIOMS, Theory
from axiomweave.backends.lean import check_axioms, export_lean
from axiomweave.kernel import check_bundle, load_bundle
from axiomweave.lib.algebra.field import field
from axiomweave.lib.arithmetic.functions import function
from axiomweave.lib.numbers.analysis import analysis
from axiomweave.lib.numbers.elementary import elementary

ROOT = Path(__file__).resolve().parents[1]


def lean_chunks(text: str, limit: int = 2_000_000) -> list[str]:
    """Split only between declarations; every file imports its predecessor."""
    header, *blocks = text.strip().split("\n\n")
    chunks, current = [], []
    size = 0
    for block in blocks:
        length = len(block.encode("utf-8"))
        if current and size + length > limit:
            chunks.append("\n\n".join(current))
            current, size = [], 0
        current.append(block)
        size += length
    if current:
        chunks.append("\n\n".join(current))
    return [
        (f"import M16Part{i - 1:03}\n" if i else "") + header + "\n\n" + part + "\n"
        for i, part in enumerate(chunks)
    ]


def compile_lean(text: str, output: Path) -> str:
    executable = shutil.which("lean")
    if executable is None:
        raise RuntimeError("lean is required for --lean")
    directory = (output / "lean-parts").resolve()
    directory.mkdir(parents=True, exist_ok=True)
    environment = dict(os.environ)
    environment["LEAN_PATH"] = str(directory) + os.pathsep + environment.get("LEAN_PATH", "")
    stdout, stderr = [], []
    parts = lean_chunks(text)
    for i, part in enumerate(parts):
        print(f"Lean part {i + 1}/{len(parts)}", flush=True)
        path = directory / f"M16Part{i:03}.lean"
        path.write_text(part, encoding="utf-8")
        run = subprocess.run(
            [
                executable,
                "-j1",
                "-DmaxHeartbeats=2000000",
                "-DmaxRecDepth=10000",
                "-Dlinter.unusedVariables=false",
                "-R",
                str(directory),
                "-o",
                str(path.with_suffix(".olean")),
                str(path),
            ],
            capture_output=True,
            text=True,
            encoding="utf-8",
            env=environment,
            cwd=ROOT / "formal/axiomcore",
            timeout=300,
            check=False,
        )
        stdout.append(run.stdout)
        stderr.append(run.stderr)
        (output / "lean.stdout.txt").write_text("\n".join(stdout), encoding="utf-8")
        (output / "lean.stderr.txt").write_text("\n".join(stderr), encoding="utf-8")
        if run.returncode != 0:
            raise AssertionError((run.stdout + run.stderr)[:4000])
    return "\n".join(stdout)


def verify(output: Path, rust: Path | None = None, lean: bool = False) -> dict[str, Any]:
    output.mkdir(parents=True, exist_ok=True)
    print("Checking the elementary theory", flush=True)
    report = elementary.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    if not report.ok:
        raise AssertionError(str(report))
    details: dict[str, Any] = {"theorems": len(report.results), "formats": {}}
    certificates = []
    canonical = None
    for version, zipped in ((1, False), (2, False), (2, True)):
        label = f"v{version}" + ("-gzip" if zipped else "")
        path = elementary.export(
            output / (label + ".axwp" + (".gz" if zipped else "")),
            format_version=version,
            compress=zipped,
        )
        data = path.read_bytes()
        print(f"Checking {label}: {len(data)} bytes", flush=True)
        checked = check_bundle(data, EXTENSIONAL_AXIOMS)
        if not checked.ok:
            raise AssertionError(str(checked))
        expanded = load_bundle(data)
        if canonical is None:
            canonical = expanded
        else:
            assert expanded == canonical, label
        details["formats"][label] = {"bytes": len(data), "bundle_hash": expanded["bundle_hash"]}
        certificates.append((label, path, checked))
    assert canonical is not None
    details["declarations"] = len(canonical["declarations"])
    hashes = {d["name"]: d["hash"] for d in canonical["declarations"]}
    print("Comparing inherited declaration hashes", flush=True)
    baseline = Theory("m16.baseline", imports=[analysis, field, function])
    assert baseline.check(allowed_axioms=EXTENSIONAL_AXIOMS).ok
    prior = load_bundle(baseline.export(output / "baseline.axwp").read_bytes())
    for declaration in prior["declarations"]:
        assert hashes[declaration["name"]] == declaration["hash"], declaration["name"]
    details["inherited_hashes"] = len(prior["declarations"])
    euler = next(r for r in report.results if r.name == "num.elementary.euler")
    details["euler_axioms"] = sorted(euler.axioms or ())
    if rust is not None:
        print("Rechecking every certificate with Rust", flush=True)
        for label, path, expected in certificates:
            args = [str(rust.resolve()), str(path.resolve()), "--no-standard"]
            for name, digest in sorted(EXTENSIONAL_AXIOMS.items()):
                args.extend(["--allow", f"{name}={digest}"])
            run = subprocess.run(args, capture_output=True, timeout=300, check=False)
            actual = json.loads(run.stdout)
            assert run.returncode == 0 and actual["ok"], (label, run.stderr, actual)
            assert [(r["name"], r["status"], tuple(r["axioms"])) for r in actual["results"]] == [
                (r.name, r.status, tuple(r.axioms or ())) for r in expected.results
            ], label
        details["rust"] = "all formats and axiom dependencies agree"
    if lean:
        print("Exporting and compiling the complete proof in Lean", flush=True)
        export = export_lean(certificates[1][1].read_bytes(), EXTENSIONAL_AXIOMS, share_proofs=True)
        path = (output / "elementary.lean").resolve()
        path.write_text(export.text, encoding="utf-8")
        stdout = compile_lean(export.text, output)
        assert check_axioms(export, stdout) == []
        details["lean_bytes"] = len(export.text.encode("utf-8"))
        details["lean"] = "complete export compiled; axiom dependencies agree"
    (output / "report.json").write_text(json.dumps(details, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(details, indent=2), flush=True)
    return details


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "build/m16")
    parser.add_argument("--rust", type=Path)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    verify(args.output, args.rust, args.lean)


if __name__ == "__main__":
    main()
