"""`axw` command-line interface (language-spec §8, kernel-spec §11.2, interop-spec §3.7).

`axw check FILE.py` runs the user's proof code; `axw verify FILE.axwp` runs only
the kernel on a certificate and never imports user code; `axw export-lean`
translates a kernel-accepted certificate to Lean 4 for cross-checking;
`axw search FILE.py WORD...` lists matching declarations (ai-spec §4.5);
`axw bench` runs the automation benchmark (ai-spec §5.5); `axw graph` prints the
dependency graph of a certificate (tooling-spec §2); `axw axioms` lists the axiom
dependencies and `axw prove` closes unproven theorems with `ctx.prove()`
(language-spec §8).
"""

import argparse
import contextlib
import importlib.util
import shutil
import subprocess
import sys
import traceback  # imported before any user directory is on sys.path
from collections.abc import Callable
from pathlib import Path
from types import ModuleType
from typing import Any


def main(argv: list[str] | None = None) -> int:
    saved = list(sys.path)  # user folders added while loading proof files
    try:
        return _main(argv)
    finally:
        sys.path[:] = saved


def _main(argv: list[str] | None) -> int:
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is not None:
            reconfigure(errors="backslashreplace")

    parser = argparse.ArgumentParser(prog="axw", description="AxiomWeave proof checker")
    commands = parser.add_subparsers(dest="command", required=True)
    check = commands.add_parser("check", help="elaborate and verify the theories in a Python file")
    check.add_argument("file", type=Path)
    check.add_argument("--json", action="store_true", help="print the results as JSON")
    check.add_argument(
        "--isolated",
        action="store_true",
        help="verify certificates in a separate kernel subprocess (README §7)",
    )
    verify = commands.add_parser("verify", help="verify a certificate bundle with the kernel")
    verify.add_argument("file", type=Path)
    search = commands.add_parser(
        "search", help="list theorems and axioms whose name or statement contains all words"
    )
    search.add_argument("file", type=Path)
    search.add_argument("words", nargs="+")
    axioms = commands.add_parser(
        "axioms", help="check a Python file and list each theorem's axioms"
    )
    axioms.add_argument("file", type=Path)
    prove = commands.add_parser(
        "prove", help="check a Python file, proving theorems without a proof by ctx.prove()"
    )
    prove.add_argument("file", type=Path)
    for sub in (check, axioms, prove):
        sub.add_argument(
            "--policy",
            choices=("standard", "extensional"),
            default="standard",
            help="axiom policy of Theory.check (language-spec §18.5)",
        )
    bench = commands.add_parser("bench", help="run the automation benchmark (ai-spec §5)")
    bench.add_argument("--solver", action="append", default=[], metavar="NAME")
    bench.add_argument("--category", action="append", default=[], metavar="NAME")
    bench.add_argument("--json", type=Path, metavar="PATH", help="also write the records as JSON")
    bench.add_argument(
        "--check-references", action="store_true", help="verify the problem set's reference proofs"
    )
    bench.add_argument(
        "--suite", choices=("dev", "eval"), default="dev", help="problem suite (ai-spec §8.2)"
    )
    bench.add_argument(
        "--timeout", type=float, default=60.0, metavar="SECONDS", help="time limit of prove"
    )
    bench.add_argument(
        "--trace", type=Path, metavar="PATH", help="write prove's plans as JSON Lines"
    )
    export = commands.add_parser(
        "export-lean", help="translate a kernel-accepted certificate to a Lean 4 file"
    )
    export.add_argument("file", type=Path)
    export.add_argument("-o", "--output", type=Path, required=True, help="Lean file to write")
    export.add_argument("--check", action="store_true", help="also check the file with `lean`")
    graph = commands.add_parser(
        "graph", help="dependency graph of a kernel-accepted certificate (tooling-spec §2)"
    )
    graph.add_argument("file", type=Path)
    graph.add_argument("--format", choices=("text", "dot", "json"), default="text")
    graph.add_argument("-o", "--output", type=Path, help="write the graph to a file")
    graph.add_argument("--why", nargs=2, metavar=("THEOREM", "TARGET"))
    lsp = commands.add_parser(
        "lsp", help="run the language server on stdin/stdout (tooling-spec §4)"
    )
    lsp.add_argument(
        "--policy",
        choices=("standard", "extensional"),
        default="standard",
        help="axiom policy of the checks it runs (as axw check --policy)",
    )
    for sub in (verify, export, graph):
        sub.add_argument(
            "--allow",
            action="append",
            default=[],
            metavar="NAME=HASH",
            help="additionally allow an axiom with this declaration hash",
        )
        sub.add_argument(
            "--policy",
            choices=("standard", "extensional"),
            default="standard",
            help="axiom policy: standard, or extensional with hol.funext and hol.propext "
            "(kernel-spec §19.10)",
        )
    args = parser.parse_args(argv)

    path = getattr(args, "file", None)
    if path is not None and not path.is_file():
        problem = "not a file" if path.exists() else "no such file"
        print(f"axw: {path}: {problem}", file=sys.stderr)
        return 2
    if args.command == "lsp":
        from axiomweave.interfaces.lsp import main as lsp_main

        return lsp_main(args.policy)
    allowed = _allowed(getattr(args, "policy", "standard"))
    if args.command == "check" and args.json:
        return _check_json(args.file, allowed, isolated=args.isolated)
    try:
        if args.command == "check":
            return _check(args.file, allowed, isolated=args.isolated)
        if args.command == "search":
            return _search(args.file, args.words)
        if args.command == "axioms":
            return _axioms(args.file, allowed)
        if args.command == "prove":
            return _prove(args.file, allowed)
    except _LoadError as exc:
        print(f"axw: {exc}", file=sys.stderr)
        return 1
    if args.command == "bench":
        return _bench(
            args.solver,
            args.category,
            args.json,
            args.check_references,
            args.suite,
            args.timeout,
            args.trace,
        )
    policy = _policy(args.allow, args.policy)
    if policy is None:
        return 2
    if args.command == "verify":
        return _verify(args.file, policy)
    if args.command == "graph":
        return _graph(args.file, policy, args.format, args.output, args.why)
    return _export_lean(args.file, args.output, policy, args.check)


class _LoadError(Exception):
    """The user's Python file raised an exception while it was imported."""

    def __init__(self, message: str, line: int | None) -> None:
        super().__init__(message)
        self.line = line  # line in the user's file where the exception was raised


def _load_module(path: Path) -> ModuleType:
    try:
        return _import(path)
    except Exception as exc:  # any failure of user code is reported
        target = str(path.resolve()).lower()
        frames = [
            f
            for f in traceback.extract_tb(exc.__traceback__)
            if str(Path(f.filename).resolve()).lower() == target
        ]
        line = frames[-1].lineno if frames else getattr(exc, "lineno", None)
        raise _LoadError(f"{path}: {type(exc).__name__}: {exc}", line) from exc


def _import(path: Path) -> ModuleType:
    spec = importlib.util.spec_from_file_location(f"axw_user_{path.stem}", path)
    if spec is None or spec.loader is None:
        raise ImportError(f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    folder = str(path.resolve().parent)
    if folder not in sys.path:  # main() restores sys.path when the command ends
        sys.path.insert(0, folder)
    spec.loader.exec_module(module)
    return module


def _allowed(policy: str) -> list[str] | None:
    """The axiom names for Theory.check: None is the standard policy (language-spec §18.5)."""
    if policy != "extensional":
        return None
    from axiomweave.kernel import EXTENSIONAL_AXIOMS

    return list(EXTENSIONAL_AXIOMS)


def _check(path: Path, allowed: list[str] | None = None, *, isolated: bool = False) -> int:
    roots = _roots(path)
    if not roots:
        print(f"{path}: no Theory objects found", file=sys.stderr)
        return 1
    ok = True
    for theory in roots:
        report = theory.check(allowed, isolated=isolated)
        print(report)
        ok = ok and report.ok
    return 0 if ok else 1


def _check_json(path: Path, allowed: list[str] | None = None, *, isolated: bool = False) -> int:
    """`axw check --json` (tooling-spec §4.3): the results of every root theory."""
    import json

    from axiomweave.language.theory import Theorem

    def location(text: str | None) -> tuple[str | None, int | None]:
        if not text:
            return None, None
        file, _, line = text.rpartition(":")
        return (file, int(line)) if line.isdigit() else (text, None)

    result: dict[str, object] = {"file": str(path), "error": None, "theories": []}
    ok = False
    # print() in the user's file must not mix with the JSON on stdout (tooling-spec §4.3)
    with contextlib.redirect_stdout(sys.stderr):
        try:
            module = _load_module(path)
        except _LoadError as exc:
            result["error"] = {"message": str(exc), "line": exc.line}
        else:
            roots = _root_theories(module)
            ok = bool(roots)
            entries = []
            for theory in roots:
                report = theory.check(allowed, isolated=isolated)
                ok = ok and report.ok
                handles = {d.name: d for d in theory.environment() if isinstance(d, Theorem)}
                theorems = []
                for r in report.results:
                    source = handles[r.name].source if r.name in handles else None
                    diagnostics = []
                    for d in r.diagnostics:
                        file, line = location(d.location)
                        diagnostics.append(
                            {
                                "stage": d.stage,
                                "message": d.message,
                                "code": d.code,
                                "file": file,
                                "line": line,
                                "goals": d.goals,
                            }
                        )
                    theorems.append(
                        {
                            "name": r.name,
                            "status": r.status.value,
                            "axioms": sorted(r.axioms or ()),
                            "external": sorted(r.external),
                            "file": source[0] if source else None,
                            "line": source[1] if source else None,
                            "diagnostics": diagnostics,
                        }
                    )
                rejected = [
                    {
                        "name": issue.name,
                        "kind": issue.kind,
                        "stage": issue.diagnostic.stage,
                        "message": issue.diagnostic.message,
                        "code": issue.diagnostic.code,
                    }
                    for issue in report.rejected
                ]
                entries.append(
                    {
                        "theory": theory.name,
                        "ok": report.ok,
                        "theorems": theorems,
                        "rejected": rejected,
                    }
                )
            result["theories"] = entries
    print(json.dumps(result, ensure_ascii=False))
    return 0 if ok else 1


def _search(path: Path, words: list[str]) -> int:
    """Text search over declarations (ai-spec §4.5); proofs are not run."""
    from axiomweave.language.theory import Axiom, Theorem, Theory

    module = _load_module(path)
    seen: set[str] = set()
    found = 0
    needles = [w.lower() for w in words]
    for theory in (v for v in vars(module).values() if isinstance(v, Theory)):
        for decl in theory.environment():
            if decl.name in seen or not isinstance(decl, Axiom | Theorem):
                continue
            seen.add(decl.name)
            text = f"{decl.name} {decl.statement}"
            if all(w in text.lower() for w in needles):
                kind = "axiom" if isinstance(decl, Axiom) else "theorem"
                print(f"{kind:<8} {decl.name} : {decl.statement}")
                found += 1
    return 0 if found else 1


def _roots(path: Path) -> list[Any]:
    """The top-level theories of a file that no other top-level theory imports."""

    return _root_theories(_load_module(path))


def _root_theories(module: ModuleType) -> list[Any]:
    from axiomweave.language.theory import Theory

    theories: list[Theory] = []
    for value in vars(module).values():  # one Theory bound to two names counts once
        if isinstance(value, Theory) and all(value is not t for t in theories):
            theories.append(value)
    imported = {id(t) for theory in theories for t in _imports_closure(theory)}
    return [t for t in theories if id(t) not in imported]


def _axioms(path: Path, allowed: list[str] | None = None) -> int:
    """`axw axioms` (language-spec §8): axiom dependencies of every theorem."""
    roots = _roots(path)
    if not roots:
        print(f"{path}: no Theory objects found", file=sys.stderr)
        return 1
    ok = True
    for theory in roots:
        report = theory.check(allowed)
        ok = ok and report.ok
        print(f"theory {theory.name}")
        width = max((len(r.name) for r in report.results), default=0) + 2
        used: set[str] = set()
        for r in report.results:
            if r.status == "VERIFIED":
                used |= r.axioms or set()
                detail = ", ".join(sorted(r.axioms or ())) or "(none)"
            else:
                detail = r.status.value
            print(f"  {r.name.ljust(width)}{detail}")
        for issue in report.rejected:
            print(f"  {issue.name.ljust(width)}REJECTED ({issue.kind}): {issue.diagnostic}")
        print(f"  uses: {', '.join(sorted(used)) or '(none)'}")
    return 0 if ok else 1


def _prove(path: Path, allowed: list[str] | None = None) -> int:
    """`axw prove` (language-spec §8): check with ctx.prove() as the missing proofs."""
    from axiomweave.errors import ProofNotFound
    from axiomweave.language.theory import Theorem

    roots = _roots(path)
    if not roots:
        print(f"{path}: no Theory objects found", file=sys.stderr)
        return 1
    attempted: list[Theorem] = []
    found: set[str] = set()

    def automatic(theorem: Theorem) -> Callable[[Any], None]:
        def proof(ctx: Any) -> None:
            try:
                ctx.prove()
            except ProofNotFound:
                return  # no plan, a counterexample or the time limit: UNPROVEN
            # any other error (e.g. a failed replay) is a defect and is reported as REJECTED
            found.add(theorem.name)

        return proof

    for theory in roots:
        for decl in theory.environment():
            if isinstance(decl, Theorem) and decl._proof is None:
                decl._proof = automatic(decl)
                attempted.append(decl)
    ok = True
    try:
        for theory in roots:
            report = theory.check(allowed)
            print(report)
            ok = ok and report.ok
    finally:
        for decl in attempted:  # leave the (possibly imported) theorems as they were
            decl._proof = None
    for decl in attempted:
        print(f"{'found' if decl.name in found else 'open':<6} {decl.name}")
    return 0 if ok else 1


_STATUS = {"VERIFIED": "ok", "REJECTED": "fail", "UNPROVEN": "open"}


def _bench(
    solvers: list[str],
    categories: list[str],
    json_path: Path | None,
    references: bool,
    suite: str = "dev",
    timeout: float | None = None,
    trace_path: Path | None = None,
) -> int:
    """Run the benchmark (ai-spec §5.5, §8.6)."""
    import json

    from axiomweave.bench import SOLVER_NAMES, alarms, check_references, run

    if suite == "eval":
        from axiomweave.bench.eval import eval_problems

        suite_problems = eval_problems()
    else:
        from axiomweave.bench.problems import PROBLEMS

        suite_problems = PROBLEMS
    known = tuple(dict.fromkeys(p.category for p in suite_problems))
    if timeout is not None and timeout <= 0:
        print("--timeout must be positive", file=sys.stderr)
        return 2
    trace: list[dict[str, object]] | None = [] if trace_path is not None else None
    for name in solvers:
        if name not in SOLVER_NAMES:
            print(
                f"unknown solver {name!r}; choose from {', '.join(SOLVER_NAMES)}", file=sys.stderr
            )
            return 2
    for name in categories:
        if name not in known:
            print(f"unknown category {name!r}; choose from {', '.join(known)}", file=sys.stderr)
            return 2
    problems = [p for p in suite_problems if not categories or p.category in categories]

    if references:
        records = check_references(problems)
        solved = sum(r.solved for r in records)
        for r in records:
            if not r.solved:
                print(f"FAILED    {r.problem}: {r.error}")
        print(f"references: {solved}/{len(records)} verified")
    else:
        chosen = solvers or list(SOLVER_NAMES)
        width = max(len(p.name) for p in problems) + 2
        print("problem".ljust(width) + "".join(name.ljust(22) for name in chosen))
        records = []
        for problem in problems:
            mark = " *" if problem.expected == "unprovable" else ""
            line = (problem.name + mark).ljust(width)
            for name in chosen:
                r = run(problem, name, timeout, trace)
                records.append(r)
                cell = f"{_STATUS.get(r.status, r.status)} {r.seconds:.2f}s"
                if r.via:
                    cell += f" ({r.via})"
                line += cell.ljust(22)
            print(line.rstrip())
        print("(* expected unprovable)")
        print("summary (solved / provable)")
        for category in known:
            provable = [p for p in problems if p.category == category and p.expected == "provable"]
            if not provable:
                continue
            names = {p.name for p in provable}
            parts = []
            for name in chosen:
                solved = sum(r.solved for r in records if r.solver == name and r.problem in names)
                parts.append(f"{name} {solved}/{len(provable)}")
            print(f"  {category:<14} " + "  ".join(parts))
        total = sum(r.seconds for r in records)
        print(f"  total time     {total:.1f}s")

    if trace_path is not None and trace is not None:
        lines = [json.dumps(entry, ensure_ascii=False) for entry in trace]
        trace_path.write_text("".join(line + "\n" for line in lines), encoding="utf-8")
    if json_path is not None:
        json_path.write_text(
            json.dumps([r.to_json() for r in records], indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
        )
    found = alarms(records)
    for message in found:
        print(f"ALARM     {message}")
    return 1 if found else 0


LEAN_TIMEOUT = 600  # seconds for one `lean` run of axw export-lean --check


def _imports_closure(theory: object) -> list[object]:
    from axiomweave.language.theory import Theory

    assert isinstance(theory, Theory)
    result: list[object] = []
    seen: set[int] = set()
    pending = list(theory.imports)
    while pending:
        current = pending.pop()
        if id(current) in seen:  # a theory imported along two paths is visited once
            continue
        seen.add(id(current))
        result.append(current)
        pending.extend(current.imports)
    return result


def _policy(allow: list[str], base: str = "standard") -> dict[str, str] | None:
    """The standard or extensional allow list plus `--allow` entries (None on a usage
    error)."""
    from axiomweave.kernel import EXTENSIONAL_AXIOMS, STANDARD_AXIOMS

    policy = dict(EXTENSIONAL_AXIOMS if base == "extensional" else STANDARD_AXIOMS)
    for item in allow:
        name, sep, value = item.partition("=")
        if not sep:
            print(f"--allow expects NAME=HASH, got {item!r}", file=sys.stderr)
            return None
        policy[name] = value
    return policy


def _verify(path: Path, policy: dict[str, str]) -> int:
    from axiomweave.kernel import check_bundle

    report = check_bundle(path.read_bytes(), policy)
    if not report.bundle_ok:
        assert report.bundle_error is not None
        error = report.bundle_error
        print(f"REJECTED bundle: {error.code} at {error.path}: {error.message}")
        return 1
    for r in report.results:
        print(f"{r.status:<9} {r.name}")
        if r.error is not None:
            print(f"    {r.error.code} at {r.error.path}: {r.error.message}")
    print("ok" if report.ok else "FAILED")
    return 0 if report.ok else 1


def _graph(
    path: Path,
    policy: dict[str, str],
    output_format: str,
    output: Path | None,
    why: list[str] | None,
) -> int:
    """Print or write the dependency graph (tooling-spec §2.5)."""
    import json

    from axiomweave.knowledge.graph import GraphError, build_graph

    try:
        graph = build_graph(path.read_bytes(), policy)
    except GraphError as exc:
        print(f"REJECTED bundle: {exc}")
        return 1
    if why is not None:
        names = {n.name for n in graph.nodes}
        for name in why:
            if name not in names:
                print(f"axw: {name} is not an accepted declaration of {path}", file=sys.stderr)
                return 2
        chain = graph.why(why[0], why[1])
        if chain is None:
            print(f"{why[0]} does not use {why[1]}")
            return 1
        print(" -> ".join(chain))
        return 0
    if output_format == "json":
        text = json.dumps(graph.to_json(), indent=2, ensure_ascii=False) + "\n"
    elif output_format == "dot":
        text = graph.to_dot()
    else:
        text = graph.to_text()
    if output is None:
        print(text, end="")
    else:
        output.write_text(text, encoding="utf-8", newline="\n")
        print(f"wrote {len(graph.nodes)} nodes and {len(graph.edges)} edges to {output}")
    return 0


def _export_lean(path: Path, output: Path, policy: dict[str, str], check: bool) -> int:
    from axiomweave.backends.lean import ExportError, check_axioms, export_lean

    try:
        result = export_lean(path.read_bytes(), policy)
    except ExportError as exc:
        print(f"REJECTED bundle: {exc}")
        return 1
    output.write_text(result.text, encoding="utf-8", newline="\n")
    for name in result.skipped:
        print(f"skipped   {name} (rejected by the kernel)")
    print(f"exported  {len(result.exported)} declarations to {output}")
    if not result.report.ok:
        print("FAILED")
        return 1
    if not check:
        return 0

    lean = shutil.which("lean")
    if lean is None:
        print("lean      skipped (`lean` not found)")
        return 3
    try:
        version = subprocess.run(
            [lean, "--version"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
            timeout=LEAN_TIMEOUT,
        )
        print(f"lean      {version.stdout.strip()}")
        checked = subprocess.run(
            [lean, str(output)],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
            timeout=LEAN_TIMEOUT,
        )
    except subprocess.TimeoutExpired:
        print(f"lean      FAILED (no answer within {LEAN_TIMEOUT} s)")
        return 1
    except OSError as exc:
        print(f"lean      FAILED ({exc})")
        return 1
    if checked.returncode != 0:
        print(checked.stdout + checked.stderr, end="")
        print("lean      FAILED")
        return 1
    problems = check_axioms(result, checked.stdout)  # language-spec §18.8
    for problem in problems:
        print(f"axioms    {problem}")
    if problems:
        print("lean      FAILED (axiom dependencies)")
        return 1
    print("lean      ok (axiom dependencies agree)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
