"""`axw check` and `axw verify` in separate processes (language-spec §8, kernel-spec §11.2)."""

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples" / "logic" / "implication.py"
FIRST_ORDER = ROOT / "examples" / "logic" / "first_order.py"
EQUALITY = ROOT / "examples" / "logic" / "equality.py"
PEANO = ROOT / "src" / "axiomweave" / "lib" / "arithmetic" / "peano.py"


def axw(*args: str, cwd: Path = ROOT) -> subprocess.CompletedProcess[str]:
    env = {**os.environ, "PYTHONIOENCODING": "utf-8"}
    return subprocess.run(
        [sys.executable, "-m", "axiomweave.cli", *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        cwd=cwd,
        env=env,
        check=False,
    )


def test_check_readme_example() -> None:
    result = axw("check", str(EXAMPLE))
    assert result.returncode == 0, result.stdout + result.stderr
    assert "VERIFIED  examples.implication.imp_trans" in result.stdout


def test_check_fails_on_bad_proof(tmp_path: Path) -> None:
    source = tmp_path / "bad.py"
    source.write_text(
        "from axiomweave import Prop, Theory\n"
        "P = Prop.symbol('P')\n"
        "thy = Theory('demo.bad')\n"
        "@thy.theorem\n"
        "def t():\n"
        "    return P\n"
        "@thy.proof(t)\n"
        "def _(ctx):\n"
        "    ctx.intro()\n",
        encoding="utf-8",
    )
    result = axw("check", str(source))
    assert result.returncode == 1
    assert "REJECTED" in result.stdout


def export_example(tmp_path: Path, example: Path = EXAMPLE) -> Path:
    script = tmp_path / "export.py"
    target = tmp_path / f"{example.stem}.axwp"
    script.write_text(
        "import runpy, sys\n"
        f"module = runpy.run_path({str(example)!r})\n"
        "thy = module['thy']\n"
        "assert thy.check().ok\n"
        f"thy.export({str(target)!r})\n",
        encoding="utf-8",
    )
    subprocess.run([sys.executable, str(script)], check=True, cwd=ROOT)
    return target


def test_check_first_order_example() -> None:
    result = axw("check", str(FIRST_ORDER))
    assert result.returncode == 0, result.stdout + result.stderr
    assert "VERIFIED  examples.first_order.ex_not_all_not" in result.stdout


def test_verify_first_order_certificate(tmp_path: Path) -> None:
    certificate = export_example(tmp_path, FIRST_ORDER)
    result = axw("verify", str(certificate))
    assert result.returncode == 0, result.stdout + result.stderr
    assert "ACCEPTED  examples.first_order.U" in result.stdout


def test_check_and_verify_equality_example(tmp_path: Path) -> None:
    result = axw("check", str(EQUALITY))
    assert result.returncode == 0, result.stdout + result.stderr
    assert "VERIFIED  examples.equality.f_congr" in result.stdout
    verified = axw("verify", str(export_example(tmp_path, EQUALITY)))
    assert verified.returncode == 0, verified.stdout + verified.stderr


def test_check_arith_library_loaded_from_its_file() -> None:
    # The file is loaded as a fresh module, so `ctx.induction()` must find the
    # induction axiom in that module's theory, not in the installed package.
    result = axw("check", str(PEANO))
    assert result.returncode == 0, result.stdout + result.stderr
    assert "VERIFIED  arith.add_assoc" in result.stdout


def test_verify_exported_certificate(tmp_path: Path) -> None:
    certificate = export_example(tmp_path)
    result = axw("verify", str(certificate))
    assert result.returncode == 0, result.stdout + result.stderr
    assert result.stdout.strip().endswith("ok")


def test_verify_rejects_tampered_certificate(tmp_path: Path) -> None:
    certificate = export_example(tmp_path)
    bundle = json.loads(certificate.read_text(encoding="utf-8"))
    bundle["declarations"][0]["statement"] = ["imp", ["atom", "Q"], ["atom", "Q"]]
    certificate.write_text(json.dumps(bundle), encoding="utf-8")
    result = axw("verify", str(certificate))
    assert result.returncode == 1
    assert "E_HASH_MISMATCH" in result.stdout


def test_verify_allow_option_format(tmp_path: Path) -> None:
    certificate = export_example(tmp_path)
    assert axw("verify", str(certificate), "--allow", "no-equals-sign").returncode == 2


def test_export_lean_writes_file(tmp_path: Path) -> None:
    certificate = export_example(tmp_path)
    output = tmp_path / "implication.lean"
    result = axw("export-lean", str(certificate), "-o", str(output))
    assert result.returncode == 0, result.stdout + result.stderr
    assert "exported  4 declarations" in result.stdout
    assert "theorem «examples».«implication».«imp_trans»" in output.read_text(encoding="utf-8")


def test_export_lean_exit_codes(tmp_path: Path) -> None:
    certificate = export_example(tmp_path)
    output = tmp_path / "out.lean"
    assert axw("export-lean", str(certificate)).returncode == 2  # -o is required
    bad_allow = axw("export-lean", str(certificate), "-o", str(output), "--allow", "x")
    assert bad_allow.returncode == 2

    bundle = json.loads(certificate.read_text(encoding="utf-8"))
    bundle["bundle_hash"] = "sha256:" + "0" * 64
    tampered = tmp_path / "tampered.axwp"
    tampered.write_text(json.dumps(bundle), encoding="utf-8")
    rejected = axw("export-lean", str(tampered), "-o", str(output))
    assert rejected.returncode == 1
    assert "E_HASH_MISMATCH" in rejected.stdout
    assert not output.exists()


def test_export_lean_check_without_lean(tmp_path: Path) -> None:
    certificate = export_example(tmp_path)
    output = tmp_path / "out.lean"
    env = {**os.environ, "PYTHONIOENCODING": "utf-8", "PATH": str(tmp_path)}
    result = subprocess.run(
        [sys.executable, "-m", "axiomweave.cli", "export-lean", str(certificate)]
        + ["-o", str(output), "--check"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        cwd=ROOT,
        env=env,
        check=False,
    )
    assert result.returncode == 3, result.stdout + result.stderr
    assert "lean      skipped" in result.stdout
    assert output.exists()


def test_search_lists_matching_declarations() -> None:
    result = axw("search", str(EXAMPLE), "imp", "trans")
    assert result.returncode == 0, result.stdout + result.stderr
    assert result.stdout.startswith("theorem  examples.implication.imp_trans : ")
    peano = axw("search", str(PEANO), "MUL", "comm")
    assert "arith.mul_comm" in peano.stdout and "arith.mul_right_comm" in peano.stdout
    assert axw("search", str(EXAMPLE), "nothing_matches_this").returncode == 1


def test_bench_command(tmp_path: Path) -> None:
    pytest.importorskip("sympy")  # ring on Nat needs SymPy
    out = tmp_path / "bench.json"
    result = axw("bench", "--category", "arithmetic", "--solver", "ring", "--json", str(out))
    assert result.returncode == 0, result.stdout + result.stderr
    assert "arith.two_plus_two" in result.stdout
    assert "arithmetic     ring 13/38" in result.stdout
    records = json.loads(out.read_text(encoding="utf-8"))
    assert len(records) == 44 and {r["solver"] for r in records} == {"ring"}
    assert axw("bench", "--solver", "nope").returncode == 2
    assert axw("bench", "--category", "nope").returncode == 2
    references = axw("bench", "--check-references", "--category", "propositional")
    assert references.returncode == 0
    assert "references: 21/21 verified" in references.stdout


def test_missing_or_invalid_files(tmp_path: Path) -> None:
    missing = str(tmp_path / "missing")
    for args in (
        ("check", missing),
        ("verify", missing),
        ("search", missing, "word"),
        ("axioms", missing),
        ("prove", missing),
        ("export-lean", missing, "-o", str(tmp_path / "out.lean")),
    ):
        result = axw(*args)
        assert result.returncode == 2, args
        assert result.stderr.strip() == f"axw: {missing}: no such file"
        assert "Traceback" not in result.stderr
    assert axw("check", str(tmp_path)).stderr.strip() == f"axw: {tmp_path}: not a file"


def test_exception_in_proof_file(tmp_path: Path) -> None:
    source = tmp_path / "boom.py"
    source.write_text("raise ValueError('boom')\n", encoding="utf-8")
    for command in ("check", "axioms", "prove"):
        result = axw(command, str(source))
        assert result.returncode == 1, command
        assert result.stderr.strip() == f"axw: {source}: ValueError: boom"
        assert "Traceback" not in result.stderr


def test_graph_command(tmp_path: Path) -> None:
    certificate = export_example(tmp_path, FIRST_ORDER)
    text = axw("graph", str(certificate))
    assert text.returncode == 0, text.stdout + text.stderr
    assert "theorem  examples.first_order.even_witness" in text.stdout
    out = tmp_path / "graph.json"
    written = axw("graph", str(certificate), "--format", "json", "-o", str(out))
    assert written.returncode == 0
    data = json.loads(out.read_text(encoding="utf-8"))
    assert {
        "from": "examples.first_order.a",
        "to": "examples.first_order.U",
        "kind": "mentions",
    } in data["edges"]
    dot = axw("graph", str(certificate), "--format", "dot")
    assert dot.stdout.startswith('digraph "examples.first_order" {')
    no_path = axw(
        "graph",
        str(certificate),
        "--why",
        "examples.first_order.even_witness",
        "examples.first_order.U",
    )
    assert no_path.returncode == 1
    unknown = axw("graph", str(certificate), "--why", "nope.x", "examples.first_order.U")
    assert unknown.returncode == 2


def test_lsp_server_end_to_end(tmp_path: Path) -> None:
    from axiomweave.interfaces.lsp import read_message, write_message

    source = tmp_path / "proofs.py"
    source.write_text(
        "from axiomweave import Prop, Theory\n"
        "P, Q = Prop.symbol('P'), Prop.symbol('Q')\n"
        "thy = Theory('demo.lsp')\n"
        "@thy.theorem\n"
        "def good():\n"
        "    return P >> P\n"
        "@thy.proof(good)\n"
        "def _(ctx):\n"
        "    ctx.auto()\n"
        "@thy.theorem\n"
        "def bad():\n"
        "    return P >> Q\n"
        "@thy.proof(bad)\n"
        "def _(ctx):\n"
        "    ctx.intro()\n"
        "    ctx.assumption()\n",
        encoding="utf-8",
    )
    uri = source.as_uri()
    process = subprocess.Popen(
        [sys.executable, "-m", "axiomweave.cli", "lsp"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        cwd=ROOT,
        env={**os.environ, "PYTHONIOENCODING": "utf-8"},
    )
    assert process.stdin is not None and process.stdout is not None
    send = [
        {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}},
        {
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {"uri": uri, "languageId": "python", "version": 1, "text": ""}
            },
        },
    ]
    for message in send:
        write_message(process.stdin, message)
    assert read_message(process.stdout)["id"] == 1
    published = read_message(process.stdout)
    diagnostics = published["params"]["diagnostics"]
    assert len(diagnostics) == 1
    assert diagnostics[0]["range"]["start"]["line"] == 15  # ctx.assumption() on line 16
    assert "demo.lsp.bad" in diagnostics[0]["message"] and "⊢ Q" in diagnostics[0]["message"]
    write_message(
        process.stdin,
        {
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/hover",
            "params": {"textDocument": {"uri": uri}, "position": {"line": 3, "character": 1}},
        },
    )
    hover = read_message(process.stdout)
    assert hover["result"]["contents"]["value"].startswith("**VERIFIED** `demo.lsp.good`")
    write_message(process.stdin, {"jsonrpc": "2.0", "id": 3, "method": "shutdown"})
    assert read_message(process.stdout)["result"] is None
    write_message(process.stdin, {"jsonrpc": "2.0", "method": "exit"})
    assert process.wait(timeout=60) == 0


def test_check_polymorphism_example(tmp_path: Path) -> None:
    example = ROOT / "examples" / "logic" / "polymorphism.py"
    result = axw("check", str(example))
    assert result.returncode == 0, result.stdout + result.stderr
    assert "VERIFIED  examples.polymorphism.v_symm" in result.stdout
    certificate = export_example(tmp_path, example)
    assert json.loads(certificate.read_text(encoding="utf-8"))["fragment"] == "L2S"
    assert axw("verify", str(certificate)).returncode == 0


def test_check_order_example() -> None:
    result = axw("check", str(ROOT / "examples" / "arithmetic" / "order.py"))
    assert result.returncode == 0, result.stdout + result.stderr
    for name in ("two_steps", "add_mono", "trichotomy"):
        assert f"VERIFIED  examples.order.{name}" in result.stdout


def test_check_divisibility_example() -> None:
    result = axw("check", str(ROOT / "examples" / "arithmetic" / "divisibility.py"))
    assert result.returncode == 0, result.stdout + result.stderr
    for name in ("dvd_linear", "dvd_one", "halves"):
        assert f"VERIFIED  examples.divisibility.{name}" in result.stdout


def test_check_prime_example() -> None:
    result = axw("check", str(ROOT / "examples" / "arithmetic" / "prime.py"))
    assert result.returncode == 0, result.stdout + result.stderr
    for name in (
        "prime_dvd_square",
        "gcd_of_twelve_and_eighteen",
        "gcd_at_most_first",
        "prime_above_hundred",
    ):
        assert f"VERIFIED  examples.prime.{name}" in result.stdout


UNPROVEN_SOURCE = (
    "from axiomweave import Implies, Prop, Theory\n"
    "from axiomweave.lib.logic.classical import classical\n"
    "P, Q = Prop.symbol('P'), Prop.symbol('Q')\n"
    "thy = Theory('demo.open', imports=[classical])\n"
    "@thy.theorem\n"
    "def k():\n"
    "    return Implies(P, Q, P)\n"
    "@thy.theorem\n"
    "def k_again():\n"
    "    return Implies(P, Q, P)\n"
    "@thy.proof(k_again)\n"
    "def _(ctx):\n"
    "    ctx.exact(ctx.thm(k))\n"
    "@thy.theorem\n"
    "def peirce():\n"
    "    return ((P >> Q) >> P) >> P\n"
)


def test_axioms_lists_dependencies() -> None:
    result = axw("axioms", str(EXAMPLE))
    assert result.returncode == 0, result.stdout + result.stderr
    assert "theory examples.implication" in result.stdout
    lines = result.stdout.splitlines()
    assert any(line.split() == ["examples.implication.imp_trans", "(none)"] for line in lines)
    assert lines[-1].strip() == "uses: (none)"


def test_axioms_reports_classical_and_unproven(tmp_path: Path) -> None:
    source = tmp_path / "open.py"
    source.write_text(UNPROVEN_SOURCE, encoding="utf-8")
    result = axw("axioms", str(source))
    assert result.returncode == 1
    lines = [line.split() for line in result.stdout.splitlines()]
    assert ["classical.dne", "classical.em"] in lines
    assert ["demo.open.k", "UNPROVEN"] in lines
    assert ["uses:", "classical.em"] in lines


def test_prove_fills_missing_proofs(tmp_path: Path) -> None:
    source = tmp_path / "open.py"
    source.write_text(UNPROVEN_SOURCE, encoding="utf-8")
    result = axw("prove", str(source))
    assert result.returncode == 1  # peirce needs classical.em, which prove does not select
    assert "VERIFIED  demo.open.k" in result.stdout
    assert "VERIFIED  demo.open.k_again" in result.stdout  # uses the found proof of k
    assert "UNPROVEN  demo.open.peirce" in result.stdout
    assert "found  demo.open.k" in result.stdout
    assert "open   demo.open.peirce" in result.stdout
    lines = [line.split() for line in result.stdout.splitlines()]
    assert ["found", "demo.open.k_again"] not in lines  # k_again had its own proof
    assert ["open", "demo.open.k_again"] not in lines
    assert source.read_text(encoding="utf-8") == UNPROVEN_SOURCE  # the file is not changed


def test_prove_without_open_theorems_matches_check() -> None:
    result = axw("prove", str(EXAMPLE))
    assert result.returncode == 0, result.stdout + result.stderr
    assert "VERIFIED  examples.implication.imp_trans" in result.stdout
    assert "found" not in result.stdout and "open " not in result.stdout


def test_check_functions_example() -> None:
    result = axw("check", str(ROOT / "examples" / "arithmetic" / "functions.py"))
    assert result.returncode == 0, result.stdout + result.stderr
    assert "VERIFIED  examples.functions.fact_three" in result.stdout
    assert "VERIFIED  examples.functions.two_cubed" in result.stdout


def test_bench_eval_suite_references_and_trace(tmp_path: Path) -> None:
    result = axw("bench", "--suite", "eval", "--category", "arith.sum", "--check-references")
    assert result.returncode == 0, result.stdout + result.stderr
    assert "references: 16/16 verified" in result.stdout
    trace = tmp_path / "trace.jsonl"
    result = axw(
        "bench",
        "--category",
        "propositional",
        "--solver",
        "prove",
        "--timeout",
        "5",
        "--trace",
        str(trace),
    )
    assert result.returncode == 0, result.stdout + result.stderr
    entries = [json.loads(line) for line in trace.read_text(encoding="utf-8").splitlines()]
    assert entries and {"problem", "solver", "goal", "plan", "ok", "seconds"} <= set(entries[0])
    bad = axw("bench", "--suite", "eval", "--category", "propositional")
    assert bad.returncode == 2 and "unknown category" in bad.stderr
    assert axw("bench", "--timeout", "0").returncode == 2


def test_extensional_policy_option(tmp_path: Path) -> None:
    """`--policy extensional` allows hol.funext and hol.propext (kernel-spec §19.10)."""
    source = ROOT / "src" / "axiomweave" / "lib" / "hol" / "set.py"
    assert axw("check", str(source)).returncode == 1
    result = axw("check", str(source), "--policy", "extensional")
    assert result.returncode == 0, result.stdout + result.stderr
    assert "VERIFIED  hol.set.set_ext  [axioms: hol.funext, hol.propext]" in result.stdout

    from axiomweave import EXTENSIONAL_AXIOMS
    from axiomweave.lib.hol.set import set_theory

    assert set_theory.check(allowed_axioms=EXTENSIONAL_AXIOMS).ok
    certificate = set_theory.export(tmp_path / "set.axwp")
    rejected = axw("verify", str(certificate))
    assert rejected.returncode == 1
    assert "E_AXIOM_NOT_ALLOWED" in rejected.stdout
    accepted = axw("verify", str(certificate), "--policy", "extensional")
    assert accepted.returncode == 0, accepted.stdout + accepted.stderr


def test_higher_order_example() -> None:
    example = ROOT / "examples" / "logic" / "higher_order.py"
    result = axw("check", str(example), "--policy", "extensional")
    assert result.returncode == 0, result.stdout + result.stderr
    assert "VERIFIED  examples.higher_order.zero_add" in result.stdout


def test_type_definitions_example() -> None:
    pytest.importorskip("sympy")  # ring on Nat needs SymPy
    example = ROOT / "examples" / "logic" / "type_definitions.py"
    result = axw("check", str(example), "--policy", "extensional")
    assert result.returncode == 0, result.stdout + result.stderr
    assert "VERIFIED  examples.type_definitions.double_exists" in result.stdout


def test_numbers_example() -> None:
    example = ROOT / "examples" / "numbers" / "rationals.py"
    result = axw("check", str(example), "--policy", "extensional")
    assert result.returncode == 0, result.stdout + result.stderr
    assert "VERIFIED  examples.numbers.zero_or_inverse" in result.stdout
    assert "VERIFIED  num.rat.mul_inv" in result.stdout


def test_reals_example() -> None:
    example = ROOT / "examples" / "numbers" / "reals.py"
    result = axw("check", str(example), "--policy", "extensional")
    assert result.returncode == 0, result.stdout + result.stderr
    assert "VERIFIED  examples.reals.sup_below_one" in result.stdout
    assert "VERIFIED  examples.reals.sqrt_two" in result.stdout


def test_analysis_example() -> None:
    example = ROOT / "examples" / "numbers" / "analysis.py"
    result = axw("check", str(example), "--policy", "extensional")
    assert result.returncode == 0, result.stdout + result.stderr
    assert "VERIFIED  examples.analysis.relative_change" in result.stdout
    assert "VERIFIED  num.analysis.tends_inv" in result.stdout
    assert "VERIFIED  examples.analysis.cauchy_sum" in result.stdout
    assert "VERIFIED  examples.analysis.square_root_of_two" in result.stdout


def test_notation_example() -> None:
    example = ROOT / "examples" / "numbers" / "notation.py"
    result = axw("check", str(example), "--policy", "extensional")
    assert result.returncode == 0, result.stdout + result.stderr
    assert "VERIFIED  examples.notation.square_nonnegative" in result.stdout
    assert "VERIFIED  examples.notation.binomial" in result.stdout
    assert "VERIFIED  examples.notation.two_constraints" in result.stdout


def test_algebra_example() -> None:
    example = ROOT / "examples" / "algebra" / "structures.py"
    result = axw("check", str(example), "--policy", "extensional")
    assert result.returncode == 0, result.stdout + result.stderr
    assert "VERIFIED  alg.instances.real_ordered_field" in result.stdout
    assert "VERIFIED  examples.algebra.involutive_group_is_commutative" in result.stdout
    assert "VERIFIED  examples.algebra.int_square_of_sum" in result.stdout
    assert "VERIFIED  examples.algebra.real_ring_identity" in result.stdout
