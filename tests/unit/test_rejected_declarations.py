"""Kernel rejections of declarations other than theorems, the fragment of constant-only
theories, ctx.thm of a type definition and the Lean axiom comparison (evaluation §5.3,
step 1: P0-1, P0-2, P1-10)."""

import json
from pathlib import Path

import pytest

from axiomweave import (
    EXTENSIONAL_AXIOMS,
    DeclarationIssue,
    Eq,
    ForAll,
    ProofContext,
    Prop,
    Status,
    Theory,
    Var,
)
from axiomweave.backends.lean import check_axioms, export_lean
from axiomweave.core.expressions import Lam
from axiomweave.interfaces.lsp import ERROR, diagnostics_for
from axiomweave.kernel import STANDARD_AXIOMS
from axiomweave.lib.arithmetic.peano import Nat, arith
from axiomweave.lib.hol.hol import hol

n = Var("n", Nat)

BAD_MODULE = """
from axiomweave import Eq, Lam, Theory, Var
from axiomweave.lib.arithmetic.peano import Nat, arith
from axiomweave.lib.hol.hol import hol

n = Var("n", Nat)
thy = Theory("demo.badconst", imports=[hol, arith])
T = thy.typedef("T", Nat, Lam(n, Eq(n, n)))
bad = thy.const("bad", [T], Nat)  # a constant over a typedef breaks D9
"""


def bad_theory(name: str) -> tuple[Theory, object]:
    thy = Theory(name, imports=[hol, arith])
    T = thy.typedef("T", Nat, Lam(n, Eq(n, n)))
    return thy, thy.const("bad", [T], Nat)


def test_a_rejected_constant_fails_the_check_and_is_not_exported(tmp_path: Path) -> None:
    thy, _ = bad_theory("demo.reject")
    report = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert not report.ok
    assert [(i.name, i.kind, i.diagnostic.stage) for i in report.rejected] == [
        ("demo.reject.bad", "const", "kernel")
    ]
    assert isinstance(report.rejected[0], DeclarationIssue)
    assert report.rejected[0].diagnostic.code == "E_DEFINITION"
    assert "REJECTED  demo.reject.bad (const)" in str(report)
    assert "demo.reject.bad" in report._repr_html_()
    bundle = json.loads(thy.export(tmp_path / "reject.axwp").read_text(encoding="utf-8"))
    names = [d["name"] for d in bundle["declarations"]]
    assert "demo.reject.T" in names and "demo.reject.bad" not in names


def test_a_theorem_over_a_rejected_constant_is_rejected() -> None:
    thy, bad = bad_theory("demo.reject_use")
    x = Var("x", thy.environment()[-1].args[0])  # the typedef sort T

    @thy.theorem
    def uses_bad() -> Prop:
        return ForAll(x, Eq(bad(x), bad(x)))  # type: ignore[operator]

    @thy.proof(uses_bad)
    def _(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.rfl()

    report = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    own = [r for r in report.results if r.name.startswith("demo.reject_use.")]
    assert [r.status for r in own] == [Status.REJECTED]
    assert not report.ok


def test_a_rejected_bundle_without_theorems_fails() -> None:
    thy = Theory("demo.reject_bundle")

    @thy.axiom
    def extra() -> Prop:
        return Prop.symbol("P")

    report = thy.check()  # extra is not allowed
    assert report.results == ()
    assert not report.ok
    assert [(i.name, i.kind, i.diagnostic.stage) for i in report.rejected] == [
        ("demo.reject_bundle", "bundle", "environment")
    ]


def test_constant_only_theories_are_l1() -> None:
    thy = Theory("demo.fragment")
    p = thy.const("p", [], Prop)

    @thy.theorem
    def p_implies_p() -> Prop:
        return p >> p  # type: ignore[operator, no-any-return]

    @thy.proof(p_implies_p)
    def _(ctx: ProofContext) -> None:
        ctx.exact(ctx.intro())

    report = thy.check()
    assert report.ok, str(report)
    assert thy._fragment == "L1"


def test_thm_of_a_type_definition_points_to_its_laws() -> None:
    thy = Theory("demo.thm_typedef", imports=[hol, arith])
    T = thy.typedef("T", Nat, Lam(n, Eq(n, n)))

    @thy.theorem
    def trivial() -> Prop:
        return Prop.symbol("P") >> Prop.symbol("P")

    @thy.proof(trivial)
    def _(ctx: ProofContext) -> None:
        ctx.thm(T)

    result = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS).results[-1]
    assert result.status is Status.REJECTED
    assert "T.pred_law" in result.diagnostics[0].message


def test_check_json_and_lsp_report_rejected_declarations(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    from axiomweave.cli import main

    path = tmp_path / "badconst.py"
    path.write_text(BAD_MODULE, encoding="utf-8")
    assert main(["check", "--json", "--policy", "extensional", str(path)]) == 1
    result = json.loads(capsys.readouterr().out)
    (theory,) = result["theories"]
    assert theory["ok"] is False
    assert [(r["name"], r["kind"], r["code"]) for r in theory["rejected"]] == [
        ("demo.badconst.bad", "const", "E_DEFINITION")
    ]
    diagnostics, _ = diagnostics_for(result, path)
    (shown,) = [d for d in diagnostics if "demo.badconst.bad" in d["message"]]
    assert shown["severity"] == ERROR and shown["range"]["start"]["line"] == 0


def test_lean_axiom_check_reports_an_unused_user_axiom(tmp_path: Path) -> None:
    thy = Theory("demo.lean_ax")

    @thy.axiom
    def bad_ax() -> Prop:
        return Prop.symbol("P")

    @thy.theorem
    def identity() -> Prop:
        return Prop.symbol("Q") >> Prop.symbol("Q")

    @thy.proof(identity)
    def _(ctx: ProofContext) -> None:
        ctx.exact(ctx.intro())

    allowed = [*STANDARD_AXIOMS, bad_ax.name]
    assert thy.check(allowed_axioms=allowed).ok
    data = thy.export(tmp_path / "lean_ax.axwp").read_bytes()
    policy = {**{k: v for k, v in EXTENSIONAL_AXIOMS.items() if k in STANDARD_AXIOMS}}
    policy[bad_ax.name] = bad_ax.to_json()["hash"]
    export = export_lean(data, policy)
    # the kernel records no axiom for identity, so a Lean dependency on bad_ax is a mismatch
    wrong = "'demo.lean_ax.identity' depends on axioms: [demo.lean_ax.bad_ax]\n"
    problems = check_axioms(export, wrong)
    assert len(problems) == 1 and "demo.lean_ax.bad_ax" in problems[0]
    right = "'demo.lean_ax.identity' does not depend on any axioms\n"
    assert check_axioms(export, right) == []
