"""Fragment L4 in the DSL: types, λ, application, tactics, the hol library and Lean
(language-spec §18, logic-spec §18)."""

import importlib.util
import json
import shutil
import subprocess
from pathlib import Path

import pytest

from axiomweave import (
    EXTENSIONAL_AXIOMS,
    Eq,
    Exists,
    Falsehood,
    ForAll,
    Fun,
    Lam,
    Prop,
    SortParam,
    Status,
    Term,
    Theory,
    Var,
)
from axiomweave.backends.lean import LEAN_AXIOMS, check_axioms, export_lean
from axiomweave.errors import AxwTypeError, TacticError
from axiomweave.language.proof import ProofContext
from axiomweave.lib.arithmetic.peano import Nat, add, arith, succ, zero
from axiomweave.lib.hol.function import comp, function, id_
from axiomweave.lib.hol.hol import hol
from axiomweave.lib.hol.nat import nat
from axiomweave.lib.hol.set import set_theory, union

# --- types, variables, λ and β (language-spec §18.2–18.4) ------------------------------


def test_function_types() -> None:
    assert Fun(Nat, Nat, Prop) == Fun(Nat, Fun(Nat, Prop))
    assert str(Fun(Fun(Nat, Prop), Prop)) == "(Nat → Prop) → Prop"
    assert Fun(Nat, Prop) != Fun(Nat, Nat)
    with pytest.raises(AxwTypeError):
        Fun(Nat)
    with pytest.raises(AxwTypeError):
        Fun(Nat, 3)


def test_variables_of_higher_types() -> None:
    p = Var("P", Fun(Nat, Prop))
    q = Var("Q", Prop)
    n = Var("n", Nat)
    assert isinstance(p, Term) and p.type == Fun(Nat, Prop)
    assert isinstance(q, Prop) and str(q) == "Q"
    assert isinstance(p(n), Prop) and str(p(n)) == "P(n)"
    r = Var("R", Fun(Nat, Nat, Prop))
    partial = r(n)
    assert isinstance(partial, Term) and partial.type == Fun(Nat, Prop)
    assert partial(zero) == r(n, zero)
    with pytest.raises(AxwTypeError):
        p(p)  # argument type
    with pytest.raises(AxwTypeError):
        p(n, n)  # too many arguments
    with pytest.raises(AxwTypeError):
        n(n)  # not a function


def test_application_of_a_lambda_reduces() -> None:
    n, m = Var("n", Nat), Var("m", Nat)
    assert Lam(n, add(n, n))(zero) == add(zero, zero)
    f = Var("f", Fun(Nat, Nat))
    twice = Lam([f, n], f(f(n)))
    assert twice(Lam(m, succ(m)), zero) == succ(succ(zero))
    # A λ applied inside a proposition reduces as well.
    p = Var("P", Fun(Nat, Prop))
    assert ForAll(p, p(zero)).body.subst_var(p, Lam(n, Eq(n, n))) == Eq(zero, zero)


def test_substitution_avoids_capture_under_lambda() -> None:
    x, y = Var("x", Nat), Var("y", Nat)
    k = Lam(x, Lam(y, add(x, y)))
    inner = k(y)  # λy'. y + y'
    assert isinstance(inner, Term) and inner.tag == "lam"
    assert inner(zero) == add(y, zero)


def test_lambda_alpha_equivalence_and_no_eta() -> None:
    x, y = Var("x", Nat), Var("y", Nat)
    assert Lam(x, x) == Lam(y, y)
    assert hash(Lam(x, succ(x))) == hash(Lam(y, succ(y)))
    f = Var("f", Fun(Nat, Nat))
    assert Lam(x, f(x)) != f  # η is not a conversion (logic-spec §18.4)


def test_equality_and_quantifiers_at_higher_types() -> None:
    p, q = Var("P", Prop), Var("Q", Prop)
    f, g = Var("f", Fun(Nat, Nat)), Var("g", Fun(Nat, Nat))
    assert str(Eq(p, q)) == "P = Q"
    assert str(ForAll([f, g], Eq(f, g))) == "∀f:Nat → Nat. ∀g:Nat → Nat. f = g"
    assert str(Exists(p, p)) == "∃P:Prop. P"
    with pytest.raises(AxwTypeError):
        Eq(f, p)
    assert ForAll(p, p).is_higher_order()
    assert not ForAll(Var("n", Nat), Eq(zero, zero)).is_higher_order()


def test_prop_is_not_a_sort_parameter_name() -> None:
    with pytest.raises(AxwTypeError):
        SortParam("prop")


# --- elaboration and the kernel (language-spec §18.7) ---------------------------------


def test_higher_order_induction_matches_the_kernel_example() -> None:
    report = nat.check()
    assert report.ok, report
    bundle = nat._export
    assert bundle is not None and bundle["fragment"] == "L4"
    decl = next(d for d in bundle["declarations"] if d["name"] == "hol.nat.induction")
    z = ["app", "arith.zero", []]
    assert decl["statement"] == [
        "forall",
        ["fun", "arith.Nat", "prop"],
        [
            "imp",
            ["call", 0, [z]],
            [
                "imp",
                [
                    "forall",
                    "arith.Nat",
                    [
                        "imp",
                        ["call", 1, [["var", 0]]],
                        ["call", 1, [["app", "arith.succ", [["var", 0]]]]],
                    ],
                ],
                ["forall", "arith.Nat", ["call", 1, [["var", 0]]]],
            ],
        ],
    ]
    assert decl["axioms"] == ["arith.induction"]


def _theorem(statement: Prop, proof: object, imports: list[Theory] | None = None) -> Status:
    thy = Theory("demo.l4.case", imports=imports or [arith])

    @thy.theorem
    def t() -> Prop:
        return statement

    thy.proof(t)(proof)  # type: ignore[arg-type]
    report = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS if imports else None)
    if not report.ok:
        print(report)
    return report.results[-1].status


def test_tactics_with_higher_order_binders() -> None:
    p = Var("P", Prop)
    n = Var("n", Nat)

    def proof(ctx: ProofContext) -> None:
        h = ctx.intro()  # ∀P:Prop. P
        ctx.exact(ctx.spec(h, Falsehood))

    assert _theorem(ForAll(p, p) >> Falsehood, proof) is Status.VERIFIED

    def exists_proof(ctx: ProofContext) -> None:
        ctx.exists(Lam(n, Eq(n, n)))
        ctx.intro()
        ctx.rfl()

    q = Var("Q", Fun(Nat, Prop))
    assert _theorem(Exists(q, ForAll(n, q(n))), exists_proof) is Status.VERIFIED

    def intro_prop(ctx: ProofContext) -> None:
        var = ctx.intro()
        assert isinstance(var, Prop)
        h = ctx.intro()
        ctx.exact(h)

    assert _theorem(ForAll(p, p >> p), intro_prop) is Status.VERIFIED


def test_apply_solves_higher_order_patterns() -> None:
    n = Var("n", Nat)
    goal = ForAll(n, Eq(add(zero, n), n))

    def proof(ctx: ProofContext) -> None:
        from axiomweave.lib.arithmetic.peano import add_succ, add_zero
        from axiomweave.lib.hol.nat import induction

        ctx.apply(ctx.thm(induction))  # ?P := λn. 0 + n = n
        ctx.exact(ctx.spec(ctx.thm(add_zero), zero))
        x = ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(add_succ), zero, x))
        ctx.rewrite(ih)
        ctx.rfl()

    assert _theorem(goal, proof, [nat]) is Status.VERIFIED


def test_apply_without_a_pattern_asks_for_spec() -> None:
    q = Var("Q", Fun(Nat, Prop))
    n = Var("n", Nat)

    def proof(ctx: ProofContext) -> None:
        h = ctx.intro()  # ∀Q. Q(0)
        with pytest.raises(TacticError, match="ctx.spec"):
            ctx.apply(h)  # the goal 1 = 1 has no Q(0) pattern: ?Q is applied to a constant
        ctx.exact(ctx.spec(h, Lam(n, Eq(n, n))))

    statement = ForAll(q, q(zero)) >> Eq(zero, zero)
    assert _theorem(statement, proof) is Status.VERIFIED


def test_funext_and_propext_tactics() -> None:
    n = Var("n", Nat)
    f = Var("f", Fun(Nat, Nat))

    def eta(ctx: ProofContext) -> None:
        ctx.intro()
        x = ctx.funext()
        assert isinstance(x, Term)
        ctx.rfl()

    assert _theorem(ForAll(f, Eq(Lam(n, f(n)), f)), eta, [arith, hol]) is Status.VERIFIED

    def no_functions(ctx: ProofContext) -> None:
        with pytest.raises(TacticError, match="functions"):
            ctx.funext()
        with pytest.raises(TacticError, match="propositions"):
            ctx.propext()
        ctx.rfl()

    assert _theorem(Eq(zero, zero), no_functions, [arith, hol]) is Status.VERIFIED

    def missing(ctx: ProofContext) -> None:
        ctx.intro()
        with pytest.raises(TacticError, match="hol"):
            ctx.funext()
        ctx.rfl()  # fails: the goal is λn. f(n) = f

    assert _theorem(ForAll(f, Eq(Lam(n, f(n)), f)), missing) is Status.REJECTED


def test_extensional_axioms_need_the_extensional_policy() -> None:
    report = hol.check()
    assert not report.ok
    assert "EXTENSIONAL_AXIOMS" in str(report)
    report = hol.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok
    axioms = {r.name: r.axioms for r in report.results}
    assert axioms["hol.congr_fun"] == frozenset()
    assert axioms["hol.eta"] == {"hol.funext"}
    assert axioms["hol.eq_of_iff"] == {"hol.propext"}


def test_hol_library_dependencies() -> None:
    for theory in (function, set_theory):
        report = theory.check(allowed_axioms=EXTENSIONAL_AXIOMS)
        assert report.ok, report
    axioms = {r.name: r.axioms for r in set_theory.check(allowed_axioms=EXTENSIONAL_AXIOMS).results}
    assert axioms["hol.set.subset_trans"] == frozenset()
    assert axioms["hol.set.preimage_inter"] == frozenset()
    assert axioms["hol.set.union_comm"] == {"hol.funext", "hol.propext"}
    axioms = {r.name: r.axioms for r in function.check(allowed_axioms=EXTENSIONAL_AXIOMS).results}
    assert axioms["hol.function.comp_assoc"] == frozenset()
    assert axioms["hol.function.id_comp"] == {"hol.funext"}


def test_meta_level_abbreviations_are_beta_normal() -> None:
    A = SortParam("A")
    f = Var("f", Fun(A, A))
    assert comp(id_(A), f) == Lam(Var("x", A), f(Var("x", A)))
    s, t = Var("S", Fun(A, Prop)), Var("T", Fun(A, Prop))
    x = Var("x", A)
    assert union(s, t)(x) == (s(x) | t(x))


# --- automation and Z3 (language-spec §18.8) ----------------------------------------


def test_automation_treats_higher_order_parts_as_atoms() -> None:
    p = Var("P", Fun(Nat, Prop))
    n = Var("n", Nat)

    def by_auto(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.intro()
        ctx.auto()

    statement = ForAll(p, ForAll(n, (p(n) & p(zero)) >> (p(zero) & p(n))))
    assert _theorem(statement, by_auto) is Status.VERIFIED

    def by_prove(ctx: ProofContext) -> None:
        ctx.prove(timeout=20)

    assert _theorem(statement, by_prove) is Status.VERIFIED


@pytest.mark.skipif(importlib.util.find_spec("z3") is None, reason="z3 not installed")
def test_counterexample_is_unknown_for_higher_order_goals() -> None:
    from axiomweave.backends.smt import counterexample

    p = Var("P", Prop)
    result = counterexample(ForAll(p, p))
    assert result.status == "unknown"
    assert "higher-order" in result.reason


# --- Lean export (language-spec §18.8) ------------------------------------------------


def test_lean_export_of_higher_order_theories(tmp_path: Path) -> None:
    assert set_theory.check(allowed_axioms=EXTENSIONAL_AXIOMS).ok
    path = set_theory.export(tmp_path / "set.axwp")
    export = export_lean(path.read_bytes(), EXTENSIONAL_AXIOMS)
    text = export.text
    assert "(fun _ _ h => _root_.funext h)" in text
    assert "_root_.propext" in text
    assert "#print axioms «hol».«set».«set_ext»" in text
    lean = shutil.which("lean")
    if lean is None:
        pytest.skip("`lean` not found; the generated text is not compiled")
    target = tmp_path / "set.lean"
    target.write_text(text, encoding="utf-8")
    checked = subprocess.run(
        [lean, str(target)], capture_output=True, text=True, encoding="utf-8", check=False
    )
    assert checked.returncode == 0, checked.stdout + checked.stderr
    assert check_axioms(export, checked.stdout) == []


def test_lean_axiom_check_reports_unexplained_axioms(tmp_path: Path) -> None:
    assert hol.check(allowed_axioms=EXTENSIONAL_AXIOMS).ok
    path = hol.export(tmp_path / "hol.axwp")
    export = export_lean(path.read_bytes(), EXTENSIONAL_AXIOMS)
    output = (
        "'hol.congr_fun' depends on axioms: [propext]\n"  # congr_fun uses no axiom
        "'hol.eta' depends on axioms: [Quot.sound]\n"
        "'hol.iff_of_eq' does not depend on any axioms\n"
        "'hol.eq_of_iff' depends on axioms: [propext]\n"
    )
    problems = check_axioms(export, output)
    assert len(problems) == 1 and problems[0].startswith("hol.congr_fun")
    assert LEAN_AXIOMS["hol.funext"] == {"Quot.sound"}
    assert check_axioms(export, "") != []  # missing output is a failure too


def test_certificates_record_the_l4_fragment(tmp_path: Path) -> None:
    assert function.check(allowed_axioms=EXTENSIONAL_AXIOMS).ok
    path = function.export(tmp_path / "function.axwp")
    bundle = json.loads(path.read_text(encoding="utf-8"))
    assert bundle["fragment"] == "L4"
    by_name = {d["name"]: d for d in bundle["declarations"]}
    assert by_name["hol.funext"]["hash"] == EXTENSIONAL_AXIOMS["hol.funext"]
    assert by_name["hol.propext"]["hash"] == EXTENSIONAL_AXIOMS["hol.propext"]
