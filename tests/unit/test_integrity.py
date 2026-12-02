"""Integrity of expressions and proof state (evaluation §5.3, step 2: P0-4, P0-5, P0-6 and
the name leaks of cases, obtain and funext)."""

import pytest

from axiomweave import (
    EXTENSIONAL_AXIOMS,
    Eq,
    Exists,
    ForAll,
    Fun,
    Implies,
    Lam,
    ProofContext,
    Prop,
    Status,
    Theory,
    Var,
)
from axiomweave.errors import TacticError
from axiomweave.language.linform import LinearNormalizer
from axiomweave.language.notation import system_of
from axiomweave.lib.arithmetic.peano import Nat, arith
from axiomweave.lib.hol.hol import hol
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers import integer as I
from axiomweave.lib.numbers.real import Real

sorts = Theory("demo.integrity.sorts")
A, B = sorts.sort("A"), sorts.sort("B")
xa, xb = Var("x", A), Var("x", B)
P, Q = Prop.symbol("P"), Prop.symbol("Q")


def sorts_of(prop: Prop) -> dict[str, object]:
    return prop.var_sorts()


# --- P0-4: substitution and abstraction ------------------------------------------------


def test_substitution_renames_a_binder_whose_name_would_get_two_sorts() -> None:
    inner = ForAll(xb, Eq(xb, xb))
    result = ForAll(xa, P).substitute({"P": inner})  # was: AxwTypeError
    assert result.var.sort == A and result.var.name != "x"
    assert result.body == inner
    sibling = (ForAll(xa, Eq(xa, xa)) & P).substitute({"P": inner})  # not under the binder
    assert sibling.right == inner and sibling.left.var.name != "x"


def test_substitution_without_clash_keeps_names() -> None:
    a = Var("a", A)
    prop = ForAll(xa, Eq(xa, a))
    assert prop.subst_var(a, Var("b", A)) == ForAll(xa, Eq(xa, Var("b", A)))
    assert prop.subst_var(a, Var("b", A)).var.name == "x"


def test_term_substitution_renames_bound_names_too() -> None:
    f = Var("f", Fun(B, B))
    target = ForAll(xa, Eq(xa, xa)) & Eq(f, f)
    result = target.subst_var(f, Lam(xb, xb))  # λx:B. x next to ∀x:A
    assert result.right == Eq(Lam(xb, xb), Lam(xb, xb))
    assert result.left.var.name != "x"


def test_abstraction_does_not_capture() -> None:
    a = Var("a", A)
    result = ForAll(xa, Eq(xa, a)).abstract(a, xa)  # was: ∀x. x = x
    assert xa.key in result.free_vars()
    assert result.var.name != "x" and result.body == Eq(result.var, xa)


def test_typedef_laws_avoid_names_bound_in_the_predicate() -> None:
    # pred binds t and g; the laws use t (pred_law) and g (lift_law) with the sort T
    t, g = Var("t", Nat), Var("g", Nat)
    thy = Theory("demo.integrity.typedef", imports=[hol, arith])
    n = Var("n", Nat)
    T = thy.typedef("T", Nat, Lam(n, Exists(t, Exists(g, Eq(n, t)))))
    assert T.pred_law.statement.free_vars() == frozenset()
    assert str(T.inj_law.statement).startswith("∀t:T. ∀u:T.")  # no clash: names kept
    law = T.lift_law(())  # was: AxwTypeError (g used with sorts Nat and T)
    assert law.free_vars() == frozenset() and law.var_sorts()["g"] == Nat


# --- P0-5: failed tactics leave the proof state as it was -----------------------------


def test_failed_linarith_leaves_the_goal() -> None:
    x = Var("x", Real)
    thy = Theory("demo.integrity.linarith", imports=[AN.analysis])
    seen: list[object] = []

    @thy.theorem
    def square() -> Prop:
        return ForAll(x, AN.le(AN.zero, x * x))

    @thy.proof(square)
    def _(ctx: ProofContext) -> None:
        x0 = ctx.intro()
        before = ctx.goals
        with pytest.raises(TacticError):
            ctx.linarith()  # x·x is an atom: no linear proof
        seen.append(ctx.goals == before and len(ctx._stack) == 1)
        ctx.exact(ctx.spec(ctx.thm(AN.sq_nonneg), x0))

    result = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS).results[-1]
    assert result.status is Status.VERIFIED, str(result)
    assert seen == [True]


def test_focus_restores_the_goal_after_an_exception_or_an_open_goal() -> None:
    thy = Theory("demo.integrity.focus")
    seen: list[object] = []

    @thy.theorem
    def keep() -> Prop:
        return P >> (Q >> P)

    @thy.proof(keep)
    def _(ctx: ProofContext) -> None:
        h = ctx.intro()
        before = ctx.goals
        with pytest.raises(RuntimeError), ctx.focus():
            ctx.intro()
            raise RuntimeError("inside the block")
        seen.append(ctx.goals == before and len(ctx._stack) == 1)
        with pytest.raises(TacticError), ctx.focus():
            pass  # the goal is not closed
        seen.append(ctx.goals == before and len(ctx._stack) == 1)
        ctx.intro()
        ctx.exact(h)

    assert thy.check().results[-1].status is Status.VERIFIED
    assert seen == [True, True]


def test_cases_obtain_and_funext_check_names_before_changing_anything() -> None:
    thy = Theory("demo.integrity.names", imports=[hol, arith])
    n = Var("n", Nat)
    R = Prop.symbol("R", Nat)
    f = Var("f", Fun(Nat, Nat))

    @thy.theorem
    def swap() -> Prop:
        return (P | Q) >> (Q | P)

    @thy.proof(swap)
    def _(ctx: ProofContext) -> None:
        h = ctx.intro()
        before = ctx.goals
        for names in (("a", "1bad"), ("a", "a")):
            with pytest.raises(TacticError):
                ctx.cases(h, names=names)
            assert ctx.goals == before
        p, q = ctx.cases(h, names=("a", "b"))  # "a" did not leak
        with ctx.focus():
            ctx.right()
            ctx.exact(p)
        ctx.left()
        ctx.exact(q)

    @thy.theorem
    def witness() -> Prop:
        return Implies(Exists(n, R(n)), Exists(n, R(n)))

    @thy.proof(witness)
    def _(ctx: ProofContext) -> None:
        h = ctx.intro()
        with pytest.raises(TacticError):
            ctx.obtain(h, names=("w", "1bad"))
        w, hw = ctx.obtain(h, names=("w", "hw"))  # "w" did not leak
        ctx.exists(w)
        ctx.exact(hw)

    @thy.theorem
    def same() -> Prop:
        return ForAll(f, Eq(f, f))

    @thy.proof(same)
    def _(ctx: ProofContext) -> None:
        ctx.intro()
        before = ctx.goals
        with pytest.raises(TacticError):
            ctx.funext("1bad")
        assert ctx.goals == before  # the goal was not turned into ∀x. f(x) = f(x)
        ctx.rfl()

    report = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    own = [r for r in report.results if r.name.startswith("demo.integrity.names.")]
    assert [r.status for r in own] == [Status.VERIFIED] * 3, [str(r) for r in own]


# --- P0-6: congruence of a reflexive equation -----------------------------------------


def test_linear_normalizer_congr_of_a_reflexive_equation() -> None:
    i = Var("i", I.Int)
    thy = Theory("demo.integrity.congr", imports=[I.integer])
    seen: list[object] = []

    @thy.theorem
    def refl_congr() -> Prop:
        return ForAll(i, Eq(i, i))

    @thy.proof(refl_congr)
    def _(ctx: ProofContext) -> None:
        i0 = ctx.intro()
        system = system_of(I.Int)
        assert system is not None and system.linarith is not None
        normalizer = LinearNormalizer(
            ctx,
            I.Int,
            system.add,  # type: ignore[arg-type]
            system.mul,  # type: ignore[arg-type]
            system.neg,  # type: ignore[arg-type]
            I.zero,
            I.one,
            system.ring,  # type: ignore[arg-type]
            system.view,  # type: ignore[arg-type]
            system.linarith.identities,
        )
        fact = normalizer.congr(ctx.refl(i0), lambda z: I.add(z, I.one))
        seen.append(fact.prop == Eq(I.add(i0, I.one), I.add(i0, I.one)))  # was: i = i
        _form, normal = normalizer.normalize(I.neg(I.one))
        seen.append(normal.prop.sides[0] == I.neg(I.one))
        ctx.rfl()

    assert thy.check(allowed_axioms=EXTENSIONAL_AXIOMS).results[-1].status is Status.VERIFIED
    assert seen == [True, True]
