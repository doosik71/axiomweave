"""Order on the natural numbers (language-spec §14.6)."""

import pytest

from axiomweave import AxwTypeError, ForAll, ProofContext, Prop, Theorem, Theory, Var
from axiomweave.kernel.axioms import ARITH_STATEMENTS
from axiomweave.lib.arithmetic.order import le, le_succ, le_trans, lt, order
from axiomweave.lib.arithmetic.peano import Nat, add, numeral, succ, zero

m, n, k = Var("m", Nat), Var("n", Nat), Var("k", Nat)

THEOREMS = [
    "add_left_cancel",
    "add_eq_self",
    "add_eq_zero_right",
    "le_refl",
    "le_zero",
    "le_succ",
    "le_add",
    "le_trans",
    "succ_le_succ",
    "le_of_succ_le_succ",
    "le_succ_of_le",
    "not_succ_le_zero",
    "le_antisymm",
    "lt_irrefl",
    "lt_succ",
    "not_lt_zero",
    "le_of_lt",
    "lt_of_lt_of_le",
    "lt_of_le_of_lt",
    "lt_trans",
    "add_le_add_left",
    "add_le_add_right",
    "le_total",
    "le_lt_or_eq",
    "lt_or_ge",
]


def test_library_verifies_with_arith_axioms_only() -> None:
    report = order.check()
    assert report.ok, str(report)
    own = [r for r in report.results if r.name.startswith("arith.order.")]
    assert [r.name for r in own] == [f"arith.order.{t}" for t in THEOREMS]
    for r in own:
        assert r.axioms is not None and r.axioms <= set(ARITH_STATEMENTS)
    assert all(
        isinstance(d, Theorem) for d in order.environment() if d.name.startswith("arith.order")
    )


def test_abbreviations() -> None:
    assert str(le(m, n)) == "∃k:Nat. add(m, k) = n"
    assert str(lt(m, n)) == "∃k:Nat. add(succ(m), k) = n"
    # The bound variable avoids the arguments' names, so nothing is captured.
    captured = le(k, n)
    assert captured.var.name != "k" and str(captured) == "∃k1:Nat. add(k, k1) = n"
    with pytest.raises(AxwTypeError):
        le(Prop.symbol("P"), n)  # type: ignore[arg-type]


def test_order_used_in_a_user_theory() -> None:
    pytest.importorskip("sympy")  # ring on Nat needs SymPy
    thy = Theory("demo.order", imports=[order])

    @thy.theorem
    def two_steps() -> Prop:
        return ForAll(n, le(n, succ(succ(n))))

    @thy.proof(two_steps)
    def _(ctx: ProofContext) -> None:
        n0 = ctx.intro()
        first = ctx.spec(ctx.thm(le_succ), n0)
        second = ctx.spec(ctx.thm(le_succ), succ(n0))
        law = ctx.spec(ctx.thm(le_trans), n0, succ(n0), succ(succ(n0)))
        ctx.exact(ctx.mp(ctx.mp(law, first), second))

    @thy.theorem
    def zero_le_three() -> Prop:
        return le(zero, numeral(3))

    @thy.proof(zero_le_three)
    def _(ctx: ProofContext) -> None:
        ctx.exists(numeral(3))
        ctx.ring()

    @thy.theorem
    def le_add_right() -> Prop:
        return ForAll([m, n], le(m, add(n, m)))

    @thy.proof(le_add_right)
    def _(ctx: ProofContext) -> None:
        ctx.intro()
        n0 = ctx.intro()
        ctx.exists(n0)
        ctx.ring()

    report = thy.check()
    assert report.ok, str(report)
