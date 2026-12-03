"""Multiplication, divisibility and division with remainder (language-spec §14.7)."""

import pytest

from axiomweave import AxwTypeError, ForAll, ProofContext, Prop, Theorem, Theory, Var
from axiomweave.kernel.axioms import ARITH_STATEMENTS
from axiomweave.lib.arithmetic.divisibility import divisibility, dvd, dvd_trans
from axiomweave.lib.arithmetic.peano import Nat, mul, numeral

m, n, k = Var("m", Nat), Var("n", Nat), Var("k", Nat)

THEOREMS = [
    "add_eq_zero_left",
    "add_right_cancel",
    "mul_eq_zero",
    "mul_left_cancel",
    "eq_one_of_mul_eq_one",
    "pos_of_ne_zero",
    "le_mul_succ",
    "mul_le_mul_left",
    "le_of_mul_le_mul_left",
    "dvd_refl",
    "dvd_zero",
    "one_dvd",
    "eq_zero_of_zero_dvd",
    "dvd_mul_right",
    "dvd_mul_left",
    "dvd_trans",
    "dvd_mul_of_dvd",
    "dvd_add",
    "dvd_add_right",
    "dvd_antisymm",
    "le_of_dvd",
    "exists_div_mod",
    "quot_le_of_mul_add_eq",
    "div_mod_unique",
]


def test_library_verifies_with_arith_axioms_only() -> None:
    report = divisibility.check()
    assert report.ok, str(report)
    own = [r for r in report.results if r.name.startswith("arith.divisibility.")]
    assert [r.name for r in own] == [f"arith.divisibility.{t}" for t in THEOREMS]
    for r in own:
        assert r.axioms is not None and r.axioms <= set(ARITH_STATEMENTS)
    assert all(
        isinstance(d, Theorem)
        for d in divisibility.environment()
        if d.name.startswith("arith.divisibility")
    )


def test_abbreviation() -> None:
    assert str(dvd(m, n)) == "∃k:Nat. mul(m, k) = n"
    captured = dvd(k, n)  # the bound variable avoids the arguments' names
    assert captured.var.name != "k" and str(captured) == "∃k1:Nat. mul(k, k1) = n"
    with pytest.raises(AxwTypeError):
        dvd(Prop.symbol("P"), n)  # type: ignore[arg-type]


def test_divisibility_used_in_a_user_theory() -> None:
    pytest.importorskip("sympy")  # ring on Nat needs SymPy
    thy = Theory("demo.divisibility", imports=[divisibility])
    two, four, eight = numeral(2), numeral(4), numeral(8)

    @thy.theorem
    def two_dvd_eight() -> Prop:
        return dvd(two, eight)

    @thy.proof(two_dvd_eight)
    def _(ctx: ProofContext) -> None:
        first = ctx.have(dvd(two, four))
        with ctx.focus():
            ctx.exists(two)
            ctx.ring()
        second = ctx.have(dvd(four, eight))
        with ctx.focus():
            ctx.exists(two)
            ctx.ring()
        law = ctx.spec(ctx.thm(dvd_trans), two, four, eight)
        ctx.exact(ctx.mp(ctx.mp(law, first), second))

    @thy.theorem
    def dvd_square() -> Prop:
        return ForAll(n, dvd(n, mul(n, n)))

    @thy.proof(dvd_square)
    def _(ctx: ProofContext) -> None:
        ctx.prove()

    report = thy.check()
    assert report.ok, str(report)
