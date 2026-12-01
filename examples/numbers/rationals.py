"""Integers and rational numbers (M12c, language-spec §20).

Run: uv run axw check examples/numbers/rationals.py --policy extensional

`num.int` and `num.rat` build Int and Rat as type definitions over classes of
representatives, without new axioms (logic-spec §19.8). The examples below compute with
literals and use the library theorems: signs, equal fractions, reducing a fraction,
0 and the inverse (inv(0) = 0), the order, and decidability without classical.em.
"""

from axiomweave import Eq, ForAll, ProofContext, Prop, Theory, Var
from axiomweave.lib.arithmetic.peano import mul as nmul
from axiomweave.lib.arithmetic.peano import numeral, succ
from axiomweave.lib.arithmetic.peano import zero as nzero
from axiomweave.lib.numbers import integer as I
from axiomweave.lib.numbers import rational as R
from axiomweave.lib.numbers.integer import Int
from axiomweave.lib.numbers.rational import Rat

thy = Theory("examples.numbers", imports=[R.rational])

i, j = Var("i", Int), Var("j", Int)
x, y = Var("x", Rat), Var("y", Rat)


# --- integers -----------------------------------------------------------------------------


@thy.theorem
def int_sign() -> Prop:
    """(−2)·(−3) = 6."""
    return Eq(I.mul(Int(-2), Int(-3)), Int(6))


@thy.proof(int_sign)
def _prove_int_sign(ctx: ProofContext) -> None:
    ctx.exact(I.ring_eq(ctx, I.mul(Int(-2), Int(-3)), Int(6)))


@thy.theorem
def int_neg_mul_neg() -> Prop:
    return ForAll([i, j], Eq(I.mul(I.neg(i), I.neg(j)), I.mul(i, j)))


@thy.proof(int_neg_mul_neg)
def _prove_int_neg_mul_neg(ctx: ProofContext) -> None:
    i0, j0 = ctx.intro(), ctx.intro()
    ctx.exact(I.ring_eq(ctx, I.mul(I.neg(i0), I.neg(j0)), I.mul(i0, j0)))


@thy.theorem
def int_square_nonneg() -> Prop:
    """0 ≤ i·i, by the sign of i (no classical.em)."""
    return ForAll(i, I.le(I.zero, I.mul(i, i)))


@thy.proof(int_square_nonneg)
def _prove_int_square_nonneg(ctx: ProofContext) -> None:
    i0 = ctx.intro()
    positive, rest = ctx.cases(ctx.spec(ctx.thm(I.sign_cases), i0))
    with ctx.focus():
        k0, e = ctx.obtain(positive)
        ctx.rewrite(e)
        square = I.mul(I.of_nat(succ(k0)), I.of_nat(succ(k0)))
        ctx.exists(nmul(succ(k0), succ(k0)))
        ctx.exact(I.ring_eq(ctx, I.add(I.zero, I.of_nat(nmul(succ(k0), succ(k0)))), square))
    with ctx.focus():
        at_zero, negative = ctx.cases(rest)
        with ctx.focus():
            ctx.rewrite(at_zero)
            ctx.exists(nzero)
            ctx.exact(I.ring_eq(ctx, I.add(I.zero, I.of_nat(nzero)), I.mul(I.zero, I.zero)))
        with ctx.focus():
            k0, e = ctx.obtain(negative)
            ctx.rewrite(e)
            minus = I.neg(I.of_nat(succ(k0)))
            ctx.exists(nmul(succ(k0), succ(k0)))
            lhs = I.add(I.zero, I.of_nat(nmul(succ(k0), succ(k0))))
            ctx.exact(I.ring_eq(ctx, lhs, I.mul(minus, minus)))


@thy.theorem
def int_order() -> Prop:
    """−1 < 2."""
    return I.lt(Int(-1), Int(2))


@thy.proof(int_order)
def _prove_int_order(ctx: ProofContext) -> None:
    ctx.exists(numeral(2))  # −1 + 3 = 2
    ctx.exact(I.ring_eq(ctx, I.add(Int(-1), I.of_nat(numeral(3))), Int(2)))


# --- fractions ----------------------------------------------------------------------------


def _closed(name: str, lhs: object, rhs: object, doc: str) -> None:
    """A theorem lhs = rhs between closed rational terms, proved by representatives."""

    def statement() -> Prop:
        return Eq(lhs, rhs)  # type: ignore[arg-type]

    statement.__name__ = name
    statement.__doc__ = doc
    handle = thy.theorem(statement)

    @thy.proof(handle)
    def _prove(ctx: ProofContext) -> None:
        ctx.exact(R.ring_eq(ctx, lhs, rhs))  # type: ignore[arg-type]


_closed("equal_fractions", Rat(1, 2), Rat(2, 4), "1/2 = 2/4.")
_closed("negative_denominator", Rat(1, -2), R.neg(Rat(1, 2)), "1/(−2) = −(1/2).")
_closed("reduce_fraction", Rat(6, 4), Rat(3, 2), "6/4 = 3/2.")
_closed("zero_numerator", Rat(0, 5), R.zero, "0/5 = 0.")
_closed("sum_of_fractions", R.add(Rat(1, 2), Rat(1, 3)), Rat(5, 6), "1/2 + 1/3 = 5/6.")
_closed("product_of_signs", R.mul(Rat(-2, 3), Rat(-3, 4)), Rat(1, 2), "(−2/3)·(−3/4) = 1/2.")


@thy.theorem
def inverse_of_fraction() -> Prop:
    """inv(−2/3) = −3/2."""
    return Eq(R.inv(Rat(-2, 3)), Rat(-3, 2))


@thy.proof(inverse_of_fraction)
def _prove_inverse_of_fraction(ctx: ProofContext) -> None:
    ctx.exact(ctx.spec(ctx.thm(R.inv_mk_neg), numeral(1), numeral(2)))


@thy.theorem
def division() -> Prop:
    """(1/2) / (3/4) = 2/3."""
    return Eq(R.div(Rat(1, 2), Rat(3, 4)), Rat(2, 3))


@thy.proof(division)
def _prove_division(ctx: ProofContext) -> None:
    ctx.rewrite(ctx.spec(ctx.thm(R.inv_mk_pos), numeral(2), numeral(3)))  # inv(3/4) = 4/3
    ctx.exact(R.ring_eq(ctx, R.mul(Rat(1, 2), Rat(4, 3)), Rat(2, 3)))


@thy.theorem
def divide_by_zero() -> Prop:
    """The convention x / 0 = 0."""
    return ForAll(x, Eq(R.div(x, R.zero), R.zero))


@thy.proof(divide_by_zero)
def _prove_divide_by_zero(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.rewrite(ctx.thm(R.inv_zero))
    ctx.exact(ctx.spec(ctx.thm(R.mul_zero), x0))


@thy.theorem
def zero_or_inverse() -> Prop:
    """Every x is 0 or has x · inv(x) = 1: decidable equality, no classical.em."""
    return ForAll(x, Eq(x, R.zero) | Eq(R.mul(x, R.inv(x)), R.one))


@thy.proof(zero_or_inverse)
def _prove_zero_or_inverse(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    same, different = ctx.cases(ctx.spec(ctx.thm(R.eq_dec), x0, R.zero))
    with ctx.focus():
        ctx.left()
        ctx.exact(same)
    with ctx.focus():
        ctx.right()
        ctx.exact(ctx.mp(ctx.spec(ctx.thm(R.mul_inv), x0), different))


@thy.theorem
def third_below_half() -> Prop:
    """1/3 < 1/2, since 1/3 + 1/6 = 1/2."""
    return R.lt(Rat(1, 3), Rat(1, 2))


@thy.proof(third_below_half)
def _prove_third_below_half(ctx: ProofContext) -> None:
    ctx.exists(nzero)
    ctx.exists(numeral(5))
    ctx.exact(R.ring_eq(ctx, R.add(Rat(1, 3), Rat(1, 6)), Rat(1, 2)))


@thy.theorem
def embedding() -> Prop:
    """The embedding Nat → Rat preserves addition: 2 + 3 = 5."""
    two, three = R.of_nat(numeral(2)), R.of_nat(numeral(3))
    return Eq(R.add(two, three), R.of_nat(numeral(5)))


@thy.proof(embedding)
def _prove_embedding(ctx: ProofContext) -> None:
    two, three = R.of_nat(numeral(2)), R.of_nat(numeral(3))
    ctx.exact(R.ring_eq(ctx, R.add(two, three), R.of_nat(numeral(5))))
