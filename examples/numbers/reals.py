"""Dedekind real numbers (M12d, language-spec §21).

Run: uv run axw check examples/numbers/reals.py --policy extensional

`num.real` builds Real as the type of Dedekind cuts of rational numbers, with no new
axiom. The order is total and x + (−x) = 0 only with classical.em, which the axiom
dependencies show (and so do the field laws built on them); completeness is the theorem
`lub_exists`, and every x ≥ 0 has a square root.
"""

from axiomweave import Eq, Exists, ForAll, Lam, ProofContext, Prop, Theory, Var
from axiomweave.lib.arithmetic.peano import numeral
from axiomweave.lib.arithmetic.peano import zero as nzero
from axiomweave.lib.numbers import integer as I
from axiomweave.lib.numbers import rational as R
from axiomweave.lib.numbers import real as RE
from axiomweave.lib.numbers.rational import Rat
from axiomweave.lib.numbers.real import Real

thy = Theory("examples.reals", imports=[RE.real])

x, w = Var("x", Real), Var("w", Real)
a = Var("a", Rat)


@thy.theorem
def halves() -> Prop:
    """1/2 + 1/2 = 1 in the reals."""
    half = RE.of_rat(Rat(1, 2))
    return Eq(RE.add(half, half), RE.one)


@thy.proof(halves)
def _prove_halves(ctx: ProofContext) -> None:
    v = Var("_v", Rat)
    to_sum = ctx.symm(ctx.spec(ctx.thm(RE.of_rat_add), Rat(1, 2), Rat(1, 2)))
    value = R.ring_eq(ctx, R.add(Rat(1, 2), Rat(1, 2)), R.one)
    ctx.exact(ctx.trans(to_sum, ctx.congr(value, (v, RE.of_rat(v)))))


@thy.theorem
def third_below_half() -> Prop:
    return RE.lt(RE.of_rat(Rat(1, 3)), RE.of_rat(Rat(1, 2)))


@thy.proof(third_below_half)
def _prove_third_below_half(ctx: ProofContext) -> None:
    rational = ctx.have(R.lt(Rat(1, 3), Rat(1, 2)))
    with ctx.focus():
        ctx.exists(nzero)
        ctx.exists(numeral(5))
        ctx.exact(R.ring_eq(ctx, R.add(Rat(1, 3), Rat(1, 6)), Rat(1, 2)))
    forward = ctx.and_left(ctx.spec(ctx.thm(RE.of_rat_lt), Rat(1, 3), Rat(1, 2)))
    ctx.exact(ctx.mp(forward, rational))


@thy.theorem
def opposite() -> Prop:
    """x + (−x) = 0 (classical: see the axioms)."""
    return ForAll(x, Eq(RE.add(x, RE.neg(x)), RE.zero))


@thy.proof(opposite)
def _prove_opposite(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.exact(ctx.spec(ctx.thm(RE.add_neg), x0))


@thy.theorem
def rational_between() -> Prop:
    """A rational number lies strictly between 0 and 1."""
    return Exists(a, RE.lt(RE.zero, RE.of_rat(a)) & RE.lt(RE.of_rat(a), RE.one))


@thy.proof(rational_between)
def _prove_rational_between(ctx: ProofContext) -> None:
    dense = ctx.spec(ctx.thm(RE.rat_dense), RE.zero, RE.one)
    ctx.exact(ctx.mp(dense, ctx.thm(RE.zero_lt_one)))


@thy.theorem
def sup_below_one() -> Prop:
    """The reals below 1 have a least upper bound."""
    below = Lam(w, RE.lt(w, RE.one))
    u = Var("u", Real)
    least = ForAll(u, RE.is_upper(below, u) >> RE.le(x, u))
    return Exists(x, RE.is_upper(below, x) & least)


@thy.proof(sup_below_one)
def _prove_sup_below_one(ctx: ProofContext) -> None:
    below = Lam(w, RE.lt(w, RE.one))
    lub = ctx.spec(ctx.thm(RE.lub_exists), below)
    nonempty = ctx.have(Exists(w, RE.lt(w, RE.one)))
    with ctx.focus():
        ctx.exists(RE.zero)
        ctx.exact(ctx.thm(RE.zero_lt_one))
    bounded = ctx.have(Exists(Var("u", Real), RE.is_upper(below, Var("u", Real))))
    with ctx.focus():
        ctx.exists(RE.one)
        w0 = ctx.intro()
        ctx.exact(ctx.spec(ctx.thm(RE.le_of_lt), w0, RE.one))
    ctx.exact(ctx.mp(ctx.mp(lub, nonempty), bounded))


two = RE.of_rat(Rat(2))


@thy.theorem
def sqrt_two() -> Prop:
    """√2 · √2 = 2: the square root that the rationals lack."""
    return Eq(RE.mul(RE.sqrt(two), RE.sqrt(two)), two)


@thy.proof(sqrt_two)
def _prove_sqrt_two(ctx: ProofContext) -> None:
    rational = ctx.have(R.le(R.zero, Rat(2)))
    with ctx.focus():
        ctx.exists(numeral(2))
        ctx.exists(nzero)
        ctx.exact(R.ring_eq(ctx, R.add(R.zero, R.mk(I.of_nat(numeral(2)), nzero)), Rat(2)))
    nonneg = ctx.mp(ctx.spec(ctx.thm(RE.of_rat_nonneg), Rat(2)), rational)
    ctx.exact(ctx.mp(ctx.spec(ctx.thm(RE.sqrt_mul_self), two), nonneg))


@thy.theorem
def half_of_two() -> Prop:
    """The embedding of the rationals preserves products: 1/2 · 2 = 1."""
    return Eq(RE.mul(RE.of_rat(Rat(1, 2)), two), RE.one)


@thy.proof(half_of_two)
def _prove_half_of_two(ctx: ProofContext) -> None:
    v = Var("_v", Rat)
    to_product = ctx.symm(ctx.spec(ctx.thm(RE.of_rat_mul), Rat(1, 2), Rat(2)))
    value = R.ring_eq(ctx, R.mul(Rat(1, 2), Rat(2)), R.one)
    ctx.exact(ctx.trans(to_product, ctx.congr(value, (v, RE.of_rat(v)))))


@thy.theorem
def inverse() -> Prop:
    """x ≠ 0 → x · x⁻¹ = 1, and x / x = 1."""
    return ForAll(x, ~Eq(x, RE.zero) >> Eq(RE.div(x, x), RE.one))


@thy.proof(inverse)
def _prove_inverse(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.exact(ctx.spec(ctx.thm(RE.mul_inv), x0))


@thy.theorem
def difference_of_squares() -> Prop:
    """A commutative ring identity, proved by `ring_eq` for reals."""
    lhs = RE.mul(RE.add(x, w), RE.sub(x, w))
    return ForAll([x, w], Eq(lhs, RE.sub(RE.mul(x, x), RE.mul(w, w))))


@thy.proof(difference_of_squares)
def _prove_difference_of_squares(ctx: ProofContext) -> None:
    x0, w0 = ctx.intro(), ctx.intro()
    lhs = RE.mul(RE.add(x0, w0), RE.sub(x0, w0))
    ctx.exact(RE.ring_eq(ctx, lhs, RE.sub(RE.mul(x0, x0), RE.mul(w0, w0))))
