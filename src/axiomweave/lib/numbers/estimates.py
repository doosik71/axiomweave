"""Real inequalities and inverse identities used in complex and series proofs (M16)."""

from axiomweave import Eq, ForAll, Prop, Theory, Var
from axiomweave.language.proof import ProofContext
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers import real as R
from axiomweave.lib.numbers.series import _law, _use

estimates = Theory("num.estimates", imports=[AN.analysis])
x, y = Var("x", R.Real), Var("y", R.Real)


@estimates.theorem
def square_eq_zero() -> Prop:
    return ForAll(x, Eq(R.mul(x, x), R.zero) >> Eq(x, R.zero))


@estimates.proof(square_eq_zero)
def _prove_square_eq_zero(ctx: ProofContext) -> None:
    x0, square = ctx.intro(), ctx.intro()
    yes, no = R.em_cases(ctx, Eq(x0, R.zero))
    with ctx.focus():
        ctx.exact(yes)
    with ctx.focus():
        ctx.exfalso()
        unit = _use(ctx, R.mul_inv, (x0,), no)
        inverse = R.inv(x0)
        contradiction = R.linear(
            ctx,
            R.one,
            R.zero,
            [(square, R.mul(inverse, inverse)), (unit, R.neg(R.add(R.mul(x0, inverse), R.one)))],
        )
        ctx.exact(ctx.mp(ctx.thm(R.zero_ne_one), ctx.symm(contradiction)))


@estimates.theorem
def le_of_square_le_square() -> Prop:
    return ForAll([x, y], R.le(R.zero, y) >> (R.le(R.mul(x, x), R.mul(y, y)) >> R.le(x, y)))


@estimates.proof(le_of_square_le_square)
def _prove_le_of_square(ctx: ProofContext) -> None:
    x0, y0, hy, squares = (ctx.intro() for _ in range(4))
    yes, no = ctx.cases(_law(ctx, AN.lt_or_le, y0, x0))
    with ctx.focus():
        ctx.exfalso()
        strict = _use(ctx, AN.mul_lt_mul, (y0, x0, y0, x0), hy, yes, hy, yes)
        loop = _use(
            ctx, AN.lt_of_lt_of_le, (R.mul(y0, y0), R.mul(x0, x0), R.mul(y0, y0)), strict, squares
        )
        ctx.exact(ctx.mp(_law(ctx, R.lt_irrefl, R.mul(y0, y0)), loop))
    with ctx.focus():
        ctx.exact(no)


@estimates.theorem
def inv_eq_of_mul() -> Prop:
    return ForAll([x, y], Eq(R.mul(x, y), R.one) >> Eq(R.inv(x), y))


@estimates.proof(inv_eq_of_mul)
def _prove_inv_eq(ctx: ProofContext) -> None:
    x0, y0, product = ctx.intro(), ctx.intro(), ctx.intro()
    nonzero = ctx.have(~Eq(x0, R.zero))
    with ctx.focus():
        zero_eq = ctx.intro()
        bad = ctx.subst(zero_eq, product)
        bad = ctx.subst(_law(ctx, R.zero_mul, y0), bad)
        ctx.exact(ctx.mp(ctx.thm(R.zero_ne_one), bad))
    unit = _use(ctx, R.mul_inv, (x0,), nonzero)
    ctx.exact(R.linear(ctx, R.inv(x0), y0, [(product, R.neg(R.inv(x0))), (unit, y0)]))


@estimates.theorem
def inv_mul_pos() -> Prop:
    return ForAll(
        [x, y],
        R.lt(R.zero, x) >> (R.lt(R.zero, y) >> Eq(R.inv(R.mul(x, y)), R.mul(R.inv(x), R.inv(y)))),
    )


@estimates.proof(inv_mul_pos)
def _prove_inv_mul(ctx: ProofContext) -> None:
    x0, y0, hx, hy = (ctx.intro() for _ in range(4))
    ux = _use(ctx, R.mul_inv, (x0,), AN.ne_of_pos(ctx, x0, hx))
    uy = _use(ctx, R.mul_inv, (y0,), AN.ne_of_pos(ctx, y0, hy))
    candidate = R.mul(R.inv(x0), R.inv(y0))
    inverse = R.linear(
        ctx, R.mul(R.mul(x0, y0), candidate), R.one, [(ux, R.mul(y0, R.inv(y0))), (uy, R.one)]
    )
    ctx.exact(_use(ctx, inv_eq_of_mul, (R.mul(x0, y0), candidate), inverse))


@estimates.theorem
def inv_antitone_pos() -> Prop:
    return ForAll([x, y], R.lt(R.zero, x) >> (R.le(x, y) >> R.le(R.inv(y), R.inv(x))))


@estimates.proof(inv_antitone_pos)
def _prove_inv_antitone(ctx: ProofContext) -> None:
    x0, y0, hx, below = (ctx.intro() for _ in range(4))
    hy = _use(ctx, AN.lt_of_lt_of_le, (R.zero, x0, y0), hx, below)
    ix, iy = R.inv(x0), R.inv(y0)
    gap = R.mul(R.mul(R.sub(y0, x0), ix), iy)
    first = _use(
        ctx,
        R.mul_nonneg,
        (R.sub(y0, x0), ix),
        AN.gap_nonneg(ctx, x0, y0, below),
        _use(ctx, R.le_of_lt, (R.zero, ix), _use(ctx, AN.inv_pos, (x0,), hx)),
    )
    nonneg = _use(
        ctx,
        R.mul_nonneg,
        (R.mul(R.sub(y0, x0), ix), iy),
        first,
        _use(ctx, R.le_of_lt, (R.zero, iy), _use(ctx, AN.inv_pos, (y0,), hy)),
    )
    ux = _use(ctx, R.mul_inv, (x0,), AN.ne_of_pos(ctx, x0, hx))
    uy = _use(ctx, R.mul_inv, (y0,), AN.ne_of_pos(ctx, y0, hy))
    ctx.exact(AN.le_by(ctx, iy, ix, gap, nonneg, [(uy, ix), (ux, R.neg(iy))]))
