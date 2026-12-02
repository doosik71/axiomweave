"""Basic real analysis (M12e, language-spec §22).

Run: uv run axw check examples/numbers/analysis.py --policy extensional

`num.analysis` defines convergence of real sequences by ε–N, as an abbreviation
(`tends(s, l)`), and proves uniqueness of limits and the limit laws for constants, sums,
differences, products, inverses and quotients (the denominator's limit must not be 0).
Every Cauchy sequence converges (`cauchy_tends`), to the least upper bound of its eventual
lower bounds, without choice. Continuity at a point is ε–δ (`continuous_at`), on an
interval it is relative to the interval (`continuous_on`), and the intermediate value
theorem finds a square root of 2 below.
"""

from axiomweave import Eq, Exists, ForAll, Lam, ProofContext, Prop, Theory, Var
from axiomweave.lib.arithmetic.peano import Nat
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers import real as RE
from axiomweave.lib.numbers.analysis import Seq, cauchy, continuous_at, tends
from axiomweave.lib.numbers.rational import Rat
from axiomweave.lib.numbers.real import Real

thy = Theory("examples.analysis", imports=[AN.analysis])

s, t = Var("s", Seq), Var("t", Seq)
c, L, M = Var("c", Real), Var("L", Real), Var("M", Real)
n = Var("n", Nat)
HALF = RE.of_rat(Rat(1, 2))


@thy.theorem
def square_limit() -> Prop:
    """If s → L then s² → L²."""
    return ForAll([s, L], tends(s, L) >> tends(Lam(n, RE.mul(s(n), s(n))), RE.mul(L, L)))


@thy.proof(square_limit)
def _prove_square_limit(ctx: ProofContext) -> None:
    s0, l0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    ctx.exact(ctx.mp(ctx.mp(ctx.spec(ctx.thm(AN.tends_mul), s0, s0, l0, l0), h), h))


@thy.theorem
def average_limit() -> Prop:
    """If s → L and t → M then (s + t)/2 → (L + M)/2."""
    average = Lam(n, RE.mul(RE.add(s(n), t(n)), HALF))
    return ForAll(
        [s, t, L, M],
        tends(s, L) >> (tends(t, M) >> tends(average, RE.mul(RE.add(L, M), HALF))),
    )


@thy.proof(average_limit)
def _prove_average_limit(ctx: ProofContext) -> None:
    s0, t0, l0, m0 = (ctx.intro() for _ in range(4))
    h1, h2 = ctx.intro(), ctx.intro()
    total = ctx.mp(ctx.mp(ctx.spec(ctx.thm(AN.tends_add), s0, t0, l0, m0), h1), h2)
    const = ctx.spec(ctx.thm(AN.tends_const), HALF)
    sums = Lam(n, RE.add(s0(n), t0(n)))
    product = ctx.spec(ctx.thm(AN.tends_mul), sums, Lam(n, HALF), RE.add(l0, m0), HALF)
    ctx.exact(ctx.mp(ctx.mp(product, total), const))


@thy.theorem
def relative_change() -> Prop:
    """If s → L, t → M and M ≠ 0 then (s − t)/t → (L − M)/M."""
    change = Lam(n, RE.div(RE.sub(s(n), t(n)), t(n)))
    return ForAll(
        [s, t, L, M],
        tends(s, L) >> (tends(t, M) >> (~Eq(M, RE.zero) >> tends(change, RE.div(RE.sub(L, M), M)))),
    )


@thy.proof(relative_change)
def _prove_relative_change(ctx: ProofContext) -> None:
    s0, t0, l0, m0 = (ctx.intro() for _ in range(4))
    h1, h2, nonzero = ctx.intro(), ctx.intro(), ctx.intro()
    diff = ctx.mp(ctx.mp(ctx.spec(ctx.thm(AN.tends_sub), s0, t0, l0, m0), h1), h2)
    differences = Lam(n, RE.sub(s0(n), t0(n)))
    quotient = ctx.spec(ctx.thm(AN.tends_div), differences, t0, RE.sub(l0, m0), m0)
    ctx.exact(ctx.mp(ctx.mp(ctx.mp(quotient, diff), h2), nonzero))


@thy.theorem
def constant_limit() -> Prop:
    """A constant sequence converges only to its value (uniqueness of limits)."""
    return ForAll([c, L], tends(Lam(n, c), L) >> Eq(L, c))


@thy.proof(constant_limit)
def _prove_constant_limit(ctx: ProofContext) -> None:
    c0, l0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    unique = ctx.spec(ctx.thm(AN.tends_unique), Lam(n, c0), l0, c0)
    ctx.exact(ctx.mp(ctx.mp(unique, h), ctx.spec(ctx.thm(AN.tends_const), c0)))


@thy.theorem
def cauchy_sum() -> Prop:
    """The sum of two Cauchy sequences is Cauchy (through their limits)."""
    total = Lam(n, RE.add(s(n), t(n)))
    return ForAll([s, t], cauchy(s) >> (cauchy(t) >> cauchy(total)))


@thy.proof(cauchy_sum)
def _prove_cauchy_sum(ctx: ProofContext) -> None:
    s0, t0 = ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    l0, first = ctx.obtain(ctx.mp(ctx.spec(ctx.thm(AN.cauchy_tends), s0), h1))
    m0, second = ctx.obtain(ctx.mp(ctx.spec(ctx.thm(AN.cauchy_tends), t0), h2))
    total = ctx.mp(ctx.mp(ctx.spec(ctx.thm(AN.tends_add), s0, t0, l0, m0), first), second)
    sums = Lam(n, RE.add(s0(n), t0(n)))
    ctx.exact(ctx.mp(ctx.spec(ctx.thm(AN.tends_cauchy), sums, RE.add(l0, m0)), total))


@thy.theorem
def has_limit_of_cauchy() -> Prop:
    """A Cauchy sequence has a limit (one half of `cauchy_iff_tends`)."""
    return ForAll(s, cauchy(s) >> Exists(L, tends(s, L)))


@thy.proof(has_limit_of_cauchy)
def _prove_has_limit_of_cauchy(ctx: ProofContext) -> None:
    s0 = ctx.intro()
    both = ctx.spec(ctx.thm(AN.cauchy_iff_tends), s0)
    ctx.exact(ctx.and_left(both))


y = Var("y", Real)
SQUARE = Lam(y, RE.mul(y, y))
TWO = RE.add(RE.one, RE.one)


@thy.theorem
def square_continuous() -> Prop:
    """y ↦ y² is continuous everywhere."""
    x = Var("x", Real)
    return ForAll(x, continuous_at(SQUARE, x))


@thy.proof(square_continuous)
def _prove_square_continuous(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ident = Lam(y, y)
    same = ctx.spec(ctx.thm(AN.continuous_id), x0)
    product = ctx.spec(ctx.thm(AN.continuous_mul), ident, ident, x0)
    ctx.exact(ctx.mp(ctx.mp(product, same), same))


@thy.theorem
def square_root_of_two() -> Prop:
    """Some c in [0, 2] has c² = 2 (intermediate value theorem for y ↦ y²)."""
    inside = RE.le(RE.zero, c) & RE.le(c, TWO)
    return Exists(c, inside & Eq(RE.mul(c, c), TWO))


@thy.proof(square_root_of_two)
def _prove_square_root_of_two(ctx: ProofContext) -> None:
    one_pos = ctx.thm(RE.zero_lt_one)
    two_pos = ctx.mp(ctx.mp(ctx.spec(ctx.thm(AN.add_pos), RE.one, RE.one), one_pos), one_pos)
    two_nonneg = ctx.mp(ctx.spec(ctx.thm(RE.le_of_lt), RE.zero, TWO), two_pos)
    at_zero = AN.le_by(ctx, RE.mul(RE.zero, RE.zero), TWO, TWO, two_nonneg)  # 0·0 ≤ 2
    at_two = AN.le_by(ctx, TWO, RE.mul(TWO, TWO), TWO, two_nonneg)  # 2 ≤ 2·2
    w = Var("w", Real)
    everywhere = ctx.have(
        ForAll(w, (RE.le(RE.zero, w) & RE.le(w, TWO)) >> continuous_at(SQUARE, w))
    )
    with ctx.focus():
        w0 = ctx.intro()
        ctx.intro()
        ctx.exact(ctx.spec(ctx.thm(square_continuous), w0))
    on = ctx.mp(ctx.spec(ctx.thm(AN.continuous_on_of_at), SQUARE, RE.zero, TWO), everywhere)
    ivt = ctx.spec(ctx.thm(AN.intermediate_value), SQUARE, RE.zero, TWO, TWO)
    ctx.exact(ctx.mp(ctx.mp(ctx.mp(ctx.mp(ivt, two_nonneg), on), at_zero), at_two))
