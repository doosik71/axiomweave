"""Factorial tails and convergence of the exponential majorant (M16c)."""

from axiomweave import Eq, ForAll, Lam, Prop, Term, Theory, Var
from axiomweave.language.proof import ProofContext
from axiomweave.lib.arithmetic import order as NO
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers import estimates as E
from axiomweave.lib.numbers import geometric as G
from axiomweave.lib.numbers import power as P
from axiomweave.lib.numbers import real as R
from axiomweave.lib.numbers import series as S
from axiomweave.lib.numbers.series import _law, _use

taylor = Theory("num.taylor", imports=[G.geometric, E.estimates])
x, r = Var("x", R.Real), Var("r", R.Real)
a = Var("a", S.Seq)
k, m, n = Var("k", N.Nat), Var("m", N.Nat), Var("n", N.Nat)
two = R.add(R.one, R.one)
half = R.inv(two)


def term(x: Term, n: Term) -> Term:
    return R.mul(P.pow(x, n), R.inv(P.factorial(n)))


@taylor.theorem
def half_pos() -> Prop:
    return R.lt(R.zero, half)


@taylor.proof(half_pos)
def _prove_half_pos(ctx: ProofContext) -> None:
    ctx.exact(
        _use(
            ctx,
            AN.inv_pos,
            (two,),
            _use(ctx, AN.add_pos, (R.one, R.one), ctx.thm(R.zero_lt_one), ctx.thm(R.zero_lt_one)),
        )
    )


@taylor.theorem
def half_add_half() -> Prop:
    return Eq(R.add(half, half), R.one)


@taylor.proof(half_add_half)
def _prove_halves(ctx: ProofContext) -> None:
    pos = _use(ctx, AN.add_pos, (R.one, R.one), ctx.thm(R.zero_lt_one), ctx.thm(R.zero_lt_one))
    unit = _use(ctx, R.mul_inv, (two,), AN.ne_of_pos(ctx, two, pos))
    ctx.exact(R.linear(ctx, R.add(half, half), R.one, [(unit, R.one)]))


@taylor.theorem
def half_lt_one() -> Prop:
    return R.lt(half, R.one)


@taylor.proof(half_lt_one)
def _prove_half_lt_one(ctx: ProofContext) -> None:
    ctx.exact(
        AN.lt_by(ctx, half, R.one, half, ctx.thm(half_pos), [(ctx.thm(half_add_half), R.one)])
    )


@taylor.theorem
def summable_of_ratio() -> Prop:
    return ForAll(
        [a, r],
        R.le(R.zero, r)
        >> (
            R.lt(r, R.one)
            >> (ForAll(n, R.le(AN.abs_(a(N.succ(n))), R.mul(AN.abs_(a(n)), r))) >> S.summable(a))
        ),
    )


@taylor.proof(summable_of_ratio)
def _prove_ratio(ctx: ProofContext) -> None:
    a0, r0, rn, small, ratio = (ctx.intro() for _ in range(5))
    scale = AN.abs_(a0(N.zero))
    majorant = Lam(n, R.mul(scale, P.pow(r0, n)))
    bound = ctx.have(ForAll(n, R.le(AN.abs_(a0(n)), AN.as_term(majorant(n)))))
    with ctx.focus():
        ctx.induction()
        with ctx.focus():
            ctx.rewrite(_law(ctx, P.pow_zero, r0))
            ctx.rewrite(_law(ctx, R.mul_one, scale))
            ctx.exact(_law(ctx, R.le_refl, scale))
        with ctx.focus():
            n0, ih = ctx.intro(), ctx.intro()
            first = ctx.spec(ratio, n0)
            second = _use(
                ctx, AN.mul_le_mul_right, (AN.abs_(a0(n0)), AN.as_term(majorant(n0)), r0), ih, rn
            )
            result = _use(
                ctx,
                R.le_trans,
                (AN.abs_(a0(N.succ(n0))), R.mul(AN.abs_(a0(n0)), r0), R.mul(majorant(n0), r0)),
                first,
                second,
            )
            ctx.rewrite(_law(ctx, P.pow_succ, r0, n0))
            ctx.exact(
                ctx.subst(
                    R.ring_eq(ctx, R.mul(majorant(n0), r0), R.mul(scale, R.mul(P.pow(r0, n0), r0))),
                    result,
                )
            )
    geom = _use(ctx, G.geometric_has_sum, (r0,), rn, small)
    conv = _use(ctx, S.has_sum_scale, (scale, Lam(n, P.pow(r0, n)), R.inv(R.sub(R.one, r0))), geom)
    exists = ctx.have(S.summable(majorant))
    with ctx.focus():
        ctx.exists(R.mul(scale, R.inv(R.sub(R.one, r0))))
        ctx.exact(conv)
    ctx.exact(_use(ctx, S.summable_of_comparison, (a0, majorant), bound, exists))


@taylor.theorem
def summable_of_eventual_ratio() -> Prop:
    return ForAll(
        [a, r, m],
        R.le(R.zero, r)
        >> (
            R.lt(r, R.one)
            >> (
                ForAll(n, NO.le(m, n) >> R.le(AN.abs_(a(N.succ(n))), R.mul(AN.abs_(a(n)), r)))
                >> S.summable(a)
            )
        ),
    )


@taylor.proof(summable_of_eventual_ratio)
def _prove_eventual_ratio(ctx: ProofContext) -> None:
    a0, r0, m0, rn, small, ratio = (ctx.intro() for _ in range(6))
    tail = Lam(n, a0(N.add(m0, n)))
    bound = ctx.have(
        ForAll(
            n, R.le(AN.abs_(AN.as_term(tail(N.succ(n)))), R.mul(AN.abs_(AN.as_term(tail(n))), r0))
        )
    )
    with ctx.focus():
        n0 = ctx.intro()
        ctx.rewrite(_law(ctx, N.add_succ, m0, n0))
        ctx.exact(ctx.mp(ctx.spec(ratio, N.add(m0, n0)), _law(ctx, NO.le_add, m0, n0)))
    conv = _use(ctx, summable_of_ratio, (tail, r0), rn, small, bound)
    ctx.exact(_use(ctx, S.summable_of_tail, (a0, m0), conv))


@taylor.theorem
def term_succ() -> Prop:
    return ForAll(
        [x, n], Eq(term(x, N.succ(n)), R.mul(R.mul(term(x, n), x), R.inv(P.of_nat(N.succ(n)))))
    )


@taylor.proof(term_succ)
def _prove_term_succ(ctx: ProofContext) -> None:
    x0, n0 = ctx.intro(), ctx.intro()
    ctx.rewrite(_law(ctx, P.pow_succ, x0, n0))
    ctx.rewrite(_law(ctx, P.factorial_succ, n0))
    ctx.rewrite(
        _use(
            ctx,
            E.inv_mul_pos,
            (P.of_nat(N.succ(n0)), P.factorial(n0)),
            _law(ctx, P.of_nat_succ_pos, n0),
            _law(ctx, P.factorial_pos, n0),
        )
    )
    ctx.ring()


@taylor.theorem
def term_nonneg() -> Prop:
    return ForAll(x, R.le(R.zero, x) >> ForAll(n, R.le(R.zero, term(x, n))))


@taylor.proof(term_nonneg)
def _prove_term_nonneg(ctx: ProofContext) -> None:
    x0, hx, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.exact(
        _use(
            ctx,
            R.mul_nonneg,
            (P.pow(x0, n0), R.inv(P.factorial(n0))),
            ctx.spec(_use(ctx, P.pow_nonneg, (x0,), hx), n0),
            _use(
                ctx,
                R.le_of_lt,
                (R.zero, R.inv(P.factorial(n0))),
                _use(ctx, AN.inv_pos, (P.factorial(n0),), _law(ctx, P.factorial_pos, n0)),
            ),
        )
    )


@taylor.theorem
def exponential_majorant_summable() -> Prop:
    return ForAll(x, R.le(R.zero, x) >> S.summable(Lam(n, term(x, n))))


@taylor.proof(exponential_majorant_summable)
def _prove_exponential_majorant(ctx: ProofContext) -> None:
    x0, hx = ctx.intro(), ctx.intro()
    # Past an Archimedean threshold, x/(n+1) <= 1/2.
    big, hb = ctx.obtain(_law(ctx, R.archimedean, R.mul(two, x0)))
    seq = Lam(n, term(x0, n))
    hn_half = _use(ctx, R.le_of_lt, (R.zero, half), ctx.thm(half_pos))
    bound = ctx.have(
        ForAll(
            n,
            NO.le(big, n)
            >> R.le(AN.abs_(AN.as_term(seq(N.succ(n)))), R.mul(AN.abs_(AN.as_term(seq(n))), half)),
        )
    )
    with ctx.focus():
        n0, hn = ctx.intro(), ctx.intro()
        ns, ts = P.of_nat(N.succ(n0)), term(x0, n0)
        order = _use(ctx, NO.le_trans, (big, n0, N.succ(n0)), hn, _law(ctx, NO.le_succ, n0))
        upper = _use(
            ctx,
            AN.lt_of_lt_of_le,
            (R.mul(two, x0), P.of_nat(big), ns),
            hb,
            _use(ctx, P.of_nat_mono, (big, N.succ(n0)), order),
        )
        nonneg_gap = AN.gap_nonneg(
            ctx, R.mul(two, x0), ns, _use(ctx, R.le_of_lt, (R.mul(two, x0), ns), upper)
        )
        ins = R.inv(ns)
        ins_pos = _use(ctx, AN.inv_pos, (ns,), _law(ctx, P.of_nat_succ_pos, n0))
        ins_nonneg = _use(ctx, R.le_of_lt, (R.zero, ins), ins_pos)
        gap = R.mul(R.mul(R.sub(ns, R.mul(two, x0)), half), ins)
        ng = _use(ctx, R.mul_nonneg, (R.sub(ns, R.mul(two, x0)), half), nonneg_gap, hn_half)
        ng = _use(ctx, R.mul_nonneg, (R.mul(R.sub(ns, R.mul(two, x0)), half), ins), ng, ins_nonneg)
        unit = _use(ctx, R.mul_inv, (ns,), AN.ne_of_pos(ctx, ns, _law(ctx, P.of_nat_succ_pos, n0)))
        coefficient = AN.le_by(
            ctx,
            R.mul(x0, ins),
            half,
            gap,
            ng,
            [(unit, half), (ctx.thm(half_add_half), R.neg(R.mul(x0, ins)))],
        )
        ts_nonneg = ctx.spec(_use(ctx, term_nonneg, (x0,), hx), n0)
        product = _use(ctx, AN.mul_le_mul_right, (R.mul(x0, ins), half, ts), coefficient, ts_nonneg)
        product = ctx.subst(
            R.ring_eq(ctx, R.mul(R.mul(x0, ins), ts), R.mul(R.mul(ts, x0), ins)), product
        )
        product = ctx.subst(R.ring_eq(ctx, R.mul(half, ts), R.mul(ts, half)), product)
        product = ctx.subst(ctx.symm(_law(ctx, term_succ, x0, n0)), product)
        for index in (n0, N.succ(n0)):
            nonneg = ctx.spec(_use(ctx, term_nonneg, (x0,), hx), index)
            value = term(x0, index)
            # The majorant terms are nonnegative, so their absolute values agree.
            equality = ctx.symm(_use(ctx, AN.abs_of_nonneg, (value,), nonneg))
            product = ctx.subst(equality, product)
        ctx.exact(product)
    ctx.exact(
        _use(
            ctx, summable_of_eventual_ratio, (seq, half, big), hn_half, ctx.thm(half_lt_one), bound
        )
    )


@taylor.theorem
def abs_term() -> Prop:
    return ForAll([x, n], Eq(AN.abs_(term(x, n)), term(AN.abs_(x), n)))


@taylor.proof(abs_term)
def _prove_abs_term(ctx: ProofContext) -> None:
    x0, n0 = ctx.intro(), ctx.intro()
    inverse = R.inv(P.factorial(n0))
    ctx.rewrite(_law(ctx, AN.abs_mul, P.pow(x0, n0), inverse))
    ctx.rewrite(_law(ctx, P.abs_pow, x0, n0))
    ctx.rewrite(
        _use(
            ctx,
            AN.abs_of_nonneg,
            (inverse,),
            _use(
                ctx,
                R.le_of_lt,
                (R.zero, inverse),
                _use(ctx, AN.inv_pos, (P.factorial(n0),), _law(ctx, P.factorial_pos, n0)),
            ),
        )
    )
    ctx.rfl()
