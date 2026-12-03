"""Geometric series from real completeness and the Archimedean property (M16).

The convergence proof uses a polynomial bound rather than a numerical oracle:
(1 + n(1-r)) r^n <= 1 for 0 <= r < 1.
"""

from axiomweave import Eq, Exists, ForAll, Lam, Prop, Theory, Var
from axiomweave.language.proof import ProofContext
from axiomweave.lib.arithmetic import order as NO
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers import power as P
from axiomweave.lib.numbers import real as R
from axiomweave.lib.numbers import series as S
from axiomweave.lib.numbers.series import _law, _use

geometric = Theory("num.geometric", imports=[P.power])
r, e = Var("r", R.Real), Var("e", R.Real)
k, n = Var("k", N.Nat), Var("n", N.Nat)


@geometric.theorem
def geometric_polynomial_bound() -> Prop:
    d = R.sub(R.one, r)
    return ForAll(
        r,
        R.le(R.zero, r)
        >> (
            R.lt(r, R.one)
            >> ForAll(n, R.le(R.mul(R.add(R.one, R.mul(P.of_nat(n), d)), P.pow(r, n)), R.one))
        ),
    )


@geometric.proof(geometric_polynomial_bound)
def _prove_polynomial_bound(ctx: ProofContext) -> None:
    r0, nonneg, small = ctx.intro(), ctx.intro(), ctx.intro()
    d = R.sub(R.one, r0)
    dp = _use(ctx, AN.sub_pos, (r0, R.one), small)
    dn = _use(ctx, R.le_of_lt, (R.zero, d), dp)
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(_law(ctx, P.pow_zero, r0))
        lhs = R.mul(R.add(R.one, R.mul(R.zero, d)), R.one)
        ctx.rewrite(R.ring_eq(ctx, lhs, R.one))
        ctx.exact(_law(ctx, R.le_refl, R.one))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, P.of_nat_succ, n0))
        ctx.rewrite(_law(ctx, P.pow_succ, r0, n0))
        natural, pn = P.of_nat(n0), P.pow(r0, n0)
        next_nat = R.add(natural, R.one)
        natural_pos = ctx.subst(
            _law(ctx, P.of_nat_succ, n0), _law(ctx, P.of_nat_nonneg, N.succ(n0))
        )
        pn_pos = ctx.spec(_use(ctx, P.pow_nonneg, (r0,), nonneg), n0)
        gap = R.mul(R.mul(R.mul(next_nat, d), d), pn)
        positive = _use(ctx, R.mul_nonneg, (next_nat, d), natural_pos, dn)
        positive = _use(ctx, R.mul_nonneg, (R.mul(next_nat, d), d), positive, dn)
        positive = _use(ctx, R.mul_nonneg, (R.mul(R.mul(next_nat, d), d), pn), positive, pn_pos)
        lhs = R.mul(R.add(R.one, R.mul(next_nat, d)), R.mul(pn, r0))
        previous = R.mul(R.add(R.one, R.mul(natural, d)), pn)
        below = AN.le_by(ctx, lhs, previous, gap, positive)
        ctx.exact(_use(ctx, R.le_trans, (lhs, previous, R.one), below, ih))


@geometric.theorem
def geometric_decay() -> Prop:
    return ForAll(
        r,
        R.le(R.zero, r)
        >> (
            R.lt(r, R.one)
            >> ForAll(
                e, R.lt(R.zero, e) >> Exists(k, ForAll(n, NO.le(k, n) >> R.lt(P.pow(r, n), e)))
            )
        ),
    )


@geometric.proof(geometric_decay)
def _prove_decay(ctx: ProofContext) -> None:
    r0, rn, small, eps, ep = (ctx.intro() for _ in range(5))
    d = R.sub(R.one, r0)
    dp = _use(ctx, AN.sub_pos, (r0, R.one), small)
    ed = R.mul(eps, d)
    edp = _use(ctx, R.mul_pos, (eps, d), ep, dp)
    unit = _use(ctx, R.mul_inv, (ed,), AN.ne_of_pos(ctx, ed, edp))
    big, hb = ctx.obtain(_law(ctx, R.archimedean, R.inv(ed)))
    ctx.exists(big)
    n0, hn = ctx.intro(), ctx.intro()
    nn = P.of_nat(n0)
    raised = _use(
        ctx,
        AN.lt_of_lt_of_le,
        (R.inv(ed), P.of_nat(big), nn),
        hb,
        _use(ctx, P.of_nat_mono, (big, n0), hn),
    )
    gap = R.mul(R.sub(nn, R.inv(ed)), ed)
    gap_pos = _use(
        ctx, R.mul_pos, (R.sub(nn, R.inv(ed)), ed), AN.gap_pos(ctx, R.inv(ed), nn, raised), edp
    )
    strict = AN.lt_by(ctx, R.one, R.mul(nn, ed), gap, gap_pos, [(unit, R.neg(R.one))])
    pn = P.pow(r0, n0)
    yes, no = ctx.cases(_law(ctx, AN.lt_or_le, pn, eps))
    with ctx.focus():
        ctx.exact(yes)
    with ctx.focus():
        ctx.exfalso()
        nn_nonneg = _law(ctx, P.of_nat_nonneg, n0)
        d_nonneg = _use(ctx, R.le_of_lt, (R.zero, d), dp)
        nd_nonneg = _use(ctx, R.mul_nonneg, (nn, d), nn_nonneg, d_nonneg)
        pn_nonneg = ctx.spec(_use(ctx, P.pow_nonneg, (r0,), rn), n0)
        diff_nonneg = AN.gap_nonneg(ctx, eps, pn, no)
        product = _use(ctx, R.mul_nonneg, (R.mul(nn, d), R.sub(pn, eps)), nd_nonneg, diff_nonneg)
        extra = R.add(pn, R.mul(R.mul(nn, d), R.sub(pn, eps)))
        extra_nonneg = _use(
            ctx, R.add_nonneg, (pn, R.mul(R.mul(nn, d), R.sub(pn, eps))), pn_nonneg, product
        )
        upper = R.mul(R.add(R.one, R.mul(nn, d)), pn)
        below = AN.le_by(ctx, R.mul(nn, ed), upper, extra, extra_nonneg)
        one_upper = ctx.spec(_use(ctx, geometric_polynomial_bound, (r0,), rn, small), n0)
        contradiction = _use(ctx, AN.lt_of_lt_of_le, (R.one, R.mul(nn, ed), upper), strict, below)
        contradiction = _use(
            ctx, AN.lt_of_lt_of_le, (R.one, upper, R.one), contradiction, one_upper
        )
        ctx.exact(ctx.mp(_law(ctx, R.lt_irrefl, R.one), contradiction))


@geometric.theorem
def tends_geometric_zero() -> Prop:
    return ForAll(r, R.le(R.zero, r) >> (R.lt(r, R.one) >> AN.tends(Lam(n, P.pow(r, n)), R.zero)))


@geometric.proof(tends_geometric_zero)
def _prove_tends_zero(ctx: ProofContext) -> None:
    r0, rn, small, eps, ep = (ctx.intro() for _ in range(5))
    big, every = ctx.obtain(ctx.mp(ctx.spec(_use(ctx, geometric_decay, (r0,), rn, small), eps), ep))
    ctx.exists(big)
    n0, hn = ctx.intro(), ctx.intro()
    pn = P.pow(r0, n0)
    ctx.rewrite(R.ring_eq(ctx, R.sub(pn, R.zero), pn))
    ctx.rewrite(
        _use(ctx, AN.abs_of_nonneg, (pn,), ctx.spec(_use(ctx, P.pow_nonneg, (r0,), rn), n0))
    )
    ctx.exact(ctx.mp(ctx.spec(every, n0), hn))


@geometric.theorem
def geometric_finite() -> Prop:
    return ForAll(
        [r, n],
        Eq(
            R.mul(R.sub(R.one, r), S.partial_sum(Lam(k, P.pow(r, k)), n)), R.sub(R.one, P.pow(r, n))
        ),
    )


@geometric.proof(geometric_finite)
def _prove_finite(ctx: ProofContext) -> None:
    r0 = ctx.intro()
    seq = Lam(k, P.pow(r0, k))
    d = R.sub(R.one, r0)
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(_law(ctx, S.partial_sum_zero, seq))
        ctx.rewrite(_law(ctx, P.pow_zero, r0))
        ctx.ring()
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, S.partial_sum_succ, seq, n0))
        ctx.rewrite(_law(ctx, P.pow_succ, r0, n0))
        ctx.exact(
            R.linear(
                ctx,
                R.mul(d, R.add(S.partial_sum(seq, n0), P.pow(r0, n0))),
                R.sub(R.one, R.mul(P.pow(r0, n0), r0)),
                [(ih, R.one)],
            )
        )


@geometric.theorem
def geometric_partial_sum() -> Prop:
    return ForAll(
        r,
        R.lt(r, R.one)
        >> ForAll(
            n,
            Eq(
                S.partial_sum(Lam(k, P.pow(r, k)), n),
                R.mul(R.inv(R.sub(R.one, r)), R.sub(R.one, P.pow(r, n))),
            ),
        ),
    )


@geometric.proof(geometric_partial_sum)
def _prove_partial_sum(ctx: ProofContext) -> None:
    r0, small, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    d = R.sub(R.one, r0)
    dp = _use(ctx, AN.sub_pos, (r0, R.one), small)
    unit = _use(ctx, R.mul_inv, (d,), AN.ne_of_pos(ctx, d, dp))
    ps = S.partial_sum(Lam(k, P.pow(r0, k)), n0)
    ctx.exact(
        R.linear(
            ctx,
            ps,
            R.mul(R.inv(d), R.sub(R.one, P.pow(r0, n0))),
            [(_law(ctx, geometric_finite, r0, n0), R.inv(d)), (unit, R.neg(ps))],
        )
    )


@geometric.theorem
def geometric_has_sum() -> Prop:
    return ForAll(
        r,
        R.le(R.zero, r)
        >> (R.lt(r, R.one) >> S.has_sum(Lam(k, P.pow(r, k)), R.inv(R.sub(R.one, r)))),
    )


@geometric.proof(geometric_has_sum)
def _prove_has_sum(ctx: ProofContext) -> None:
    r0, rn, small = ctx.intro(), ctx.intro(), ctx.intro()
    inverse = R.inv(R.sub(R.one, r0))
    seq = Lam(k, P.pow(r0, k))
    difference = Lam(n, R.sub(R.one, P.pow(r0, n)))
    conv = _use(
        ctx,
        AN.tends_sub,
        (Lam(n, R.one), seq, R.one, R.zero),
        _law(ctx, AN.tends_const, R.one),
        _use(ctx, tends_geometric_zero, (r0,), rn, small),
    )
    product = _use(
        ctx,
        AN.tends_mul,
        (Lam(n, inverse), difference, inverse, R.sub(R.one, R.zero)),
        _law(ctx, AN.tends_const, inverse),
        conv,
    )
    product = ctx.subst(R.ring_eq(ctx, R.mul(inverse, R.sub(R.one, R.zero)), inverse), product)
    source = Lam(n, R.mul(inverse, R.sub(R.one, P.pow(r0, n))))
    target = S.partials(seq)
    same = ctx.have(ForAll(n, Eq(source(n), target(n))))
    with ctx.focus():
        n0 = ctx.intro()
        ctx.exact(ctx.symm(ctx.spec(_use(ctx, geometric_partial_sum, (r0,), small), n0)))
    ctx.exact(_use(ctx, S.tends_congr, (source, target, inverse), same, product))
