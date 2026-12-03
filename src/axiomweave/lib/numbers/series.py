"""Real finite sums and series, built from the L5 natural-number recursor (M16a).

`has_sum(a, l)` means convergence of the partial sums; no value is assigned to
divergent series. Every law below is proved by the existing kernel rules.
"""

from axiomweave import Eq, Exists, ForAll, Fun, Lam, Prop, Term, Theory, Var
from axiomweave.errors import AxwTypeError
from axiomweave.language.inductive import make_nat_rec
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.arithmetic import order as NO
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.hol.choice import choice
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers import real as R

series = Theory("num.series", imports=[AN.analysis, choice])
Seq = Fun(N.Nat, R.Real)
a, b = Var("a", Seq), Var("b", Seq)
c, L, M = (Var(name, R.Real) for name in ("c", "L", "M"))
k, m, n = (Var(name, N.Nat) for name in ("k", "m", "n"))
_, nat_rec_zero, nat_rec_succ = make_nat_rec(N.Nat, N.zero, N.succ)


def _law(ctx: ProofContext, handle: object, *terms: Term) -> Fact:
    return ctx.spec(ctx.thm(handle), *terms) if terms else ctx.thm(handle)


def _use(ctx: ProofContext, handle: object, terms: tuple[Term, ...], *facts: Fact) -> Fact:
    value = _law(ctx, handle, *terms)
    for fact in facts:
        value = ctx.mp(value, fact)
    return value


def _check(a: Term) -> None:
    if not isinstance(a, Term) or a.sort != Seq:
        raise AxwTypeError(f"expected a real sequence Nat → Real, got {a!r}")


partial_sum = series.define_ind(
    "partial_sum",
    [Seq, N.Nat],
    R.Real,
    {"zero": lambda a_: R.zero, "succ": lambda a_, n_, ih_: R.add(ih_, a_(n_))},
    on=1,
)


def partials(a: Term) -> Term:
    """The partial-sum sequence n ↦ Σ(k<n) a(k), with a fresh bound variable."""
    _check(a)
    index = AN._var("n", N.Nat, a)
    return Lam(index, partial_sum(a, index))


def has_sum(a: Term, limit: Term) -> Prop:
    return AN.tends(partials(a), limit)


def summable(a: Term) -> Prop:
    _check(a)
    limit = AN._var("L", R.Real, a)
    return Exists(limit, has_sum(a, limit))


def absolutely_summable(a: Term) -> Prop:
    _check(a)
    index = AN._var("n", N.Nat, a)
    return summable(Lam(index, AN.abs_(AN.as_term(a(index)))))


@series.theorem
def partial_sum_zero() -> Prop:
    return ForAll(a, Eq(partial_sum(a, N.zero), R.zero))


@series.proof(partial_sum_zero)
def _prove_partial_sum_zero(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    ctx.rewrite(_law(ctx, partial_sum, a0, N.zero))
    ih = Var("ih", R.Real)
    ctx.exact(
        ctx.spec(ctx.thm(nat_rec_zero, sorts={"R": R.Real}), R.zero, Lam([n, ih], R.add(ih, a0(n))))
    )


@series.theorem
def partial_sum_succ() -> Prop:
    return ForAll([a, n], Eq(partial_sum(a, N.succ(n)), R.add(partial_sum(a, n), a(n))))


@series.proof(partial_sum_succ)
def _prove_partial_sum_succ(ctx: ProofContext) -> None:
    a0, n0 = ctx.intro(), ctx.intro()
    ctx.rewrite(_law(ctx, partial_sum, a0, N.succ(n0)))
    ctx.rewrite(_law(ctx, partial_sum, a0, n0))
    ih = Var("ih", R.Real)
    ctx.exact(
        ctx.spec(
            ctx.thm(nat_rec_succ, sorts={"R": R.Real}), R.zero, Lam([n, ih], R.add(ih, a0(n))), n0
        )
    )


@series.theorem
def partial_sum_zero_seq() -> Prop:
    return ForAll(n, Eq(partial_sum(Lam(k, R.zero), n), R.zero))


@series.proof(partial_sum_zero_seq)
def _prove_partial_sum_zero_seq(ctx: ProofContext) -> None:
    z = Lam(k, R.zero)
    ctx.induction()
    with ctx.focus():
        ctx.exact(_law(ctx, partial_sum_zero, z))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, partial_sum_succ, z, n0))
        ctx.rewrite(ih)
        ctx.ring()


@series.theorem
def partial_sum_add() -> Prop:
    return ForAll(
        [a, b, n],
        Eq(partial_sum(Lam(k, R.add(a(k), b(k))), n), R.add(partial_sum(a, n), partial_sum(b, n))),
    )


@series.proof(partial_sum_add)
def _prove_partial_sum_add(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    total = Lam(k, R.add(a0(k), b0(k)))
    ctx.induction()
    with ctx.focus():
        for seq in (total, a0, b0):
            ctx.rewrite(_law(ctx, partial_sum_zero, seq))
        ctx.ring()
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        for seq in (total, a0, b0):
            ctx.rewrite(_law(ctx, partial_sum_succ, seq, n0))
        ctx.rewrite(ih)
        ctx.ring()


@series.theorem
def partial_sum_scale() -> Prop:
    return ForAll(
        [c, a, n], Eq(partial_sum(Lam(k, R.mul(c, a(k))), n), R.mul(c, partial_sum(a, n)))
    )


@series.proof(partial_sum_scale)
def _prove_partial_sum_scale(ctx: ProofContext) -> None:
    c0, a0 = ctx.intro(), ctx.intro()
    scaled = Lam(k, R.mul(c0, a0(k)))
    ctx.induction()
    with ctx.focus():
        for seq in (scaled, a0):
            ctx.rewrite(_law(ctx, partial_sum_zero, seq))
        ctx.ring()
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        for seq in (scaled, a0):
            ctx.rewrite(_law(ctx, partial_sum_succ, seq, n0))
        ctx.rewrite(ih)
        ctx.ring()


@series.theorem
def partial_sum_neg() -> Prop:
    return ForAll([a, n], Eq(partial_sum(Lam(k, R.neg(a(k))), n), R.neg(partial_sum(a, n))))


@series.proof(partial_sum_neg)
def _prove_partial_sum_neg(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    negated = Lam(k, R.neg(a0(k)))
    ctx.induction()
    with ctx.focus():
        for seq in (negated, a0):
            ctx.rewrite(_law(ctx, partial_sum_zero, seq))
        ctx.ring()
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        for seq in (negated, a0):
            ctx.rewrite(_law(ctx, partial_sum_succ, seq, n0))
        ctx.rewrite(ih)
        ctx.ring()


@series.theorem
def partial_sum_sub() -> Prop:
    return ForAll(
        [a, b, n],
        Eq(partial_sum(Lam(k, R.sub(a(k), b(k))), n), R.sub(partial_sum(a, n), partial_sum(b, n))),
    )


@series.proof(partial_sum_sub)
def _prove_partial_sum_sub(ctx: ProofContext) -> None:
    a0, b0, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.rewrite(_law(ctx, partial_sum_add, a0, Lam(k, R.neg(b0(k))), n0))
    ctx.exact(ctx.congr(_law(ctx, partial_sum_neg, b0, n0), (L, R.add(partial_sum(a0, n0), L))))


@series.theorem
def partial_sum_congr() -> Prop:
    return ForAll(
        [a, b], ForAll(k, Eq(a(k), b(k))) >> ForAll(n, Eq(partial_sum(a, n), partial_sum(b, n)))
    )


@series.proof(partial_sum_congr)
def _prove_partial_sum_congr(ctx: ProofContext) -> None:
    a0, b0, equal = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():
        for seq in (a0, b0):
            ctx.rewrite(_law(ctx, partial_sum_zero, seq))
        ctx.rfl()
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        for seq in (a0, b0):
            ctx.rewrite(_law(ctx, partial_sum_succ, seq, n0))
        ctx.rewrite(ih)
        ctx.rewrite(ctx.spec(equal, n0))
        ctx.rfl()


@series.theorem
def partial_sum_split() -> Prop:
    tail = Lam(k, a(N.add(m, k)))
    return ForAll(
        [a, m, n], Eq(partial_sum(a, N.add(m, n)), R.add(partial_sum(a, m), partial_sum(tail, n)))
    )


@series.proof(partial_sum_split)
def _prove_partial_sum_split(ctx: ProofContext) -> None:
    a0, m0 = ctx.intro(), ctx.intro()
    tail = Lam(k, a0(N.add(m0, k)))
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(_law(ctx, N.add_zero, m0))
        ctx.rewrite(_law(ctx, partial_sum_zero, tail))
        ctx.ring()
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, N.add_succ, m0, n0))
        ctx.rewrite(_law(ctx, partial_sum_succ, a0, N.add(m0, n0)))
        ctx.rewrite(_law(ctx, partial_sum_succ, tail, n0))
        ctx.rewrite(ih)
        ctx.ring()


@series.theorem
def tends_congr() -> Prop:
    return ForAll([a, b, L], ForAll(n, Eq(a(n), b(n))) >> (AN.tends(a, L) >> AN.tends(b, L)))


@series.proof(tends_congr)
def _prove_tends_congr(ctx: ProofContext) -> None:
    _a0, _b0, _l0 = ctx.intro(), ctx.intro(), ctx.intro()
    equal, conv = ctx.intro(), ctx.intro()
    eps, pos = ctx.intro(), ctx.intro()
    big, every = ctx.obtain(ctx.mp(ctx.spec(conv, eps), pos))
    ctx.exists(big)
    n0, hn = ctx.intro(), ctx.intro()
    ctx.exact(ctx.subst(ctx.spec(equal, n0), ctx.mp(ctx.spec(every, n0), hn)))


@series.theorem
def has_sum_unique() -> Prop:
    return ForAll([a, L, M], has_sum(a, L) >> (has_sum(a, M) >> Eq(L, M)))


@series.proof(has_sum_unique)
def _prove_has_sum_unique(ctx: ProofContext) -> None:
    a0, l0, m0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.exact(_law(ctx, AN.tends_unique, partials(a0), l0, m0))


@series.theorem
def has_sum_zero() -> Prop:
    return has_sum(Lam(k, R.zero), R.zero)


@series.proof(has_sum_zero)
def _prove_has_sum_zero(ctx: ProofContext) -> None:
    source, target = Lam(n, R.zero), partials(Lam(k, R.zero))
    equal = ctx.have(ForAll(n, Eq(source(n), target(n))))
    with ctx.focus():
        n0 = ctx.intro()
        ctx.exact(ctx.symm(_law(ctx, partial_sum_zero_seq, n0)))
    ctx.exact(
        _use(ctx, tends_congr, (source, target, R.zero), equal, _law(ctx, AN.tends_const, R.zero))
    )


@series.theorem
def has_sum_add() -> Prop:
    return ForAll(
        [a, b, L, M],
        has_sum(a, L) >> (has_sum(b, M) >> has_sum(Lam(k, R.add(a(k), b(k))), R.add(L, M))),
    )


@series.proof(has_sum_add)
def _prove_has_sum_add(ctx: ProofContext) -> None:
    a0, b0, l0, m0 = (ctx.intro() for _ in range(4))
    ha, hb = ctx.intro(), ctx.intro()
    seq = Lam(k, R.add(a0(k), b0(k)))
    source, target = Lam(n, R.add(partial_sum(a0, n), partial_sum(b0, n))), partials(seq)
    equal = ctx.have(ForAll(n, Eq(source(n), target(n))))
    with ctx.focus():
        n0 = ctx.intro()
        ctx.exact(ctx.symm(_law(ctx, partial_sum_add, a0, b0, n0)))
    conv = _use(ctx, AN.tends_add, (partials(a0), partials(b0), l0, m0), ha, hb)
    ctx.exact(_use(ctx, tends_congr, (source, target, R.add(l0, m0)), equal, conv))


@series.theorem
def has_sum_scale() -> Prop:
    return ForAll([c, a, L], has_sum(a, L) >> has_sum(Lam(k, R.mul(c, a(k))), R.mul(c, L)))


@series.proof(has_sum_scale)
def _prove_has_sum_scale(ctx: ProofContext) -> None:
    c0, a0, l0, ha = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    seq = Lam(k, R.mul(c0, a0(k)))
    source, target = Lam(n, R.mul(c0, partial_sum(a0, n))), partials(seq)
    equal = ctx.have(ForAll(n, Eq(source(n), target(n))))
    with ctx.focus():
        n0 = ctx.intro()
        ctx.exact(ctx.symm(_law(ctx, partial_sum_scale, c0, a0, n0)))
    conv = _use(
        ctx, AN.tends_mul, (Lam(n, c0), partials(a0), c0, l0), _law(ctx, AN.tends_const, c0), ha
    )
    ctx.exact(_use(ctx, tends_congr, (source, target, R.mul(c0, l0)), equal, conv))


@series.theorem
def summable_cauchy() -> Prop:
    return ForAll(a, summable(a) >> AN.cauchy(partials(a)))


@series.proof(summable_cauchy)
def _prove_summable_cauchy(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    l0, ha = ctx.obtain(ctx.intro())
    ctx.exact(_use(ctx, AN.tends_cauchy, (partials(a0), l0), ha))


@series.theorem
def summable_of_cauchy() -> Prop:
    return ForAll(a, AN.cauchy(partials(a)) >> summable(a))


@series.proof(summable_of_cauchy)
def _prove_summable_of_cauchy(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    ctx.exact(_law(ctx, AN.cauchy_tends, partials(a0)))


@series.theorem
def partial_sum_le() -> Prop:
    return ForAll(
        [a, b], ForAll(k, R.le(a(k), b(k))) >> ForAll(n, R.le(partial_sum(a, n), partial_sum(b, n)))
    )


@series.proof(partial_sum_le)
def _prove_partial_sum_le(ctx: ProofContext) -> None:
    a0, b0, bound = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():
        for seq in (a0, b0):
            ctx.rewrite(_law(ctx, partial_sum_zero, seq))
        ctx.exact(_law(ctx, R.le_refl, R.zero))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        for seq in (a0, b0):
            ctx.rewrite(_law(ctx, partial_sum_succ, seq, n0))
        ctx.exact(
            _use(
                ctx,
                AN.add_le_add,
                (partial_sum(a0, n0), partial_sum(b0, n0), a0(n0), b0(n0)),
                ih,
                ctx.spec(bound, n0),
            )
        )


@series.theorem
def partial_sum_nonneg() -> Prop:
    return ForAll(a, ForAll(k, R.le(R.zero, a(k))) >> ForAll(n, R.le(R.zero, partial_sum(a, n))))


@series.proof(partial_sum_nonneg)
def _prove_partial_sum_nonneg(ctx: ProofContext) -> None:
    a0, nonneg, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    bound = ctx.spec(_use(ctx, partial_sum_le, (Lam(k, R.zero), a0), nonneg), n0)
    ctx.exact(ctx.subst(_law(ctx, partial_sum_zero_seq, n0), bound))


@series.theorem
def abs_partial_sum_le() -> Prop:
    return ForAll([a, n], R.le(AN.abs_(partial_sum(a, n)), partial_sum(Lam(k, AN.abs_(a(k))), n)))


@series.proof(abs_partial_sum_le)
def _prove_abs_partial_sum_le(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    absolute = Lam(k, AN.abs_(a0(k)))
    ctx.induction()
    with ctx.focus():
        for seq in (a0, absolute):
            ctx.rewrite(_law(ctx, partial_sum_zero, seq))
        ctx.rewrite(ctx.thm(AN.abs_zero))
        ctx.exact(_law(ctx, R.le_refl, R.zero))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        for seq in (a0, absolute):
            ctx.rewrite(_law(ctx, partial_sum_succ, seq, n0))
        pa, pb, value = partial_sum(a0, n0), partial_sum(absolute, n0), a0(n0)
        tri = _law(ctx, AN.abs_add, pa, value)
        bound = _use(
            ctx,
            AN.add_le_add,
            (AN.abs_(pa), pb, AN.abs_(value), AN.abs_(value)),
            ih,
            _law(ctx, R.le_refl, AN.abs_(value)),
        )
        ctx.exact(
            _use(
                ctx,
                R.le_trans,
                (
                    AN.abs_(R.add(pa, value)),
                    R.add(AN.abs_(pa), AN.abs_(value)),
                    R.add(pb, AN.abs_(value)),
                ),
                tri,
                bound,
            )
        )


@series.theorem
def partial_sum_difference_bound() -> Prop:
    return ForAll(
        [a, b],
        ForAll(k, R.le(AN.abs_(a(k)), b(k)))
        >> ForAll(
            [m, n],
            R.le(
                AN.abs_(R.sub(partial_sum(a, N.add(m, n)), partial_sum(a, m))),
                R.sub(partial_sum(b, N.add(m, n)), partial_sum(b, m)),
            ),
        ),
    )


def _difference(ctx: ProofContext, seq: Term, start: Term, count: Term) -> Fact:
    tail = Lam(k, seq(N.add(start, k)))
    ps, pt = partial_sum(seq, start), partial_sum(tail, count)
    split = _law(ctx, partial_sum_split, seq, start, count)
    return ctx.trans(
        ctx.congr(split, (L, R.sub(L, ps))), R.ring_eq(ctx, R.sub(R.add(ps, pt), ps), pt)
    )


@series.proof(partial_sum_difference_bound)
def _prove_partial_sum_difference_bound(ctx: ProofContext) -> None:
    a0, b0, bound = ctx.intro(), ctx.intro(), ctx.intro()
    m0, n0 = ctx.intro(), ctx.intro()
    ta, tb = Lam(k, a0(N.add(m0, k))), Lam(k, b0(N.add(m0, k)))
    comparison = ctx.have(ForAll(k, R.le(AN.abs_(AN.as_term(ta(k))), AN.as_term(tb(k)))))
    with ctx.focus():
        k0 = ctx.intro()
        ctx.exact(ctx.spec(bound, N.add(m0, k0)))
    first = _law(ctx, abs_partial_sum_le, ta, n0)
    second = ctx.spec(
        _use(ctx, partial_sum_le, (Lam(k, AN.abs_(AN.as_term(ta(k)))), tb), comparison), n0
    )
    ctx.rewrite(_difference(ctx, a0, m0, n0))
    ctx.rewrite(_difference(ctx, b0, m0, n0))
    ctx.exact(
        _use(
            ctx,
            R.le_trans,
            (
                AN.abs_(partial_sum(ta, n0)),
                partial_sum(Lam(k, AN.abs_(AN.as_term(ta(k)))), n0),
                partial_sum(tb, n0),
            ),
            first,
            second,
        )
    )


def _difference_bound(
    ctx: ProofContext, a0: Term, b0: Term, lo: Term, hi: Term, ordered: Fact, pointwise: Fact
) -> Fact:
    gap, reaches = ctx.obtain(ordered)
    bound = ctx.spec(
        ctx.spec(_use(ctx, partial_sum_difference_bound, (a0, b0), pointwise), lo), gap
    )
    return ctx.subst(reaches, bound)


@series.theorem
def cauchy_of_domination() -> Prop:
    return ForAll(
        [a, b],
        ForAll(k, R.le(AN.abs_(a(k)), b(k))) >> (AN.cauchy(partials(b)) >> AN.cauchy(partials(a))),
    )


@series.proof(cauchy_of_domination)
def _prove_cauchy_of_domination(ctx: ProofContext) -> None:
    a0, b0, bound, conv = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    eps, pos = ctx.intro(), ctx.intro()
    big, every = ctx.obtain(ctx.mp(ctx.spec(conv, eps), pos))
    ctx.exists(big)
    m0, hm, n0, hn = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    mn, nm = ctx.cases(_law(ctx, NO.le_total, m0, n0))

    def close(lo: Term, hi: Term, hlo: Fact, hhi: Fact, order: Fact, flip: bool) -> None:
        diff = R.sub(partial_sum(b0, hi), partial_sum(b0, lo))
        left = AN.abs_(R.sub(partial_sum(a0, hi), partial_sum(a0, lo)))
        finite = _difference_bound(ctx, a0, b0, lo, hi, order, bound)
        absolute = _use(
            ctx, R.le_trans, (left, diff, AN.abs_(diff)), finite, _law(ctx, AN.le_abs, diff)
        )
        near = AN._cauchy_at(ctx, every, hi, hhi, lo, hlo)
        result = _use(ctx, AN.lt_of_le_of_lt, (left, AN.abs_(diff), eps), absolute, near)
        if flip:
            result = ctx.subst(
                _law(ctx, AN.abs_sub_comm, partial_sum(a0, hi), partial_sum(a0, lo)), result
            )
        ctx.exact(result)

    with ctx.focus():
        close(m0, n0, hm, hn, mn, True)
    with ctx.focus():
        close(n0, m0, hn, hm, nm, False)


@series.theorem
def summable_of_comparison() -> Prop:
    return ForAll([a, b], ForAll(k, R.le(AN.abs_(a(k)), b(k))) >> (summable(b) >> summable(a)))


@series.proof(summable_of_comparison)
def _prove_summable_of_comparison(ctx: ProofContext) -> None:
    a0, b0, bound, hb = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    cauchy_b = _use(ctx, summable_cauchy, (b0,), hb)
    cauchy_a = _use(ctx, cauchy_of_domination, (a0, b0), bound, cauchy_b)
    ctx.exact(_use(ctx, summable_of_cauchy, (a0,), cauchy_a))


@series.theorem
def summable_of_absolute() -> Prop:
    return ForAll(a, absolutely_summable(a) >> summable(a))


@series.proof(summable_of_absolute)
def _prove_summable_of_absolute(ctx: ProofContext) -> None:
    a0, h = ctx.intro(), ctx.intro()
    pointwise = ctx.have(ForAll(k, R.le(AN.abs_(a0(k)), AN.abs_(a0(k)))))
    with ctx.focus():
        k0 = ctx.intro()
        ctx.exact(_law(ctx, R.le_refl, AN.abs_(a0(k0))))
    ctx.exact(_use(ctx, summable_of_comparison, (a0, Lam(k, AN.abs_(a0(k)))), pointwise, h))


@series.theorem
def tends_subsequence() -> Prop:
    index = Var("index", Fun(N.Nat, N.Nat))
    return ForAll(
        [a, L, index],
        ForAll(n, NO.le(n, index(n))) >> (AN.tends(a, L) >> AN.tends(Lam(n, a(index(n))), L)),
    )


@series.proof(tends_subsequence)
def _prove_tends_subsequence(ctx: ProofContext) -> None:
    _a0, _l0, index = ctx.intro(), ctx.intro(), ctx.intro()
    grows, conv = ctx.intro(), ctx.intro()
    eps, pos = ctx.intro(), ctx.intro()
    big, every = ctx.obtain(ctx.mp(ctx.spec(conv, eps), pos))
    ctx.exists(big)
    n0, hn = ctx.intro(), ctx.intro()
    bound = _use(ctx, NO.le_trans, (big, n0, index(n0)), hn, ctx.spec(grows, n0))
    ctx.exact(ctx.mp(ctx.spec(every, index(n0)), bound))


@series.theorem
def tends_shift() -> Prop:
    return ForAll([a, L, m], AN.tends(a, L) >> AN.tends(Lam(n, a(N.add(m, n))), L))


@series.proof(tends_shift)
def _prove_tends_shift(ctx: ProofContext) -> None:
    a0, l0, m0, conv = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    grows = ctx.have(ForAll(n, NO.le(n, N.add(m0, n))))
    with ctx.focus():
        n0 = ctx.intro()
        ctx.rewrite(_law(ctx, N.add_comm, m0, n0))
        ctx.exact(_law(ctx, NO.le_add, n0, m0))
    ctx.exact(_use(ctx, tends_subsequence, (a0, l0, Lam(n, N.add(m0, n))), grows, conv))


@series.theorem
def tends_of_shift() -> Prop:
    return ForAll([a, L, m], AN.tends(Lam(n, a(N.add(m, n))), L) >> AN.tends(a, L))


@series.proof(tends_of_shift)
def _prove_tends_of_shift(ctx: ProofContext) -> None:
    _a0, _l0, m0, conv = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    eps, pos = ctx.intro(), ctx.intro()
    big, every = ctx.obtain(ctx.mp(ctx.spec(conv, eps), pos))
    ctx.exists(N.add(m0, big))
    _n0, hn = ctx.intro(), ctx.intro()
    gap, reaches = ctx.obtain(hn)
    close = ctx.mp(ctx.spec(every, N.add(big, gap)), _law(ctx, NO.le_add, big, gap))
    assoc = _law(ctx, N.add_assoc, m0, big, gap)
    ctx.exact(ctx.subst(reaches, ctx.subst(ctx.symm(assoc), close)))


@series.theorem
def summable_of_tail() -> Prop:
    return ForAll([a, m], summable(Lam(k, a(N.add(m, k)))) >> summable(a))


@series.proof(summable_of_tail)
def _prove_summable_of_tail(ctx: ProofContext) -> None:
    a0, m0 = ctx.intro(), ctx.intro()
    l0, conv = ctx.obtain(ctx.intro())
    prefix = partial_sum(a0, m0)
    tail = Lam(k, a0(N.add(m0, k)))
    plus = Lam(n, R.add(prefix, partial_sum(tail, n)))
    added = _use(
        ctx,
        AN.tends_add,
        (Lam(n, prefix), partials(tail), prefix, l0),
        _law(ctx, AN.tends_const, prefix),
        conv,
    )
    same = ctx.have(ForAll(n, Eq(plus(n), partial_sum(a0, N.add(m0, n)))))
    with ctx.focus():
        n0 = ctx.intro()
        ctx.exact(ctx.symm(_law(ctx, partial_sum_split, a0, m0, n0)))
    shifted = _use(
        ctx,
        tends_congr,
        (plus, Lam(n, partial_sum(a0, N.add(m0, n))), R.add(prefix, l0)),
        same,
        added,
    )
    ctx.exists(R.add(prefix, l0))
    ctx.exact(_use(ctx, tends_of_shift, (partials(a0), R.add(prefix, l0), m0), shifted))
