"""Even/odd pairing of finite sums and nonnegative subseries (M16c)."""

from collections.abc import Callable
from typing import Any

from axiomweave import Eq, ForAll, Lam, Prop, Term, Theory, Var
from axiomweave.language.proof import ProofContext
from axiomweave.lib.arithmetic import order as NO
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers import real as R
from axiomweave.lib.numbers import series as S
from axiomweave.lib.numbers.series import _law, _use

subseries = Theory("num.subseries", imports=[S.series])
a = Var("a", S.Seq)
n, k = Var("n", N.Nat), Var("k", N.Nat)


def even(n: Term) -> Term:
    return N.add(n, n)


def odd(n: Term) -> Term:
    return N.succ(even(n))


def paired(a: Term) -> Term:
    k = AN._var("n", N.Nat, a)
    return Lam(k, R.add(a(even(k)), a(odd(k))))


@subseries.theorem
def even_succ() -> Prop:
    return ForAll(n, Eq(even(N.succ(n)), N.succ(N.succ(even(n)))))


@subseries.proof(even_succ)
def _prove_even_succ(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.rewrite(_law(ctx, N.add_succ, N.succ(n0), n0))
    ctx.rewrite(_law(ctx, N.succ_add, n0, n0))
    ctx.rfl()


@subseries.theorem
def paired_partial_sum() -> Prop:
    return ForAll([a, n], Eq(S.partial_sum(paired(a), n), S.partial_sum(a, even(n))))


@subseries.proof(paired_partial_sum)
def _prove_paired_partial_sum(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(_law(ctx, N.add_zero, N.zero))
        for seq in (paired(a0), a0):
            ctx.rewrite(_law(ctx, S.partial_sum_zero, seq))
        ctx.rfl()
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, even_succ, n0))
        ctx.rewrite(_law(ctx, S.partial_sum_succ, a0, N.succ(even(n0))))
        ctx.rewrite(_law(ctx, S.partial_sum_succ, a0, even(n0)))
        ctx.rewrite(_law(ctx, S.partial_sum_succ, paired(a0), n0))
        ctx.rewrite(ih)
        ctx.ring()


@subseries.theorem
def paired_summable() -> Prop:
    return ForAll(a, S.summable(a) >> S.summable(paired(a)))


@subseries.proof(paired_summable)
def _prove_paired_summable(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    l0, conv = ctx.obtain(ctx.intro())
    grows = ctx.have(ForAll(n, NO.le(n, even(n))))
    with ctx.focus():
        n0 = ctx.intro()
        ctx.exact(_law(ctx, NO.le_add, n0, n0))
    subseq = Lam(n, S.partial_sum(a0, even(n)))
    conv = _use(ctx, S.tends_subsequence, (S.partials(a0), l0, Lam(n, even(n))), grows, conv)
    same = ctx.have(ForAll(n, Eq(subseq(n), S.partial_sum(paired(a0), n))))
    with ctx.focus():
        ctx.exact(ctx.symm(_law(ctx, paired_partial_sum, a0, ctx.intro())))
    ctx.exists(l0)
    ctx.exact(_use(ctx, S.tends_congr, (subseq, S.partials(paired(a0)), l0), same, conv))


def _nonnegative_subseries(
    name: str, index: Callable[[Term], Term], other: Callable[[Term], Term]
) -> Any:
    def statement() -> Prop:
        return ForAll(
            a, ForAll(n, R.le(R.zero, a(n))) >> (S.summable(a) >> S.summable(Lam(n, a(index(n)))))
        )

    statement.__name__ = name
    handle = subseries.theorem(statement)

    @subseries.proof(handle)
    def proof(ctx: ProofContext) -> None:
        a0, nonneg, conv = ctx.intro(), ctx.intro(), ctx.intro()
        target = Lam(n, a0(index(n)))
        pair = paired(a0)
        bound = ctx.have(ForAll(n, R.le(AN.abs_(AN.as_term(target(n))), AN.as_term(pair(n)))))
        with ctx.focus():
            n0 = ctx.intro()
            ctx.rewrite(_use(ctx, AN.abs_of_nonneg, (a0(index(n0)),), ctx.spec(nonneg, index(n0))))
            low, extra = a0(index(n0)), a0(other(n0))
            finite = _use(ctx, R.le_add_of_nonneg, (extra, low), ctx.spec(nonneg, other(n0)))
            if index is even:
                finite = ctx.subst(_law(ctx, R.add_comm, extra, low), finite)
            ctx.exact(finite)
        ctx.exact(
            _use(
                ctx,
                S.summable_of_comparison,
                (target, pair),
                bound,
                _use(ctx, paired_summable, (a0,), conv),
            )
        )

    return handle


summable_even = _nonnegative_subseries("summable_even", even, odd)
summable_odd = _nonnegative_subseries("summable_odd", odd, even)
