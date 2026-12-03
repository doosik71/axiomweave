"""Natural-number embeddings and real powers used by series (M16a)."""

from axiomweave import Eq, ForAll, Lam, Prop, Term, Theory, Var
from axiomweave.language.proof import ProofContext
from axiomweave.lib.arithmetic import functions as NF
from axiomweave.lib.arithmetic import order as NO
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers import rational as Q
from axiomweave.lib.numbers import real as R
from axiomweave.lib.numbers.series import _law, _use, nat_rec_succ, nat_rec_zero, series

power = Theory("num.power", imports=[series, NF.function])
x, y = Var("x", R.Real), Var("y", R.Real)
m, n = Var("m", N.Nat), Var("n", N.Nat)


def of_nat(n: Term) -> Term:
    return R.of_rat(Q.of_nat(n))


def factorial(n: Term) -> Term:
    return of_nat(NF.fact(n))


@power.theorem
def of_nat_zero() -> Prop:
    return Eq(of_nat(N.zero), R.zero)


@power.proof(of_nat_zero)
def _prove_of_nat_zero(ctx: ProofContext) -> None:
    ctx.rfl()


@power.theorem
def of_nat_one() -> Prop:
    return Eq(of_nat(N.succ(N.zero)), R.one)


@power.proof(of_nat_one)
def _prove_of_nat_one(ctx: ProofContext) -> None:
    ctx.rfl()


@power.theorem
def of_nat_succ() -> Prop:
    return ForAll(n, Eq(of_nat(N.succ(n)), R.add(of_nat(n), R.one)))


@power.proof(of_nat_succ)
def _prove_of_nat_succ(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    q = Var("q", Q.Rat)
    ctx.exact(
        ctx.trans(
            ctx.congr(_law(ctx, Q.of_nat_succ, n0), (q, R.of_rat(q))),
            _law(ctx, R.of_rat_add, Q.of_nat(n0), Q.one),
        )
    )


@power.theorem
def of_nat_add() -> Prop:
    return ForAll([m, n], Eq(of_nat(N.add(m, n)), R.add(of_nat(m), of_nat(n))))


@power.proof(of_nat_add)
def _prove_of_nat_add(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    q = Var("q", Q.Rat)
    ctx.exact(
        ctx.trans(
            ctx.congr(_law(ctx, Q.of_nat_add, m0, n0), (q, R.of_rat(q))),
            _law(ctx, R.of_rat_add, Q.of_nat(m0), Q.of_nat(n0)),
        )
    )


@power.theorem
def of_nat_mul() -> Prop:
    return ForAll([m, n], Eq(of_nat(N.mul(m, n)), R.mul(of_nat(m), of_nat(n))))


@power.proof(of_nat_mul)
def _prove_of_nat_mul(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    q = Var("q", Q.Rat)
    ctx.exact(
        ctx.trans(
            ctx.congr(_law(ctx, Q.of_nat_mul, m0, n0), (q, R.of_rat(q))),
            _law(ctx, R.of_rat_mul, Q.of_nat(m0), Q.of_nat(n0)),
        )
    )


@power.theorem
def of_nat_nonneg() -> Prop:
    return ForAll(n, R.le(R.zero, of_nat(n)))


@power.proof(of_nat_nonneg)
def _prove_of_nat_nonneg(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ctx.exact(_law(ctx, R.le_refl, R.zero))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, of_nat_succ, n0))
        one_nonneg = _use(ctx, R.le_of_lt, (R.zero, R.one), ctx.thm(R.zero_lt_one))
        ctx.exact(_use(ctx, R.add_nonneg, (of_nat(n0), R.one), ih, one_nonneg))


@power.theorem
def of_nat_mono() -> Prop:
    return ForAll([m, n], NO.le(m, n) >> R.le(of_nat(m), of_nat(n)))


@power.proof(of_nat_mono)
def _prove_of_nat_mono(ctx: ProofContext) -> None:
    m0, _n0 = ctx.intro(), ctx.intro()
    k, reaches = ctx.obtain(ctx.intro())
    ctx.rewrite(reaches, reverse=True)
    ctx.rewrite(_law(ctx, of_nat_add, m0, k))
    ctx.rewrite(_law(ctx, R.add_comm, of_nat(m0), of_nat(k)))
    ctx.exact(_use(ctx, R.le_add_of_nonneg, (of_nat(k), of_nat(m0)), _law(ctx, of_nat_nonneg, k)))


@power.theorem
def of_nat_succ_pos() -> Prop:
    return ForAll(n, R.lt(R.zero, of_nat(N.succ(n))))


@power.proof(of_nat_succ_pos)
def _prove_of_nat_succ_pos(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.rewrite(_law(ctx, of_nat_succ, n0))
    ctx.exact(
        _use(
            ctx,
            AN.add_pos_of_nonneg,
            (of_nat(n0), R.one),
            _law(ctx, of_nat_nonneg, n0),
            ctx.thm(R.zero_lt_one),
        )
    )


pow = power.define_ind(
    "pow",
    [R.Real, N.Nat],
    R.Real,
    {"zero": lambda x_: R.one, "succ": lambda x_, n_, ih_: R.mul(ih_, x_)},
    on=1,
)


@power.theorem
def pow_zero() -> Prop:
    return ForAll(x, Eq(pow(x, N.zero), R.one))


@power.proof(pow_zero)
def _prove_pow_zero(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.rewrite(_law(ctx, pow, x0, N.zero))
    ih = Var("ih", R.Real)
    ctx.exact(
        ctx.spec(ctx.thm(nat_rec_zero, sorts={"R": R.Real}), R.one, Lam([n, ih], R.mul(ih, x0)))
    )


@power.theorem
def pow_succ() -> Prop:
    return ForAll([x, n], Eq(pow(x, N.succ(n)), R.mul(pow(x, n), x)))


@power.proof(pow_succ)
def _prove_pow_succ(ctx: ProofContext) -> None:
    x0, n0 = ctx.intro(), ctx.intro()
    ctx.rewrite(_law(ctx, pow, x0, N.succ(n0)))
    ctx.rewrite(_law(ctx, pow, x0, n0))
    ih = Var("ih", R.Real)
    ctx.exact(
        ctx.spec(ctx.thm(nat_rec_succ, sorts={"R": R.Real}), R.one, Lam([n, ih], R.mul(ih, x0)), n0)
    )


@power.theorem
def pow_one() -> Prop:
    return ForAll(x, Eq(pow(x, N.succ(N.zero)), x))


@power.proof(pow_one)
def _prove_pow_one(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.rewrite(_law(ctx, pow_succ, x0, N.zero))
    ctx.rewrite(_law(ctx, pow_zero, x0))
    ctx.ring()


@power.theorem
def pow_add() -> Prop:
    return ForAll([x, m, n], Eq(pow(x, N.add(m, n)), R.mul(pow(x, m), pow(x, n))))


@power.proof(pow_add)
def _prove_pow_add(ctx: ProofContext) -> None:
    x0, m0 = ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(_law(ctx, N.add_zero, m0))
        ctx.rewrite(_law(ctx, pow_zero, x0))
        ctx.ring()
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, N.add_succ, m0, n0))
        ctx.rewrite(_law(ctx, pow_succ, x0, N.add(m0, n0)))
        ctx.rewrite(_law(ctx, pow_succ, x0, n0))
        ctx.rewrite(ih)
        ctx.ring()


@power.theorem
def pow_nonneg() -> Prop:
    return ForAll(x, R.le(R.zero, x) >> ForAll(n, R.le(R.zero, pow(x, n))))


@power.proof(pow_nonneg)
def _prove_pow_nonneg(ctx: ProofContext) -> None:
    x0, hx = ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(_law(ctx, pow_zero, x0))
        ctx.exact(_use(ctx, R.le_of_lt, (R.zero, R.one), ctx.thm(R.zero_lt_one)))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, pow_succ, x0, n0))
        ctx.exact(_use(ctx, R.mul_nonneg, (pow(x0, n0), x0), ih, hx))


@power.theorem
def pow_pos() -> Prop:
    return ForAll(x, R.lt(R.zero, x) >> ForAll(n, R.lt(R.zero, pow(x, n))))


@power.proof(pow_pos)
def _prove_pow_pos(ctx: ProofContext) -> None:
    x0, hx = ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(_law(ctx, pow_zero, x0))
        ctx.exact(ctx.thm(R.zero_lt_one))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, pow_succ, x0, n0))
        ctx.exact(_use(ctx, R.mul_pos, (pow(x0, n0), x0), ih, hx))


@power.theorem
def pow_mul() -> Prop:
    return ForAll([x, y, n], Eq(pow(R.mul(x, y), n), R.mul(pow(x, n), pow(y, n))))


@power.proof(pow_mul)
def _prove_pow_mul(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():
        for term in (R.mul(x0, y0), x0, y0):
            ctx.rewrite(_law(ctx, pow_zero, term))
        ctx.ring()
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        for term in (R.mul(x0, y0), x0, y0):
            ctx.rewrite(_law(ctx, pow_succ, term, n0))
        ctx.rewrite(ih)
        ctx.ring()


@power.theorem
def abs_pow() -> Prop:
    return ForAll([x, n], Eq(AN.abs_(pow(x, n)), pow(AN.abs_(x), n)))


@power.proof(abs_pow)
def _prove_abs_pow(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(_law(ctx, pow_zero, x0))
        ctx.rewrite(_law(ctx, pow_zero, AN.abs_(x0)))
        pos = _use(ctx, R.le_of_lt, (R.zero, R.one), ctx.thm(R.zero_lt_one))
        ctx.exact(_use(ctx, AN.abs_of_nonneg, (R.one,), pos))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, pow_succ, x0, n0))
        ctx.rewrite(_law(ctx, pow_succ, AN.abs_(x0), n0))
        ctx.rewrite(_law(ctx, AN.abs_mul, pow(x0, n0), x0))
        ctx.rewrite(ih)
        ctx.rfl()


@power.theorem
def pow_zero_succ() -> Prop:
    return ForAll(n, Eq(pow(R.zero, N.succ(n)), R.zero))


@power.proof(pow_zero_succ)
def _prove_pow_zero_succ(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.rewrite(_law(ctx, pow_succ, R.zero, n0))
    ctx.ring()


@power.theorem
def factorial_zero() -> Prop:
    return Eq(factorial(N.zero), R.one)


@power.proof(factorial_zero)
def _prove_factorial_zero(ctx: ProofContext) -> None:
    ctx.rewrite(ctx.thm(NF.fact_zero))
    ctx.rfl()


@power.theorem
def factorial_succ() -> Prop:
    return ForAll(n, Eq(factorial(N.succ(n)), R.mul(of_nat(N.succ(n)), factorial(n))))


@power.proof(factorial_succ)
def _prove_factorial_succ(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.rewrite(_law(ctx, NF.fact_succ, n0))
    ctx.exact(_law(ctx, of_nat_mul, N.succ(n0), NF.fact(n0)))


@power.theorem
def factorial_pos() -> Prop:
    return ForAll(n, R.lt(R.zero, factorial(n)))


@power.proof(factorial_pos)
def _prove_factorial_pos(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(ctx.thm(factorial_zero))
        ctx.exact(ctx.thm(R.zero_lt_one))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, factorial_succ, n0))
        ctx.exact(
            _use(
                ctx,
                R.mul_pos,
                (of_nat(N.succ(n0)), factorial(n0)),
                _law(ctx, of_nat_succ_pos, n0),
                ih,
            )
        )


@power.theorem
def one_pow() -> Prop:
    return ForAll(n, Eq(pow(R.one, n), R.one))


@power.proof(one_pow)
def _prove_one_pow(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ctx.exact(_law(ctx, pow_zero, R.one))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, pow_succ, R.one, n0))
        ctx.rewrite(ih)
        ctx.exact(_law(ctx, R.mul_one, R.one))
