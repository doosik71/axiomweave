"""Binomial coefficients and the general Binomial Theorem (`alg.binomial`, M18).

Defines Pascal's binomial coefficients `choose(n, k)` on `Nat`, general powers `cpow`
and natural-number scalar multiplication `nsmul`, and proves the Binomial Theorem over
any commutative semiring (`CommSemiring`) using `data.bigop.bigop` and
`data.fin_bigop.range_list`:

    (x + y)^n = Σ_{k ∈ range(n + 1)} choose(n, k) · x^k · y^(n - k)

Because `Nat`, `Int`, `Rat`, `Real`, and `Complex` all carry `CommSemiring` instances,
the same API instantiates directly across concrete number systems without re-proving.
"""

from axiomweave import Eq, ForAll, Fun, Lam, Prop, SortParam, Term, Theory, Var
from axiomweave.language.inductive import make_nat_rec
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.algebra import ring as RG
from axiomweave.lib.algebra.structures import CommMonoid, CommSemiring
from axiomweave.lib.arithmetic import modular as M
from axiomweave.lib.arithmetic import order as NO
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.data.bigop import bigop, bigop_congr, bigop_cons, bigop_nil, bigop_op
from axiomweave.lib.data.fin_bigop import (
    bigop_range_succ,
    bigop_range_succ_shift,
    bigop_range_zero,
    fin_bigop_thy,
    mem_range_iff,
    range_list,
)
from axiomweave.lib.data.list import List, mem
from axiomweave.lib.numbers.quotient import chain

binomial = Theory("alg.binomial", imports=[fin_bigop_thy, RG.ring, M.mod_theory])

A, B, C = SortParam("A"), SortParam("B"), SortParam("C")
CS = CommSemiring.over(A)

one_n = N.succ(N.zero)
k, m, n = (Var(name, N.Nat) for name in ("k", "m", "n"))
x, y, c = (Var(name, A) for name in ("x", "y", "c"))
f_a = Var("f_a", Fun(N.Nat, A))
xs_n = Var("xs_n", List(N.Nat))

_, _nat_rec_zero, _nat_rec_succ = make_nat_rec(N.Nat, N.zero, N.succ)


def _app(f: Term, t: Term) -> Term:
    res = f(t)
    assert isinstance(res, Term)
    return res


def _app2(f: Term, t1: Term, t2: Term) -> Term:
    res = f(t1, t2)
    assert isinstance(res, Term)
    return res


# --- binomial coefficients choose(n, k) ------------------------------------------------

_row_k = Var("rk", N.Nat)
choose_row = binomial.define_ind(
    "choose_row",
    [N.Nat],
    Fun(N.Nat, N.Nat),
    {
        "zero": lambda: Lam(_row_k, M.eqb(_row_k, N.zero)),
        "succ": lambda _n, ih: Lam(
            _row_k, M.ite(_row_k, N.add(_app(ih, M.pred(_row_k)), _app(ih, _row_k)), one_n)
        ),
    },
    on=0,
)

choose = binomial.define(
    "choose",
    [N.Nat, N.Nat],
    N.Nat,
    lambda n_, k_: _app(choose_row(n_), k_),
)


# --- general power and Nat scalar multiplication ---------------------------------------

cpow = binomial.define_ind(
    "cpow",
    [Fun(A, A, A), A, A, N.Nat],
    A,
    {
        "zero": lambda mul_, one_, x_: one_,
        "succ": lambda mul_, one_, x_, _n, ih: _app2(mul_, x_, ih),
    },
    on=3,
    params=[A],
)

nsmul = binomial.define_ind(
    "nsmul",
    [Fun(A, A, A), A, A, N.Nat],
    A,
    {
        "zero": lambda add_, zero_, x_: zero_,
        "succ": lambda add_, zero_, x_, _n, ih: _app2(add_, x_, ih),
    },
    on=3,
    params=[A],
)


# --- choose properties -----------------------------------------------------------------


def _choose_row_step(ctx: ProofContext, n_: Term, k_: Term) -> Fact:
    """Apply `choose_row(n_) = nat_rec(...)` to `k_`."""
    fn_v = Var("_f", Fun(N.Nat, N.Nat))
    return ctx.congr(ctx.spec(ctx.thm(choose_row), n_), (fn_v, _app(fn_v, k_)))


@binomial.theorem
def choose_zero_zero() -> Prop:
    return Eq(choose(N.zero, N.zero), one_n)


@binomial.proof(choose_zero_zero)
def _prove_choose_zero_zero(ctx: ProofContext) -> None:
    ctx.rewrite(ctx.spec(ctx.thm(choose), N.zero, N.zero))
    ctx.rewrite(_choose_row_step(ctx, N.zero, N.zero))
    ih_r = Var("ih", Fun(N.Nat, N.Nat))
    fn_v = Var("_f", Fun(N.Nat, N.Nat))
    rec_eq = ctx.spec(
        ctx.thm(_nat_rec_zero, sorts={"R": Fun(N.Nat, N.Nat)}),
        Lam(_row_k, M.eqb(_row_k, N.zero)),
        Lam(
            [n, ih_r],
            Lam(
                _row_k, M.ite(_row_k, N.add(_app(ih_r, M.pred(_row_k)), _app(ih_r, _row_k)), one_n)
            ),
        ),
    )
    ctx.rewrite(ctx.congr(rec_eq, (fn_v, _app(fn_v, N.zero))))
    ctx.exact(ctx.spec(ctx.thm(M.eqb_self), N.zero))


@binomial.theorem
def choose_zero_succ() -> Prop:
    return ForAll(k, Eq(choose(N.zero, N.succ(k)), N.zero))


@binomial.proof(choose_zero_succ)
def _prove_choose_zero_succ(ctx: ProofContext) -> None:
    k0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(choose), N.zero, N.succ(k0)))
    ctx.rewrite(_choose_row_step(ctx, N.zero, N.succ(k0)))
    ih_r = Var("ih", Fun(N.Nat, N.Nat))
    fn_v = Var("_f", Fun(N.Nat, N.Nat))
    rec_eq = ctx.spec(
        ctx.thm(_nat_rec_zero, sorts={"R": Fun(N.Nat, N.Nat)}),
        Lam(_row_k, M.eqb(_row_k, N.zero)),
        Lam(
            [n, ih_r],
            Lam(
                _row_k, M.ite(_row_k, N.add(_app(ih_r, M.pred(_row_k)), _app(ih_r, _row_k)), one_n)
            ),
        ),
    )
    ctx.rewrite(ctx.congr(rec_eq, (fn_v, _app(fn_v, N.succ(k0)))))
    ctx.exact(
        ctx.mp(
            ctx.spec(ctx.thm(M.eqb_of_ne), N.succ(k0), N.zero),
            ctx.spec(ctx.thm(N.succ_ne_zero), k0),
        )
    )


@binomial.theorem
def choose_succ_zero() -> Prop:
    return ForAll(n, Eq(choose(N.succ(n), N.zero), one_n))


@binomial.proof(choose_succ_zero)
def _prove_choose_succ_zero(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(choose), N.succ(n0), N.zero))
    ctx.rewrite(_choose_row_step(ctx, N.succ(n0), N.zero))
    ih_r = Var("ih", Fun(N.Nat, N.Nat))
    fn_v = Var("_f", Fun(N.Nat, N.Nat))
    rec_eq = ctx.spec(
        ctx.thm(_nat_rec_succ, sorts={"R": Fun(N.Nat, N.Nat)}),
        Lam(_row_k, M.eqb(_row_k, N.zero)),
        Lam(
            [n, ih_r],
            Lam(
                _row_k, M.ite(_row_k, N.add(_app(ih_r, M.pred(_row_k)), _app(ih_r, _row_k)), one_n)
            ),
        ),
        n0,
    )
    ctx.rewrite(ctx.congr(rec_eq, (fn_v, _app(fn_v, N.zero))))
    ctx.rewrite(ctx.symm(_choose_row_step(ctx, n0, M.pred(N.zero))))
    ctx.rewrite(ctx.symm(_choose_row_step(ctx, n0, N.zero)))
    ih_n0 = choose_row(n0)
    ctx.exact(
        ctx.spec(
            ctx.thm(M.ite_zero),
            N.add(_app(ih_n0, M.pred(N.zero)), _app(ih_n0, N.zero)),
            one_n,
        )
    )


@binomial.theorem
def choose_zero_right() -> Prop:
    return ForAll(n, Eq(choose(n, N.zero), one_n))


@binomial.proof(choose_zero_right)
def _prove_choose_zero_right(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ctx.exact(ctx.thm(choose_zero_zero))
    with ctx.focus():
        n0, _ih = ctx.intro(), ctx.intro()
        ctx.exact(ctx.spec(ctx.thm(choose_succ_zero), n0))


@binomial.theorem
def choose_succ_succ() -> Prop:
    """Pascal's recurrence: C(n + 1, k + 1) = C(n, k) + C(n, k + 1)."""
    return ForAll(
        [n, k], Eq(choose(N.succ(n), N.succ(k)), N.add(choose(n, k), choose(n, N.succ(k))))
    )


@binomial.proof(choose_succ_succ)
def _prove_choose_succ_succ(ctx: ProofContext) -> None:
    n0, k0 = ctx.intro(), ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(choose), N.succ(n0), N.succ(k0)))
    ctx.rewrite(ctx.spec(ctx.thm(choose), n0, k0))
    ctx.rewrite(ctx.spec(ctx.thm(choose), n0, N.succ(k0)))
    ctx.rewrite(_choose_row_step(ctx, N.succ(n0), N.succ(k0)))
    ih_r = Var("ih", Fun(N.Nat, N.Nat))
    fn_v = Var("_f", Fun(N.Nat, N.Nat))
    rec_eq = ctx.spec(
        ctx.thm(_nat_rec_succ, sorts={"R": Fun(N.Nat, N.Nat)}),
        Lam(_row_k, M.eqb(_row_k, N.zero)),
        Lam(
            [n, ih_r],
            Lam(
                _row_k, M.ite(_row_k, N.add(_app(ih_r, M.pred(_row_k)), _app(ih_r, _row_k)), one_n)
            ),
        ),
        n0,
    )
    ctx.rewrite(ctx.congr(rec_eq, (fn_v, _app(fn_v, N.succ(k0)))))
    ctx.rewrite(ctx.symm(_choose_row_step(ctx, n0, M.pred(N.succ(k0)))))
    ctx.rewrite(ctx.symm(_choose_row_step(ctx, n0, N.succ(k0))))
    ih_n0 = choose_row(n0)
    ctx.rewrite(
        ctx.spec(
            ctx.thm(M.ite_succ),
            k0,
            N.add(_app(ih_n0, M.pred(N.succ(k0))), _app(ih_n0, N.succ(k0))),
            one_n,
        )
    )
    ctx.rewrite(ctx.spec(ctx.thm(M.pred_succ), k0))
    ctx.rfl()


@binomial.theorem
def choose_eq_zero_of_lt() -> Prop:
    return ForAll([n, k], NO.lt(n, k) >> Eq(choose(n, k), N.zero))


@binomial.proof(choose_eq_zero_of_lt)
def _prove_choose_eq_zero_of_lt(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ctx.induction()
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(
                ctx.absurd(
                    ctx.mp(ctx.spec(ctx.thm(NO.not_lt_zero), N.zero), h), ctx.goals[0].target
                )
            )
        with ctx.focus():
            k0, _ihk = ctx.intro(), ctx.intro()
            _h = ctx.intro()
            ctx.exact(ctx.spec(ctx.thm(choose_zero_succ), k0))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.induction()
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(
                ctx.absurd(
                    ctx.mp(ctx.spec(ctx.thm(NO.not_lt_zero), N.succ(n0)), h), ctx.goals[0].target
                )
            )
        with ctx.focus():
            k0, _ihk = ctx.intro(), ctx.intro()
            h_lt = ctx.intro()  # succ(n0) < succ(k0), i.e. succ(succ(n0)) <= succ(k0)
            n_lt_k = ctx.mp(ctx.spec(ctx.thm(NO.le_of_succ_le_succ), N.succ(n0), k0), h_lt)
            n_lt_sk = ctx.mp(
                ctx.mp(ctx.spec(ctx.thm(NO.lt_trans), n0, k0, N.succ(k0)), n_lt_k),
                ctx.spec(ctx.thm(NO.lt_succ), k0),
            )
            ctx.rewrite(ctx.spec(ctx.thm(choose_succ_succ), n0, k0))
            ctx.rewrite(ctx.mp(ctx.spec(ih, k0), n_lt_k))
            ctx.rewrite(ctx.mp(ctx.spec(ih, N.succ(k0)), n_lt_sk))
            ctx.exact(ctx.spec(ctx.thm(N.add_zero), N.zero))


@binomial.theorem
def choose_self() -> Prop:
    return ForAll(n, Eq(choose(n, n), one_n))


@binomial.proof(choose_self)
def _prove_choose_self(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ctx.exact(ctx.thm(choose_zero_zero))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(choose_succ_succ), n0, n0))
        ctx.rewrite(ih)
        ctx.rewrite(
            ctx.mp(
                ctx.spec(ctx.thm(choose_eq_zero_of_lt), n0, N.succ(n0)),
                ctx.spec(ctx.thm(NO.lt_succ), n0),
            )
        )
        ctx.exact(ctx.spec(ctx.thm(N.add_zero), one_n))


# --- cpow and nsmul defining equations and laws ----------------------------------------


@binomial.theorem
def cpow_zero() -> Prop:
    mul_v, one_v = Var("mul_v", Fun(A, A, A)), Var("one_v", A)
    return ForAll([mul_v, one_v, x], Eq(cpow[A](mul_v, one_v, x, N.zero), one_v))


@binomial.proof(cpow_zero)
def _prove_cpow_zero(ctx: ProofContext) -> None:
    mul0, one0, x0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(cpow, sorts={A: A}), mul0, one0, x0, N.zero))
    ih_a = Var("ih", A)
    ctx.exact(
        ctx.spec(
            ctx.thm(_nat_rec_zero, sorts={"R": A}),
            one0,
            Lam([n, ih_a], _app2(mul0, x0, ih_a)),
        )
    )


@binomial.theorem
def cpow_succ() -> Prop:
    mul_v, one_v = Var("mul_v", Fun(A, A, A)), Var("one_v", A)
    return ForAll(
        [mul_v, one_v, x, n],
        Eq(cpow[A](mul_v, one_v, x, N.succ(n)), _app2(mul_v, x, cpow[A](mul_v, one_v, x, n))),
    )


@binomial.proof(cpow_succ)
def _prove_cpow_succ(ctx: ProofContext) -> None:
    mul0, one0, x0, n0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(cpow, sorts={A: A}), mul0, one0, x0, N.succ(n0)))
    ctx.rewrite(ctx.spec(ctx.thm(cpow, sorts={A: A}), mul0, one0, x0, n0))
    ih_a = Var("ih", A)
    ctx.exact(
        ctx.spec(
            ctx.thm(_nat_rec_succ, sorts={"R": A}),
            one0,
            Lam([n, ih_a], _app2(mul0, x0, ih_a)),
            n0,
        )
    )


@binomial.theorem
def nsmul_zero() -> Prop:
    add_v, zero_v = Var("add_v", Fun(A, A, A)), Var("zero_v", A)
    return ForAll([add_v, zero_v, x], Eq(nsmul[A](add_v, zero_v, x, N.zero), zero_v))


@binomial.proof(nsmul_zero)
def _prove_nsmul_zero(ctx: ProofContext) -> None:
    add0, zero0, x0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(nsmul, sorts={A: A}), add0, zero0, x0, N.zero))
    ih_a = Var("ih", A)
    ctx.exact(
        ctx.spec(
            ctx.thm(_nat_rec_zero, sorts={"R": A}),
            zero0,
            Lam([n, ih_a], _app2(add0, x0, ih_a)),
        )
    )


@binomial.theorem
def nsmul_succ() -> Prop:
    add_v, zero_v = Var("add_v", Fun(A, A, A)), Var("zero_v", A)
    return ForAll(
        [add_v, zero_v, x, n],
        Eq(nsmul[A](add_v, zero_v, x, N.succ(n)), _app2(add_v, x, nsmul[A](add_v, zero_v, x, n))),
    )


@binomial.proof(nsmul_succ)
def _prove_nsmul_succ(ctx: ProofContext) -> None:
    add0, zero0, x0, n0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(nsmul, sorts={A: A}), add0, zero0, x0, N.succ(n0)))
    ctx.rewrite(ctx.spec(ctx.thm(nsmul, sorts={A: A}), add0, zero0, x0, n0))
    ih_a = Var("ih", A)
    ctx.exact(
        ctx.spec(
            ctx.thm(_nat_rec_succ, sorts={"R": A}),
            zero0,
            Lam([n, ih_a], _app2(add0, x0, ih_a)),
            n0,
        )
    )


@binomial.theorem
def nsmul_one() -> Prop:
    return CS.forall(ForAll(x, Eq(nsmul[A](CS.add, CS.zero, x, one_n), x)))


@binomial.proof(nsmul_one)
def _prove_nsmul_one(ctx: ProofContext) -> None:
    cs_a, h_cs = RG._open(ctx, CommSemiring)
    x0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(nsmul_succ, sorts={A: A}), cs_a.add, cs_a.zero, x0, N.zero))
    ctx.rewrite(ctx.spec(ctx.thm(nsmul_zero, sorts={A: A}), cs_a.add, cs_a.zero, x0))
    ctx.exact(cs_a.use(ctx, RG.add_zero, h_cs, x0))


@binomial.theorem
def nsmul_add() -> Prop:
    return CS.forall(
        ForAll(
            [x, m, n],
            Eq(
                nsmul[A](CS.add, CS.zero, x, N.add(m, n)),
                CS.add(nsmul[A](CS.add, CS.zero, x, m), nsmul[A](CS.add, CS.zero, x, n)),
            ),
        )
    )


@binomial.proof(nsmul_add)
def _prove_nsmul_add(ctx: ProofContext) -> None:
    cs_a, h_cs = RG._open(ctx, CommSemiring)
    x0 = ctx.intro()
    ctx.induction()
    with ctx.focus():
        n0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(N.zero_add), n0))
        ctx.rewrite(ctx.spec(ctx.thm(nsmul_zero, sorts={A: A}), cs_a.add, cs_a.zero, x0))
        ctx.exact(ctx.symm(cs_a.use(ctx, RG.zero_add, h_cs, nsmul[A](cs_a.add, cs_a.zero, x0, n0))))
    with ctx.focus():
        m0, ih = ctx.intro(), ctx.intro()
        n0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(N.succ_add), m0, n0))
        ctx.rewrite(
            ctx.spec(ctx.thm(nsmul_succ, sorts={A: A}), cs_a.add, cs_a.zero, x0, N.add(m0, n0))
        )
        ctx.rewrite(ctx.spec(ctx.thm(nsmul_succ, sorts={A: A}), cs_a.add, cs_a.zero, x0, m0))
        ctx.rewrite(ctx.spec(ih, n0))
        ctx.exact(
            ctx.symm(
                cs_a.use(
                    ctx,
                    RG.add_assoc,
                    h_cs,
                    x0,
                    nsmul[A](cs_a.add, cs_a.zero, x0, m0),
                    nsmul[A](cs_a.add, cs_a.zero, x0, n0),
                )
            )
        )


@binomial.theorem
def mul_nsmul() -> Prop:
    return CS.forall(
        ForAll(
            [c, x, n],
            Eq(
                CS.mul(c, nsmul[A](CS.add, CS.zero, x, n)),
                nsmul[A](CS.add, CS.zero, CS.mul(c, x), n),
            ),
        )
    )


@binomial.proof(mul_nsmul)
def _prove_mul_nsmul(ctx: ProofContext) -> None:
    cs_a, h_cs = RG._open(ctx, CommSemiring)
    c0, x0 = ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(ctx.spec(ctx.thm(nsmul_zero, sorts={A: A}), cs_a.add, cs_a.zero, x0))
        ctx.rewrite(
            ctx.spec(
                ctx.thm(nsmul_zero, sorts={A: A}), cs_a.add, cs_a.zero, _app2(cs_a.mul, c0, x0)
            )
        )
        ctx.exact(cs_a.use(ctx, RG.mul_zero, h_cs, c0))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(nsmul_succ, sorts={A: A}), cs_a.add, cs_a.zero, x0, n0))
        ctx.rewrite(
            ctx.spec(
                ctx.thm(nsmul_succ, sorts={A: A}),
                cs_a.add,
                cs_a.zero,
                _app2(cs_a.mul, c0, x0),
                n0,
            )
        )
        ctx.rewrite(cs_a.use(ctx, RG.mul_add, h_cs, c0, x0, nsmul[A](cs_a.add, cs_a.zero, x0, n0)))
        ctx.rewrite(ih)
        ctx.rfl()


@binomial.theorem
def bigop_mul_left() -> Prop:
    return CS.forall(
        ForAll(
            [c, f_a, xs_n],
            Eq(
                CS.mul(c, bigop[N.Nat, A](CS.add, CS.zero, f_a, xs_n)),
                bigop[N.Nat, A](CS.add, CS.zero, Lam(k, CS.mul(c, _app(f_a, k))), xs_n),
            ),
        )
    )


@binomial.proof(bigop_mul_left)
def _prove_bigop_mul_left(ctx: ProofContext) -> None:
    cs_a, h_cs = RG._open(ctx, CommSemiring)
    c0, f0 = ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(ctx.spec(ctx.thm(bigop_nil, sorts={A: N.Nat, B: A}), cs_a.add, cs_a.zero, f0))
        ctx.rewrite(
            ctx.spec(
                ctx.thm(bigop_nil, sorts={A: N.Nat, B: A}),
                cs_a.add,
                cs_a.zero,
                Lam(k, _app2(cs_a.mul, c0, _app(f0, k))),
            )
        )
        ctx.exact(cs_a.use(ctx, RG.mul_zero, h_cs, c0))
    with ctx.focus():
        k0, ks0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(
            ctx.spec(ctx.thm(bigop_cons, sorts={A: N.Nat, B: A}), cs_a.add, cs_a.zero, f0, k0, ks0)
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(bigop_cons, sorts={A: N.Nat, B: A}),
                cs_a.add,
                cs_a.zero,
                Lam(k, _app2(cs_a.mul, c0, _app(f0, k))),
                k0,
                ks0,
            )
        )
        ctx.rewrite(
            cs_a.use(
                ctx,
                RG.mul_add,
                h_cs,
                c0,
                _app(f0, k0),
                bigop[N.Nat, A](cs_a.add, cs_a.zero, f0, ks0),
            )
        )
        ctx.rewrite(ih)
        ctx.rfl()


@binomial.theorem
def sub_succ_of_lt() -> Prop:
    return ForAll([k, n], NO.lt(k, n) >> Eq(M.sub(n, k), N.succ(M.sub(n, N.succ(k)))))


@binomial.proof(sub_succ_of_lt)
def _prove_sub_succ_of_lt(ctx: ProofContext) -> None:
    k0, n0 = ctx.intro(), ctx.intro()
    h_lt = ctx.intro()  # succ(k0) <= n0
    # sub(n0, succ(k0)) + succ(k0) = n0  =>  succ(sub(n0, succ(k0))) + k0 = n0
    eq1 = ctx.mp(ctx.spec(ctx.thm(M.sub_add_cancel), N.succ(k0), n0), h_lt)
    eq2 = chain(
        ctx,
        ctx.spec(ctx.thm(N.succ_add), M.sub(n0, N.succ(k0)), k0),
        ctx.symm(ctx.spec(ctx.thm(N.add_succ), M.sub(n0, N.succ(k0)), k0)),
        eq1,
    )
    ctx.exact(
        ctx.trans(
            ctx.congr(ctx.symm(eq2), (m, M.sub(m, k0))),
            ctx.spec(ctx.thm(M.add_sub_cancel), N.succ(M.sub(n0, N.succ(k0))), k0),
        )
    )


# --- the general Binomial Theorem over any CommSemiring --------------------------------


def _bterm(cs_: CommSemiring, x_: Term, y_: Term, n_: Term, k_: Term) -> Term:
    return nsmul[cs_.carrier](
        cs_.add,
        cs_.zero,
        _app2(
            cs_.mul,
            cpow[cs_.carrier](cs_.mul, cs_.one, x_, k_),
            cpow[cs_.carrier](cs_.mul, cs_.one, y_, M.sub(n_, k_)),
        ),
        choose(n_, k_),
    )


@binomial.theorem
def binomial_theorem() -> Prop:
    """(x + y)^n = Σ_{k ∈ range(n + 1)} choose(n, k) · x^k · y^(n - k) in any CommSemiring."""
    return CS.forall(
        ForAll(
            [x, y, n],
            Eq(
                cpow[A](CS.mul, CS.one, CS.add(x, y), n),
                bigop[N.Nat, A](
                    CS.add,
                    CS.zero,
                    Lam(k, _bterm(CS, x, y, n, k)),
                    range_list(N.succ(n)),
                ),
            ),
        )
    )


@binomial.proof(binomial_theorem)
def _prove_binomial_theorem(ctx: ProofContext) -> None:
    cs_a, h_cs = RG._open(ctx, CommSemiring)
    x0, y0 = ctx.intro(), ctx.intro()
    h_add_cm = ctx.and_left(ctx.and_left(ctx.and_left(h_cs)))
    add_cm = CommMonoid(A, cs_a.add, cs_a.zero)
    h_add_m = add_cm.part(ctx, h_add_cm, "monoid")
    b_succ = ctx.mp(ctx.spec(ctx.thm(bigop_range_succ, sorts={C: A}), cs_a.add, cs_a.zero), h_add_m)
    b_shift = ctx.mp(
        ctx.spec(ctx.thm(bigop_range_succ_shift, sorts={C: A}), cs_a.add, cs_a.zero), h_add_m
    )
    b_op = ctx.mp(
        ctx.spec(ctx.thm(bigop_op, sorts={A: N.Nat, B: A}), cs_a.add, cs_a.zero), h_add_cm
    )

    ctx.induction()
    with ctx.focus():
        ctx.rewrite(
            ctx.spec(ctx.thm(cpow_zero, sorts={A: A}), cs_a.mul, cs_a.one, _app2(cs_a.add, x0, y0))
        )
        ctx.rewrite(ctx.spec(b_succ, Lam(k, _bterm(cs_a, x0, y0, N.zero, k)), N.zero))
        ctx.rewrite(
            ctx.spec(
                ctx.thm(bigop_range_zero, sorts={C: A}),
                cs_a.add,
                cs_a.zero,
                Lam(k, _bterm(cs_a, x0, y0, N.zero, k)),
            )
        )
        ctx.rewrite(ctx.spec(ctx.thm(M.sub_zero), N.zero))
        ctx.rewrite(ctx.spec(ctx.thm(cpow_zero, sorts={A: A}), cs_a.mul, cs_a.one, x0))
        ctx.rewrite(ctx.spec(ctx.thm(cpow_zero, sorts={A: A}), cs_a.mul, cs_a.one, y0))
        ctx.rewrite(ctx.thm(choose_zero_zero))
        ctx.rewrite(cs_a.use(ctx, RG.one_mul, h_cs, cs_a.one))
        ctx.rewrite(cs_a.use(ctx, nsmul_one, h_cs, cs_a.one))
        ctx.exact(ctx.symm(cs_a.use(ctx, RG.zero_add, h_cs, cs_a.one)))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        t_n = Lam(k, _bterm(cs_a, x0, y0, n0, k))
        t_sn = Lam(k, _bterm(cs_a, x0, y0, N.succ(n0), k))
        # LHS = (x + y) * (x + y)^n = x * S_n + y * S_n
        lhs_split = chain(
            ctx,
            ctx.spec(
                ctx.thm(cpow_succ, sorts={A: A}), cs_a.mul, cs_a.one, _app2(cs_a.add, x0, y0), n0
            ),
            ctx.congr(ih, (c, _app2(cs_a.mul, _app2(cs_a.add, x0, y0), c))),
            cs_a.use(
                ctx,
                RG.add_mul,
                h_cs,
                x0,
                y0,
                bigop[N.Nat, A](cs_a.add, cs_a.zero, t_n, range_list(N.succ(n0))),
            ),
        )
        # Push x and y inside bigop
        tx_fn = Lam(k, _app2(cs_a.mul, x0, _bterm(cs_a, x0, y0, n0, k)))
        ty_fn = Lam(k, _app2(cs_a.mul, y0, _bterm(cs_a, x0, y0, n0, k)))
        x_in = cs_a.use(ctx, bigop_mul_left, h_cs, x0, t_n, range_list(N.succ(n0)))
        y_in = cs_a.use(ctx, bigop_mul_left, h_cs, y0, t_n, range_list(N.succ(n0)))
        # Split x-sum at top (k = n0), y-sum at bottom (k = 0)
        x_part = ctx.trans(x_in, ctx.spec(b_succ, tx_fn, n0))
        y_part = ctx.trans(y_in, ctx.spec(b_shift, ty_fn, n0))
        # Boundary terms: tx_fn(n0) = t_sn(succ(n0)) and ty_fn(0) = t_sn(0)
        top_eq = ctx.have(
            Eq(
                _app2(cs_a.mul, x0, _bterm(cs_a, x0, y0, n0, n0)),
                _bterm(cs_a, x0, y0, N.succ(n0), N.succ(n0)),
            )
        )
        with ctx.focus():
            ctx.rewrite(ctx.spec(ctx.thm(M.sub_self), n0))
            ctx.rewrite(ctx.spec(ctx.thm(M.sub_self), N.succ(n0)))
            ctx.rewrite(ctx.spec(ctx.thm(choose_self), n0))
            ctx.rewrite(ctx.spec(ctx.thm(choose_self), N.succ(n0)))
            ctx.rewrite(
                cs_a.use(
                    ctx,
                    nsmul_one,
                    h_cs,
                    _app2(
                        cs_a.mul,
                        cpow[A](cs_a.mul, cs_a.one, x0, n0),
                        cpow[A](cs_a.mul, cs_a.one, y0, N.zero),
                    ),
                )
            )
            ctx.rewrite(
                cs_a.use(
                    ctx,
                    nsmul_one,
                    h_cs,
                    _app2(
                        cs_a.mul,
                        cpow[A](cs_a.mul, cs_a.one, x0, N.succ(n0)),
                        cpow[A](cs_a.mul, cs_a.one, y0, N.zero),
                    ),
                )
            )
            ctx.rewrite(ctx.spec(ctx.thm(cpow_zero, sorts={A: A}), cs_a.mul, cs_a.one, y0))
            ctx.rewrite(cs_a.use(ctx, RG.mul_one, h_cs, cpow[A](cs_a.mul, cs_a.one, x0, n0)))
            ctx.rewrite(
                cs_a.use(ctx, RG.mul_one, h_cs, cpow[A](cs_a.mul, cs_a.one, x0, N.succ(n0)))
            )
            ctx.exact(
                ctx.symm(ctx.spec(ctx.thm(cpow_succ, sorts={A: A}), cs_a.mul, cs_a.one, x0, n0))
            )

        bot_eq = ctx.have(
            Eq(
                _app2(cs_a.mul, y0, _bterm(cs_a, x0, y0, n0, N.zero)),
                _bterm(cs_a, x0, y0, N.succ(n0), N.zero),
            )
        )
        with ctx.focus():
            ctx.rewrite(ctx.spec(ctx.thm(M.sub_zero), n0))
            ctx.rewrite(ctx.spec(ctx.thm(M.sub_zero), N.succ(n0)))
            ctx.rewrite(ctx.spec(ctx.thm(choose_zero_right), n0))
            ctx.rewrite(ctx.spec(ctx.thm(choose_zero_right), N.succ(n0)))
            ctx.rewrite(
                cs_a.use(
                    ctx,
                    nsmul_one,
                    h_cs,
                    _app2(
                        cs_a.mul,
                        cpow[A](cs_a.mul, cs_a.one, x0, N.zero),
                        cpow[A](cs_a.mul, cs_a.one, y0, n0),
                    ),
                )
            )
            ctx.rewrite(
                cs_a.use(
                    ctx,
                    nsmul_one,
                    h_cs,
                    _app2(
                        cs_a.mul,
                        cpow[A](cs_a.mul, cs_a.one, x0, N.zero),
                        cpow[A](cs_a.mul, cs_a.one, y0, N.succ(n0)),
                    ),
                )
            )
            ctx.rewrite(ctx.spec(ctx.thm(cpow_zero, sorts={A: A}), cs_a.mul, cs_a.one, x0))
            ctx.rewrite(cs_a.use(ctx, RG.one_mul, h_cs, cpow[A](cs_a.mul, cs_a.one, y0, n0)))
            ctx.rewrite(
                cs_a.use(ctx, RG.one_mul, h_cs, cpow[A](cs_a.mul, cs_a.one, y0, N.succ(n0)))
            )
            ctx.exact(
                ctx.symm(ctx.spec(ctx.thm(cpow_succ, sorts={A: A}), cs_a.mul, cs_a.one, y0, n0))
            )

        # Middle terms: for k < n0, tx_fn(k) + ty_fn(succ(k)) = t_sn(succ(k))
        ty_shift = Lam(k, _app2(cs_a.mul, y0, _bterm(cs_a, x0, y0, n0, N.succ(k))))
        mid_congr = ctx.have(
            ForAll(
                k,
                mem[N.Nat](k, range_list(n0))
                >> Eq(
                    _app2(
                        cs_a.add,
                        _app2(cs_a.mul, x0, _bterm(cs_a, x0, y0, n0, k)),
                        _app2(cs_a.mul, y0, _bterm(cs_a, x0, y0, n0, N.succ(k))),
                    ),
                    _bterm(cs_a, x0, y0, N.succ(n0), N.succ(k)),
                ),
            )
        )
        with ctx.focus():
            k0 = ctx.intro()
            hk_mem = ctx.intro()
            k_lt_n = ctx.mp(ctx.and_left(ctx.spec(ctx.thm(mem_range_iff), n0, k0)), hk_mem)
            sub_eq = ctx.mp(ctx.spec(ctx.thm(sub_succ_of_lt), k0, n0), k_lt_n)
            # Push x0 and y0 inside nsmul
            ctx.rewrite(
                cs_a.use(
                    ctx,
                    mul_nsmul,
                    h_cs,
                    x0,
                    _app2(
                        cs_a.mul,
                        cpow[A](cs_a.mul, cs_a.one, x0, k0),
                        cpow[A](cs_a.mul, cs_a.one, y0, M.sub(n0, k0)),
                    ),
                    choose(n0, k0),
                )
            )
            ctx.rewrite(
                cs_a.use(
                    ctx,
                    mul_nsmul,
                    h_cs,
                    y0,
                    _app2(
                        cs_a.mul,
                        cpow[A](cs_a.mul, cs_a.one, x0, N.succ(k0)),
                        cpow[A](cs_a.mul, cs_a.one, y0, M.sub(n0, N.succ(k0))),
                    ),
                    choose(n0, N.succ(k0)),
                )
            )
            # Monomial 1: x0 * (x0^k * y0^(n-k)) = x0^(k+1) * y0^(n-k)
            mon = _app2(
                cs_a.mul,
                cpow[A](cs_a.mul, cs_a.one, x0, N.succ(k0)),
                cpow[A](cs_a.mul, cs_a.one, y0, M.sub(n0, k0)),
            )
            m1_eq = chain(
                ctx,
                ctx.symm(
                    cs_a.use(
                        ctx,
                        RG.mul_assoc,
                        h_cs,
                        x0,
                        cpow[A](cs_a.mul, cs_a.one, x0, k0),
                        cpow[A](cs_a.mul, cs_a.one, y0, M.sub(n0, k0)),
                    )
                ),
                ctx.congr(
                    ctx.symm(
                        ctx.spec(ctx.thm(cpow_succ, sorts={A: A}), cs_a.mul, cs_a.one, x0, k0)
                    ),
                    (c, _app2(cs_a.mul, c, cpow[A](cs_a.mul, cs_a.one, y0, M.sub(n0, k0)))),
                ),
            )
            # Monomial 2: y0 * (x0^(k+1) * y0^(n-(k+1))) = x0^(k+1) * (y0 * y0^(n-(k+1))) = x0^(k+1) * y0^(n-k)
            xk1 = cpow[A](cs_a.mul, cs_a.one, x0, N.succ(k0))
            yr = cpow[A](cs_a.mul, cs_a.one, y0, M.sub(n0, N.succ(k0)))
            m2_eq = chain(
                ctx,
                ctx.symm(cs_a.use(ctx, RG.mul_assoc, h_cs, y0, xk1, yr)),
                ctx.congr(cs_a.use(ctx, RG.mul_comm, h_cs, y0, xk1), (c, _app2(cs_a.mul, c, yr))),
                cs_a.use(ctx, RG.mul_assoc, h_cs, xk1, y0, yr),
                ctx.congr(
                    ctx.symm(
                        ctx.spec(
                            ctx.thm(cpow_succ, sorts={A: A}),
                            cs_a.mul,
                            cs_a.one,
                            y0,
                            M.sub(n0, N.succ(k0)),
                        )
                    ),
                    (c, _app2(cs_a.mul, xk1, c)),
                ),
                ctx.congr(
                    ctx.symm(sub_eq),
                    (m, _app2(cs_a.mul, xk1, cpow[A](cs_a.mul, cs_a.one, y0, m))),
                ),
            )
            ctx.rewrite(m1_eq)
            ctx.rewrite(m2_eq)
            ctx.rewrite(
                ctx.symm(
                    cs_a.use(ctx, nsmul_add, h_cs, mon, choose(n0, k0), choose(n0, N.succ(k0)))
                )
            )
            ctx.rewrite(ctx.symm(ctx.spec(ctx.thm(choose_succ_succ), n0, k0)))
            ctx.rewrite(ctx.spec(ctx.thm(M.succ_sub_succ), n0, k0))
            ctx.rfl()

        # Combine sums: (S_x + top) + (bot + S_y) = (bot + (S_x + S_y)) + top = (bot + S_mid) + top = RHS
        sx = bigop[N.Nat, A](cs_a.add, cs_a.zero, tx_fn, range_list(n0))
        sy = bigop[N.Nat, A](cs_a.add, cs_a.zero, ty_shift, range_list(n0))
        top_t = _bterm(cs_a, x0, y0, N.succ(n0), N.succ(n0))
        bot_t = _bterm(cs_a, x0, y0, N.succ(n0), N.zero)
        mid_eq = ctx.trans(
            ctx.symm(ctx.spec(b_op, tx_fn, ty_shift, range_list(n0))),
            ctx.mp(
                ctx.spec(
                    ctx.thm(bigop_congr, sorts={A: N.Nat, B: A}),
                    cs_a.add,
                    cs_a.zero,
                    Lam(
                        k,
                        _app2(
                            cs_a.add,
                            _app2(cs_a.mul, x0, _bterm(cs_a, x0, y0, n0, k)),
                            _app2(cs_a.mul, y0, _bterm(cs_a, x0, y0, n0, N.succ(k))),
                        ),
                    ),
                    Lam(k, _bterm(cs_a, x0, y0, N.succ(n0), N.succ(k))),
                    range_list(n0),
                ),
                mid_congr,
            ),
        )
        # Rearrange (sx + top_t) + (bot_t + sy) = (bot_t + (sx + sy)) + top_t
        rearr = ctx.have(
            Eq(
                _app2(cs_a.add, _app2(cs_a.add, sx, top_t), _app2(cs_a.add, bot_t, sy)),
                _app2(cs_a.add, _app2(cs_a.add, bot_t, _app2(cs_a.add, sx, sy)), top_t),
            )
        )
        with ctx.focus():
            ctx.ring(using=h_cs)

        # Assemble full chain
        rhs_fold = ctx.trans(
            ctx.congr(ctx.symm(ctx.spec(b_shift, t_sn, n0)), (c, _app2(cs_a.add, c, top_t))),
            ctx.symm(ctx.spec(b_succ, t_sn, N.succ(n0))),
        )
        ctx.exact(
            chain(
                ctx,
                lhs_split,
                ctx.congr(
                    x_part,
                    (
                        c,
                        _app2(
                            cs_a.add,
                            c,
                            _app2(
                                cs_a.mul,
                                y0,
                                bigop[N.Nat, A](cs_a.add, cs_a.zero, t_n, range_list(N.succ(n0))),
                            ),
                        ),
                    ),
                ),
                ctx.congr(
                    y_part,
                    (
                        c,
                        _app2(
                            cs_a.add,
                            _app2(cs_a.add, sx, _app2(cs_a.mul, x0, _bterm(cs_a, x0, y0, n0, n0))),
                            c,
                        ),
                    ),
                ),
                ctx.congr(
                    top_eq,
                    (
                        c,
                        _app2(
                            cs_a.add,
                            _app2(cs_a.add, sx, c),
                            _app2(
                                cs_a.add, _app2(cs_a.mul, y0, _bterm(cs_a, x0, y0, n0, N.zero)), sy
                            ),
                        ),
                    ),
                ),
                ctx.congr(
                    bot_eq, (c, _app2(cs_a.add, _app2(cs_a.add, sx, top_t), _app2(cs_a.add, c, sy)))
                ),
                rearr,
                ctx.congr(mid_eq, (c, _app2(cs_a.add, _app2(cs_a.add, bot_t, c), top_t))),
                rhs_fold,
            )
        )
