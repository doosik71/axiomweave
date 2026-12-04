"""Univariate polynomials over commutative rings (`alg.poly`, M20).

Represents univariate polynomials over a carrier `A` as coefficient functions
`Poly(A) := Fun(Nat, A)` with finite support `is_poly(zero, p) := ∃n. ∀k. n ≤ k → p(k) = zero`.
Two polynomials are equal iff their coefficients agree at every degree (`hol.funext`).

Provides:
- Zero-polynomial degree convention `is_nat_deg(zero, p, d)` (`deg(0) = 0`) alongside
  the non-zero degree relation `has_deg(zero, p, d)`.
- Polynomial operations: `poly_zero`, `poly_C`, `poly_one`, `poly_X`, `poly_add`,
  `poly_neg`, `poly_smul`, `poly_shift` (`X · p`), `poly_mul` (Cauchy convolution via
  `data.fin_bigop`), `poly_eval_upto`, `poly_comp_upto`, `poly_deriv` (formal derivative).
- Commutative ring laws (`poly_is_comm_ring`), finite-support subring closure
  (`is_poly_subring`), support-independent evaluation & evaluation homomorphism
  (`eval_upto_stable`, `poly_eval_exists`), composition evaluation (`poly_comp_eval`),
  and formal derivative laws including the Leibniz product rule (`poly_deriv_mul`).
"""

from axiomweave import (
    And,
    Eq,
    Exists,
    ForAll,
    Fun,
    Lam,
    Not,
    Or,
    Prop,
    SortParam,
    Term,
    Theory,
    Var,
)
from axiomweave.core.expressions import Sort
from axiomweave.language.inductive import make_nat_rec
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.algebra import binomial as BN
from axiomweave.lib.algebra import quotient as Q
from axiomweave.lib.algebra import ring as RG
from axiomweave.lib.algebra.structures import (
    CommMonoid,
    CommRing,
    is_comm_ring,
)
from axiomweave.lib.arithmetic import modular as M
from axiomweave.lib.arithmetic import order as NO
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.data.bigop import bigop, bigop_congr, bigop_const_id, bigop_op
from axiomweave.lib.data.fin_bigop import (
    bigop_range_succ,
    bigop_range_succ_shift,
    bigop_range_zero,
    bigop_swap,
    mem_range_iff,
    range_list,
)
from axiomweave.lib.data.list import mem
from axiomweave.lib.hol.choice import choice, unique_choice
from axiomweave.lib.hol.hol import funext, hol
from axiomweave.lib.logic.classical import P as EM_P
from axiomweave.lib.logic.classical import classical, em
from axiomweave.lib.numbers.quotient import chain

poly = Theory(
    "alg.poly",
    imports=[BN.binomial, Q.quotient, hol, choice, classical],
)

A = SortParam("A")
Nat = N.Nat
one_n = N.succ(N.zero)


def Poly(carrier: Sort) -> Sort:
    """Sort of univariate polynomial coefficient functions `Nat → carrier`."""
    return Fun(Nat, carrier)


PA = Poly(A)
R = CommRing.over(A)

a, b, c, x, y = (Var(name, A) for name in ("a", "b", "c", "x", "y"))
p, q, r = (Var(name, PA) for name in ("p", "q", "r"))
d, d1, d2, i, j, k, m, n, t = (
    Var(name, Nat) for name in ("d", "d1", "d2", "i", "j", "k", "m", "n", "t")
)
f_n = Var("f_n", Fun(Nat, A))

_nat_rec, _nat_rec_zero, _nat_rec_succ = make_nat_rec(Nat, N.zero, N.succ)


def _app(fn: Term, arg: Term) -> Term:
    res = fn(arg)
    assert isinstance(res, Term)
    return res


def _app2(fn: Term, arg1: Term, arg2: Term) -> Term:
    res = fn(arg1, arg2)
    assert isinstance(res, Term)
    return res


def _ne(u: Term, v: Term) -> Prop:
    return Not(Eq(u, v))


def _spec(
    ctx: ProofContext, decl: object, *terms: Term, sorts: dict[str, Sort] | None = None
) -> Fact:
    thm = ctx.thm(decl, sorts=sorts) if sorts is not None else ctx.thm(decl)
    return ctx.spec(thm, *terms) if terms else thm


def _nat_rec_a(carrier: Sort, base: Term, step: Term, arg: Term) -> Term:
    """`nat_rec[carrier](base, step, arg)`."""
    rec = _nat_rec[carrier](base, step, arg)
    assert isinstance(rec, Term)
    return rec


def _ite_nat(carrier: Sort, cond: Term, then_t: Term, else_t: Term) -> Term:
    """Branch on `cond : Nat`: `else_t` if `cond = 0`, `then_t` if `cond = S(_)`."""
    _m, _ih = Var("_im", Nat), Var("_iih", carrier)
    return _nat_rec_a(carrier, else_t, Lam([_m, _ih], then_t), cond)


def _le_b(u: Term, v: Term) -> Term:
    """Boolean-as-Nat indicator for `u ≤ v`: `1` iff `u ≤ v`, `0` otherwise."""
    return M.eqb(M.sub(u, v), N.zero)


def _add_cm(ctx: ProofContext, hr: Fact) -> Fact:
    """Extract additive `CommMonoid` from `is_comm_ring` (`hr`)."""
    add_cg = ctx.and_left(ctx.and_left(hr))
    add_mon = ctx.and_left(ctx.and_left(ctx.and_left(add_cg)))
    add_comm = ctx.and_right(add_cg)
    return ctx.and_intro(add_mon, add_comm)


def _comm_semiring_of(ctx: ProofContext, s: CommRing, hr: Fact) -> Fact:
    """Build `is_comm_semiring` from `is_comm_ring` (`hr`)."""
    add_cm = _add_cm(ctx, hr)
    mul_cm = ctx.and_right(ctx.and_left(hr))
    distrib = ctx.and_right(hr)
    zmul = ctx.have(ForAll(a, Eq(s.mul(s.zero, a), s.zero)))
    with ctx.focus():
        ctx.intro()
        ctx.ring(using=hr)
    return ctx.and_intro(ctx.and_intro(ctx.and_intro(add_cm, mul_cm), distrib), zmul)


def _funext_poly(ctx: ProofContext, carrier: Sort, p1: Term, p2: Term) -> Term:
    """Apply `funext` to a goal `Eq(p1, p2)` on `Poly(carrier)` and intro `k0 : Nat`."""
    ctx.apply(_spec(ctx, funext, p1, p2, sorts={"A": Nat, "B": carrier}))
    return ctx.intro()


# --- polynomial definitions ------------------------------------------------------------


def poly_zero(zero_t: Term) -> Term:
    """Zero polynomial `λk. 0`."""
    kk = Var("_pk", Nat)
    return Lam(kk, zero_t)


def poly_C(zero_t: Term, c_t: Term) -> Term:
    """Constant polynomial `C(c)`: `c` at degree 0 and `0` for `k ≥ 1`."""
    carrier = zero_t.sort
    kk, mm, ih = Var("_pk", Nat), Var("_pm", Nat), Var("_pih", carrier)
    return Lam(kk, _nat_rec_a(carrier, c_t, Lam([mm, ih], zero_t), kk))


def poly_one(zero_t: Term, one_t: Term) -> Term:
    """Unit polynomial `1 = C(1)`."""
    return poly_C(zero_t, one_t)


def poly_X(zero_t: Term, one_t: Term) -> Term:
    """Indeterminate polynomial `X`: `1` at degree 1 and `0` elsewhere."""
    carrier = zero_t.sort
    kk, mm, nn = Var("_pk", Nat), Var("_pm", Nat), Var("_pn", Nat)
    ih1, ih2 = Var("_pih1", carrier), Var("_pih2", carrier)
    inner = _nat_rec_a(carrier, one_t, Lam([nn, ih2], zero_t), mm)
    return Lam(kk, _nat_rec_a(carrier, zero_t, Lam([mm, ih1], inner), kk))


def poly_add(add_t: Term, p_t: Term, q_t: Term) -> Term:
    """Pointwise polynomial addition `(p + q)(k) = p(k) + q(k)`."""
    kk = Var("_pk", Nat)
    return Lam(kk, _app2(add_t, _app(p_t, kk), _app(q_t, kk)))


def poly_neg(neg_t: Term, p_t: Term) -> Term:
    """Pointwise polynomial negation `(-p)(k) = -(p(k))`."""
    kk = Var("_pk", Nat)
    return Lam(kk, _app(neg_t, _app(p_t, kk)))


def poly_smul(mul_t: Term, c_t: Term, p_t: Term) -> Term:
    """Scalar multiplication `(c · p)(k) = c · p(k)`."""
    kk = Var("_pk", Nat)
    return Lam(kk, _app2(mul_t, c_t, _app(p_t, kk)))


def poly_shift(zero_t: Term, p_t: Term) -> Term:
    """Shift `X · p`: `0` at degree 0 and `p(m)` at degree `S(m)`."""
    carrier = zero_t.sort
    kk, mm, ih = Var("_pk", Nat), Var("_pm", Nat), Var("_pih", carrier)
    return Lam(kk, _nat_rec_a(carrier, zero_t, Lam([mm, ih], _app(p_t, mm)), kk))


def poly_tail(p_t: Term) -> Term:
    """Coefficient tail `λk. p(S(k))`."""
    kk = Var("_pk", Nat)
    return Lam(kk, _app(p_t, N.succ(kk)))


def poly_mul(add_t: Term, mul_t: Term, zero_t: Term, p_t: Term, q_t: Term) -> Term:
    """Cauchy convolution `(p · q)(k) = Σ_{i ∈ range(k+1)} p(i) · q(k - i)`."""
    carrier = zero_t.sort
    kk, ii = Var("_pk", Nat), Var("_pi", Nat)
    body = Lam(ii, _app2(mul_t, _app(p_t, ii), _app(q_t, M.sub(kk, ii))))
    return Lam(
        kk,
        bigop[Nat, carrier](add_t, zero_t, body, range_list(N.succ(kk))),
    )


def poly_eval_upto(
    add_t: Term,
    mul_t: Term,
    zero_t: Term,
    one_t: Term,
    p_t: Term,
    x_t: Term,
    n_t: Term,
) -> Term:
    """Evaluate `p` at `x` up to support bound `n`: `Σ_{i ∈ range(n)} p(i) · x^i`."""
    carrier = zero_t.sort
    ii = Var("_ei", Nat)
    body = Lam(ii, _app2(mul_t, _app(p_t, ii), BN.cpow[carrier](mul_t, one_t, x_t, ii)))
    return bigop[Nat, carrier](add_t, zero_t, body, range_list(n_t))


def poly_comp_upto(
    add_t: Term,
    mul_t: Term,
    zero_t: Term,
    one_t: Term,
    p_t: Term,
    q_t: Term,
    n_t: Term,
) -> Term:
    """Compose `p(q)` up to support bound `n`: `Σ_{i ∈ range(n)} p(i) · q^i`."""
    carrier = zero_t.sort
    p_sort = Poly(carrier)
    p1, p2 = Var("_rp1", p_sort), Var("_rp2", p_sort)
    padd_fn = Lam([p1, p2], poly_add(add_t, p1, p2))
    pmul_fn = Lam([p1, p2], poly_mul(add_t, mul_t, zero_t, p1, p2))
    pz = poly_zero(zero_t)
    po = poly_one(zero_t, one_t)
    ii = Var("_ci", Nat)
    body = Lam(
        ii,
        poly_smul(mul_t, _app(p_t, ii), BN.cpow[p_sort](pmul_fn, po, q_t, ii)),
    )
    return bigop[Nat, p_sort](padd_fn, pz, body, range_list(n_t))


def poly_deriv(add_t: Term, zero_t: Term, p_t: Term) -> Term:
    """Formal derivative `(p')(k) = (k + 1) · p(k + 1)`."""
    carrier = zero_t.sort
    kk = Var("_dk", Nat)
    return Lam(kk, BN.nsmul[carrier](add_t, zero_t, _app(p_t, N.succ(kk)), N.succ(kk)))


# --- support, degree, and evaluation predicates ----------------------------------------


def has_support(zero_t: Term, p_t: Term, n_t: Term) -> Prop:
    """`∀k : Nat. n ≤ k → p(k) = 0`."""
    kk = Var("_sk", Nat)
    return ForAll(kk, NO.le(n_t, kk) >> Eq(_app(p_t, kk), zero_t))


def is_poly(zero_t: Term, p_t: Term) -> Prop:
    """`∃n : Nat. has_support(zero, p, n)`."""
    nn = Var("_sn", Nat)
    return Exists(nn, has_support(zero_t, p_t, nn))


def has_deg(zero_t: Term, p_t: Term, d_t: Term) -> Prop:
    """`p(d) ≠ 0 ∧ ∀k : Nat. d < k → p(k) = 0`."""
    kk = Var("_dk", Nat)
    return And(_ne(_app(p_t, d_t), zero_t), ForAll(kk, NO.lt(d_t, kk) >> Eq(_app(p_t, kk), zero_t)))


def is_nat_deg(zero_t: Term, p_t: Term, d_t: Term) -> Prop:
    """Canonical degree predicate with `deg(0) = 0`."""
    return Or(And(Eq(p_t, poly_zero(zero_t)), Eq(d_t, N.zero)), has_deg(zero_t, p_t, d_t))


def evals_to(
    add_t: Term,
    mul_t: Term,
    zero_t: Term,
    one_t: Term,
    p_t: Term,
    x_t: Term,
    v_t: Term,
) -> Prop:
    """`∃n. has_support(0, p, n) ∧ v = poly_eval_upto(p, x, n)`."""
    nn = Var("_en", Nat)
    return Exists(
        nn,
        And(
            has_support(zero_t, p_t, nn),
            Eq(v_t, poly_eval_upto(add_t, mul_t, zero_t, one_t, p_t, x_t, nn)),
        ),
    )


def is_root(
    add_t: Term,
    mul_t: Term,
    zero_t: Term,
    one_t: Term,
    p_t: Term,
    x_t: Term,
) -> Prop:
    """`x` is a root of `p`: `evals_to(p, x, 0)`."""
    return evals_to(add_t, mul_t, zero_t, one_t, p_t, x_t, zero_t)


def poly_ring_ops(s: CommRing) -> tuple[Term, Term, Term, Term, Term]:
    """`(p_add, p_mul, p_zero, p_one, p_neg)` as `Term`s over `Poly(s.carrier)`."""
    p_sort = Poly(s.carrier)
    p1, p2 = Var("_rp1", p_sort), Var("_rp2", p_sort)
    return (
        Lam([p1, p2], poly_add(s.add, p1, p2)),
        Lam([p1, p2], poly_mul(s.add, s.mul, s.zero, p1, p2)),
        poly_zero(s.zero),
        poly_one(s.zero, s.one),
        Lam(p1, poly_neg(s.neg, p1)),
    )


# --- arithmetic & bigop range helpers --------------------------------------------------


@poly.theorem
def bigop_eq_id() -> Prop:
    """If `f(x) = id` for all `x ∈ xs`, then `bigop(op, id, f, xs) = id`."""
    from axiomweave.lib.algebra.structures import Monoid
    from axiomweave.lib.data.list import List

    mon = Monoid.over(A)
    xs_v = Var("xs_n", List(Nat))
    return mon.forall(
        ForAll(
            [f_n, xs_v],
            ForAll(k, mem[Nat](k, xs_v) >> Eq(_app(f_n, k), mon.one))
            >> Eq(bigop[Nat, A](mon.mul, mon.one, f_n, xs_v), mon.one),
        )
    )


@poly.proof(bigop_eq_id)
def _prove_bigop_eq_id(ctx: ProofContext) -> None:
    op0, id0 = ctx.intro(), ctx.intro()
    hmon = ctx.intro()
    f0, xs0 = ctx.intro(), ctx.intro()
    hall = ctx.intro()
    zfn = Lam(Var("_zx", Nat), id0)
    h1 = ctx.mp(
        _spec(ctx, bigop_congr, op0, id0, f0, zfn, xs0, sorts={"A": Nat, "B": A}),
        hall,
    )
    h2 = ctx.spec(
        ctx.mp(_spec(ctx, bigop_const_id, op0, id0, sorts={"A": Nat, "B": A}), hmon),
        xs0,
    )
    ctx.exact(ctx.trans(h1, h2))


def _bigop_zero_step(
    ctx: ProofContext, op0: Term, id0: Term, hmon: Fact, f_t: Term, xs_t: Term
) -> None:
    """Reduce goal `bigop[Nat, A](op0, id0, f_t, xs_t) = id0` to `∀x. mem(x, xs_t) → f_t(x) = id0`."""
    ctx.apply(ctx.spec(ctx.mp(_spec(ctx, bigop_eq_id, op0, id0, sorts={"A": A}), hmon), f_t, xs_t))


@poly.theorem
def bigop_range_add() -> Prop:
    """`Σ_{i ∈ range(m + n)} f(i) = Σ_{i ∈ range(m)} f(i) + Σ_{t ∈ range(n)} f(m + t)`."""
    cm = CommMonoid.over(A)
    return cm.forall(
        ForAll(
            [m, n, f_n],
            Eq(
                bigop[Nat, A](cm.mul, cm.one, f_n, range_list(N.add(m, n))),
                cm.mul(
                    bigop[Nat, A](cm.mul, cm.one, f_n, range_list(m)),
                    bigop[Nat, A](cm.mul, cm.one, Lam(t, _app(f_n, N.add(m, t))), range_list(n)),
                ),
            ),
        )
    )


@poly.proof(bigop_range_add)
def _prove_bigop_range_add(ctx: ProofContext) -> None:
    op0, id0 = ctx.intro(), ctx.intro()
    hcm = ctx.intro()
    hmon = ctx.and_left(hcm)
    hassoc = ctx.and_left(ctx.and_left(hmon))
    hrid = ctx.and_right(hmon)
    b_succ = ctx.mp(_spec(ctx, bigop_range_succ, op0, id0, sorts={"C": A}), hmon)
    m0 = ctx.intro()
    ctx.induction()
    with ctx.focus():  # n = 0
        f0 = ctx.intro()
        ctx.rewrite(_spec(ctx, N.add_zero, m0))
        ctx.rewrite(
            _spec(
                ctx,
                bigop_range_zero,
                op0,
                id0,
                Lam(t, _app(f0, N.add(m0, t))),
                sorts={"C": A},
            )
        )
        ctx.exact(ctx.symm(ctx.spec(hrid, bigop[Nat, A](op0, id0, f0, range_list(m0)))))
    with ctx.focus():  # n = S(n0)
        n0 = ctx.intro()
        ih = ctx.intro()
        f0 = ctx.intro()
        g0 = Lam(t, _app(f0, N.add(m0, t)))
        ctx.rewrite(_spec(ctx, N.add_succ, m0, n0))
        ctx.rewrite(ctx.spec(b_succ, f0, N.add(m0, n0)))
        ctx.rewrite(ctx.spec(ih, f0))
        ctx.rewrite(ctx.spec(b_succ, g0, n0))
        ctx.exact(
            ctx.spec(
                hassoc,
                bigop[Nat, A](op0, id0, f0, range_list(m0)),
                bigop[Nat, A](op0, id0, g0, range_list(n0)),
                _app(f0, N.add(m0, n0)),
            )
        )


@poly.theorem
def bigop_range_pad_zero() -> Prop:
    """If `m ≤ n` and `f(k) = id` for all `k ≥ m`, then `Σ_{range(n)} f = Σ_{range(m)} f`."""
    cm = CommMonoid.over(A)
    return cm.forall(
        ForAll(
            [m, n, f_n],
            NO.le(m, n)
            >> (
                ForAll(k, NO.le(m, k) >> Eq(_app(f_n, k), cm.one))
                >> Eq(
                    bigop[Nat, A](cm.mul, cm.one, f_n, range_list(n)),
                    bigop[Nat, A](cm.mul, cm.one, f_n, range_list(m)),
                )
            ),
        )
    )


@poly.proof(bigop_range_pad_zero)
def _prove_bigop_range_pad_zero(ctx: ProofContext) -> None:
    op0, id0 = ctx.intro(), ctx.intro()
    hcm = ctx.intro()
    hmon = ctx.and_left(hcm)
    hrid = ctx.and_right(hmon)
    m0, _n0, f0 = ctx.intro(), ctx.intro(), ctx.intro()
    hle, hz = ctx.intro(), ctx.intro()
    d0, hd = ctx.obtain(hle)  # m0 + d0 = n0
    ctx.rewrite(hd, reverse=True)
    ctx.rewrite(
        ctx.spec(
            ctx.mp(_spec(ctx, bigop_range_add, op0, id0, sorts={"A": A}), hcm),
            m0,
            d0,
            f0,
        )
    )
    g0 = Lam(t, _app(f0, N.add(m0, t)))
    # Prove bigop(g0, range(d0)) = id0
    hzero = ctx.have(Eq(bigop[Nat, A](op0, id0, g0, range_list(d0)), id0))
    with ctx.focus():
        _bigop_zero_step(ctx, op0, id0, hmon, g0, range_list(d0))
        t0 = ctx.intro()
        ctx.intro()
        hmt = ctx.have(NO.le(m0, N.add(m0, t0)))
        with ctx.focus():
            ctx.exists(t0)
            ctx.rfl()
        ctx.exact(ctx.mp(ctx.spec(hz, N.add(m0, t0)), hmt))
    ctx.rewrite(hzero)
    ctx.exact(ctx.spec(hrid, bigop[Nat, A](op0, id0, f0, range_list(m0))))


@poly.theorem
def bigop_range_reverse() -> Prop:
    """`Σ_{i ∈ range(k+1)} f(i) = Σ_{i ∈ range(k+1)} f(k - i)`."""
    cm = CommMonoid.over(A)
    return cm.forall(
        ForAll(
            [k, f_n],
            Eq(
                bigop[Nat, A](cm.mul, cm.one, f_n, range_list(N.succ(k))),
                bigop[Nat, A](
                    cm.mul, cm.one, Lam(i, _app(f_n, M.sub(k, i))), range_list(N.succ(k))
                ),
            ),
        )
    )


@poly.proof(bigop_range_reverse)
def _prove_bigop_range_reverse(ctx: ProofContext) -> None:
    op0, id0 = ctx.intro(), ctx.intro()
    hcm = ctx.intro()
    hmon = ctx.and_left(hcm)
    hcomm = ctx.and_right(hcm)
    b_succ = ctx.mp(_spec(ctx, bigop_range_succ, op0, id0, sorts={"C": A}), hmon)
    b_shift = ctx.mp(_spec(ctx, bigop_range_succ_shift, op0, id0, sorts={"C": A}), hmon)
    ctx.induction()
    with ctx.focus():  # k = 0
        f0 = ctx.intro()
        ctx.rewrite(ctx.spec(b_succ, f0, N.zero))
        ctx.rewrite(ctx.spec(b_succ, Lam(i, _app(f0, M.sub(N.zero, i))), N.zero))
        ctx.rewrite(_spec(ctx, bigop_range_zero, op0, id0, f0, sorts={"C": A}))
        ctx.rewrite(
            _spec(
                ctx, bigop_range_zero, op0, id0, Lam(i, _app(f0, M.sub(N.zero, i))), sorts={"C": A}
            )
        )
        ctx.rewrite(_spec(ctx, M.sub_zero, N.zero))
        ctx.rfl()
    with ctx.focus():  # k = S(k0)
        k0 = ctx.intro()
        ih = ctx.intro()
        f0 = ctx.intro()
        ctx.rewrite(ctx.spec(b_succ, f0, N.succ(k0)))
        ctx.rewrite(ctx.spec(ih, f0))
        ctx.rewrite(
            ctx.spec(
                hcomm,
                bigop[Nat, A](op0, id0, Lam(i, _app(f0, M.sub(k0, i))), range_list(N.succ(k0))),
                _app(f0, N.succ(k0)),
            )
        )
        # RHS via bigop_range_succ_shift
        g0 = Lam(i, _app(f0, M.sub(N.succ(k0), i)))
        ctx.rewrite(ctx.spec(b_shift, g0, N.succ(k0)))
        ctx.rewrite(_spec(ctx, M.sub_zero, N.succ(k0)))
        # Inner sum: S(k0) - S(i) = k0 - i
        hcongr = ctx.have(
            Eq(
                bigop[Nat, A](op0, id0, Lam(i, _app(f0, M.sub(k0, i))), range_list(N.succ(k0))),
                bigop[Nat, A](
                    op0,
                    id0,
                    Lam(j, _app(f0, M.sub(N.succ(k0), N.succ(j)))),
                    range_list(N.succ(k0)),
                ),
            )
        )
        with ctx.focus():
            ctx.apply(
                _spec(
                    ctx,
                    bigop_congr,
                    op0,
                    id0,
                    Lam(i, _app(f0, M.sub(k0, i))),
                    Lam(j, _app(f0, M.sub(N.succ(k0), N.succ(j)))),
                    range_list(N.succ(k0)),
                    sorts={"A": Nat, "B": A},
                )
            )
            j0 = ctx.intro()
            ctx.intro()
            ctx.rewrite(_spec(ctx, M.succ_sub_succ, k0, j0))
            ctx.rfl()
        ctx.rewrite(hcongr)
        ctx.rfl()


@poly.theorem
def sub_add_right() -> Prop:
    """`i ≤ j → j ≤ k → (k - i) - (j - i) = k - j`."""
    return ForAll(
        [i, j, k],
        NO.le(i, j) >> (NO.le(j, k) >> Eq(M.sub(M.sub(k, i), M.sub(j, i)), M.sub(k, j))),
    )


@poly.proof(sub_add_right)
def _prove_sub_add_right(ctx: ProofContext) -> None:
    i0, j0, _k0 = ctx.intro(), ctx.intro(), ctx.intro()
    hij, hjk = ctx.intro(), ctx.intro()
    a0, ha = ctx.obtain(hij)
    b0, hb = ctx.obtain(hjk)
    hk = chain(
        ctx,
        ctx.symm(hb),
        ctx.congr(ctx.symm(ha), (Var("_x", Nat), N.add(Var("_x", Nat), b0))),
        _spec(ctx, N.add_assoc, i0, a0, b0),
    )
    hki = ctx.trans(
        ctx.congr(hk, (Var("_x", Nat), M.sub(Var("_x", Nat), i0))),
        _spec(ctx, M.add_sub_cancel_left, N.add(a0, b0), i0),
    )
    hji = ctx.trans(
        ctx.congr(ctx.symm(ha), (Var("_x", Nat), M.sub(Var("_x", Nat), i0))),
        _spec(ctx, M.add_sub_cancel_left, a0, i0),
    )
    hkj = ctx.trans(
        ctx.congr(ctx.symm(hb), (Var("_x", Nat), M.sub(Var("_x", Nat), j0))),
        _spec(ctx, M.add_sub_cancel_left, b0, j0),
    )
    ctx.rewrite(hki)
    ctx.rewrite(hji)
    ctx.rewrite(hkj)
    ctx.exact(_spec(ctx, M.add_sub_cancel_left, b0, a0))


@poly.theorem
def ite_nat_le_true() -> Prop:
    """`i ≤ j → ite_nat(le_b(i, j), a, b) = a`."""
    return ForAll([i, j, a, b], NO.le(i, j) >> Eq(_ite_nat(A, _le_b(i, j), a, b), a))


@poly.proof(ite_nat_le_true)
def _prove_ite_nat_le_true(ctx: ProofContext) -> None:
    i0, j0, a0, b0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hle = ctx.intro()
    hsub = ctx.mp(_spec(ctx, M.sub_eq_zero_of_le, i0, j0), hle)
    heqb = ctx.mp(_spec(ctx, M.eqb_of_eq, M.sub(i0, j0), N.zero), hsub)
    ctx.rewrite(heqb)
    _m, _ih = Var("_im", Nat), Var("_iih", A)
    ctx.exact(_spec(ctx, _nat_rec_succ, b0, Lam([_m, _ih], a0), N.zero, sorts={"R": A}))


@poly.theorem
def ite_nat_le_false() -> Prop:
    """`j < i → ite_nat(le_b(i, j), a, b) = b`."""
    return ForAll([i, j, a, b], NO.lt(j, i) >> Eq(_ite_nat(A, _le_b(i, j), a, b), b))


@poly.proof(ite_nat_le_false)
def _prove_ite_nat_le_false(ctx: ProofContext) -> None:
    i0, j0, a0, b0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hlt = ctx.intro()
    hne = ctx.have(_ne(M.sub(i0, j0), N.zero))
    with ctx.focus():
        hz = ctx.intro()
        hile = ctx.mp(_spec(ctx, M.le_of_sub_eq_zero, i0, j0), hz)
        # S(j0) ≤ i0 ≤ j0 → S(j0) ≤ j0 → j0 < j0
        hbad = ctx.mp(ctx.mp(_spec(ctx, NO.le_trans, N.succ(j0), i0, j0), hlt), hile)
        ctx.exact(ctx.mp(_spec(ctx, NO.lt_irrefl, j0), hbad))
    heqb = ctx.mp(_spec(ctx, M.eqb_of_ne, M.sub(i0, j0), N.zero), hne)
    ctx.rewrite(heqb)
    _m, _ih = Var("_im", Nat), Var("_iih", A)
    ctx.exact(_spec(ctx, _nat_rec_zero, b0, Lam([_m, _ih], a0), sorts={"R": A}))


# --- polynomial ring laws --------------------------------------------------------------


@poly.theorem
def poly_mul_comm() -> Prop:
    """`p · q = q · p`."""
    return R.forall(
        ForAll(
            [p, q],
            Eq(
                poly_mul(R.add, R.mul, R.zero, p, q),
                poly_mul(R.add, R.mul, R.zero, q, p),
            ),
        )
    )


@poly.proof(poly_mul_comm)
def _prove_poly_mul_comm(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    p0, q0 = ctx.intro(), ctx.intro()
    k0 = _funext_poly(
        ctx,
        A,
        poly_mul(s.add, s.mul, s.zero, p0, q0),
        poly_mul(s.add, s.mul, s.zero, q0, p0),
    )
    hcm = _add_cm(ctx, hr)
    f_l = Lam(i, _app2(s.mul, _app(p0, i), _app(q0, M.sub(k0, i))))
    f_r = Lam(i, _app2(s.mul, _app(q0, i), _app(p0, M.sub(k0, i))))
    hrev = ctx.spec(
        ctx.mp(_spec(ctx, bigop_range_reverse, s.add, s.zero, sorts={"A": A}), hcm),
        k0,
        f_l,
    )
    ctx.rewrite(hrev)
    ctx.apply(
        _spec(
            ctx,
            bigop_congr,
            s.add,
            s.zero,
            Lam(i, _app2(s.mul, _app(p0, M.sub(k0, i)), _app(q0, M.sub(k0, M.sub(k0, i))))),
            f_r,
            range_list(N.succ(k0)),
            sorts={"A": Nat, "B": A},
        )
    )
    i0 = ctx.intro()
    hi_mem = ctx.intro()
    hi_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, N.succ(k0), i0)), hi_mem)
    hi_le = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, i0, k0), hi_lt)
    # k0 - (k0 - i0) = i0
    m0, hm = ctx.obtain(hi_le)
    hsub1 = ctx.trans(
        ctx.congr(ctx.symm(hm), (Var("_x", Nat), M.sub(Var("_x", Nat), i0))),
        _spec(ctx, M.add_sub_cancel_left, m0, i0),
    )
    hsub2 = chain(
        ctx,
        ctx.congr(hsub1, (Var("_x", Nat), M.sub(k0, Var("_x", Nat)))),
        ctx.congr(ctx.symm(hm), (Var("_x", Nat), M.sub(Var("_x", Nat), m0))),
        _spec(ctx, M.add_sub_cancel, i0, m0),
    )
    ctx.rewrite(hsub2)
    ctx.ring(using=hr)


@poly.theorem
def poly_mul_assoc() -> Prop:
    """`(p · q) · r = p · (q · r)`."""
    return R.forall(
        ForAll(
            [p, q, r],
            Eq(
                poly_mul(R.add, R.mul, R.zero, poly_mul(R.add, R.mul, R.zero, p, q), r),
                poly_mul(R.add, R.mul, R.zero, p, poly_mul(R.add, R.mul, R.zero, q, r)),
            ),
        )
    )


@poly.proof(poly_mul_assoc)
def _prove_poly_mul_assoc(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    p0, q0, r0 = ctx.intro(), ctx.intro(), ctx.intro()
    lhs_p = poly_mul(s.add, s.mul, s.zero, poly_mul(s.add, s.mul, s.zero, p0, q0), r0)
    rhs_p = poly_mul(s.add, s.mul, s.zero, p0, poly_mul(s.add, s.mul, s.zero, q0, r0))
    k0 = _funext_poly(ctx, A, lhs_p, rhs_p)

    hcm = _add_cm(ctx, hr)
    hmon = ctx.and_left(hcm)
    hcs = _comm_semiring_of(ctx, s, hr)
    rk = range_list(N.succ(k0))

    # G(j, i) = ite_nat(le_b(i, j), p(i) * q(j - i) * r(k - j), 0)
    def G_term(jv: Term, iv: Term) -> Term:
        return _ite_nat(
            A,
            _le_b(iv, jv),
            _app2(
                s.mul, _app2(s.mul, _app(p0, iv), _app(q0, M.sub(jv, iv))), _app(r0, M.sub(k0, jv))
            ),
            s.zero,
        )

    G_ji = Lam([j, i], G_term(j, i))
    double_ji = bigop[Nat, A](
        s.add,
        s.zero,
        Lam(j, bigop[Nat, A](s.add, s.zero, Lam(i, G_term(j, i)), rk)),
        rk,
    )
    double_ij = bigop[Nat, A](
        s.add,
        s.zero,
        Lam(i, bigop[Nat, A](s.add, s.zero, Lam(j, G_term(j, i)), rk)),
        rk,
    )

    # Step 1: LHS(k0) = double_ji
    hlhs = ctx.have(Eq(_app(lhs_p, k0), double_ji))
    with ctx.focus():
        ctx.apply(
            _spec(
                ctx,
                bigop_congr,
                s.add,
                s.zero,
                Lam(
                    j,
                    _app2(
                        s.mul,
                        bigop[Nat, A](
                            s.add,
                            s.zero,
                            Lam(i, _app2(s.mul, _app(p0, i), _app(q0, M.sub(j, i)))),
                            range_list(N.succ(j)),
                        ),
                        _app(r0, M.sub(k0, j)),
                    ),
                ),
                Lam(j, bigop[Nat, A](s.add, s.zero, Lam(i, G_term(j, i)), rk)),
                rk,
                sorts={"A": Nat, "B": A},
            )
        )
        j0 = ctx.intro()
        hj_mem = ctx.intro()
        hj_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, N.succ(k0), j0)), hj_mem)
        # S(j0) ≤ S(k0)
        hj_le_s = hj_lt
        # Distribute r0(k0 - j0) into inner sum over range(S(j0))
        inner_f = Lam(i, _app2(s.mul, _app(p0, i), _app(q0, M.sub(j0, i))))
        rj = _app(r0, M.sub(k0, j0))
        hdist = chain(
            ctx,
            ctx.ring_eq(
                _app2(s.mul, bigop[Nat, A](s.add, s.zero, inner_f, range_list(N.succ(j0))), rj),
                _app2(s.mul, rj, bigop[Nat, A](s.add, s.zero, inner_f, range_list(N.succ(j0)))),
                using=hr,
            ),
            ctx.spec(
                ctx.mp(
                    _spec(ctx, BN.bigop_mul_left, *s.ops[:4], sorts={"A": A}),
                    hcs,
                ),
                rj,
                inner_f,
                range_list(N.succ(j0)),
            ),
        )
        ctx.rewrite(hdist)
        # Pad from range(S(j0)) to range(S(k0)) via bigop_range_pad_zero
        hpad = ctx.have(
            Eq(
                bigop[Nat, A](s.add, s.zero, Lam(i, G_term(j0, i)), rk),
                bigop[Nat, A](s.add, s.zero, Lam(i, G_term(j0, i)), range_list(N.succ(j0))),
            )
        )
        with ctx.focus():
            ctx.apply(
                ctx.mp(
                    ctx.spec(
                        ctx.mp(
                            _spec(ctx, bigop_range_pad_zero, s.add, s.zero, sorts={"A": A}),
                            hcm,
                        ),
                        N.succ(j0),
                        N.succ(k0),
                        Lam(i, G_term(j0, i)),
                    ),
                    hj_le_s,
                )
            )
            i0 = ctx.intro()
            hi_ge = ctx.intro()  # S(j0) ≤ i0 = j0 < i0
            ctx.exact(
                ctx.mp(
                    _spec(
                        ctx,
                        ite_nat_le_false,
                        i0,
                        j0,
                        _app2(s.mul, _app2(s.mul, _app(p0, i0), _app(q0, M.sub(j0, i0))), rj),
                        s.zero,
                        sorts={"A": A},
                    ),
                    hi_ge,
                )
            )
        ctx.rewrite(hpad)
        ctx.apply(
            _spec(
                ctx,
                bigop_congr,
                s.add,
                s.zero,
                Lam(i, _app2(s.mul, rj, _app2(s.mul, _app(p0, i), _app(q0, M.sub(j0, i))))),
                Lam(i, G_term(j0, i)),
                range_list(N.succ(j0)),
                sorts={"A": Nat, "B": A},
            )
        )
        i0 = ctx.intro()
        hi_mem = ctx.intro()
        hi_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, N.succ(j0), i0)), hi_mem)
        hi_le = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, i0, j0), hi_lt)
        ctx.rewrite(
            ctx.mp(
                _spec(
                    ctx,
                    ite_nat_le_true,
                    i0,
                    j0,
                    _app2(s.mul, _app2(s.mul, _app(p0, i0), _app(q0, M.sub(j0, i0))), rj),
                    s.zero,
                    sorts={"A": A},
                ),
                hi_le,
            )
        )
        ctx.ring(using=hr)

    # Step 2: double_ji = double_ij by bigop_swap
    hswap = ctx.spec(
        ctx.mp(
            _spec(ctx, bigop_swap, s.add, s.zero, sorts={"A": Nat, "B": Nat, "C": A}),
            hcm,
        ),
        G_ji,
        rk,
        rk,
    )

    # Step 3: double_ij = RHS(k0)
    hrhs = ctx.have(Eq(double_ij, _app(rhs_p, k0)))
    with ctx.focus():
        ctx.apply(
            _spec(
                ctx,
                bigop_congr,
                s.add,
                s.zero,
                Lam(i, bigop[Nat, A](s.add, s.zero, Lam(j, G_term(j, i)), rk)),
                Lam(
                    i,
                    _app2(
                        s.mul,
                        _app(p0, i),
                        bigop[Nat, A](
                            s.add,
                            s.zero,
                            Lam(t, _app2(s.mul, _app(q0, t), _app(r0, M.sub(M.sub(k0, i), t)))),
                            range_list(N.succ(M.sub(k0, i))),
                        ),
                    ),
                ),
                rk,
                sorts={"A": Nat, "B": A},
            )
        )
        i0 = ctx.intro()
        hi_mem = ctx.intro()
        hi_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, N.succ(k0), i0)), hi_mem)
        hi_le = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, i0, k0), hi_lt)
        # i0 + S(k0 - i0) = S(k0)
        hsplit_n = chain(
            ctx,
            _spec(ctx, N.add_succ, i0, M.sub(k0, i0)),
            ctx.congr(
                ctx.trans(
                    _spec(ctx, N.add_comm, i0, M.sub(k0, i0)),
                    ctx.mp(_spec(ctx, M.sub_add_cancel, i0, k0), hi_le),
                ),
                (Var("_x", Nat), N.succ(Var("_x", Nat))),
            ),
        )
        ctx.rewrite(hsplit_n, reverse=True)
        ctx.rewrite(
            ctx.spec(
                ctx.mp(_spec(ctx, bigop_range_add, s.add, s.zero, sorts={"A": A}), hcm),
                i0,
                N.succ(M.sub(k0, i0)),
                Lam(j, G_term(j, i0)),
            )
        )
        # First part (j < i0) is 0
        hfirst = ctx.have(
            Eq(
                bigop[Nat, A](s.add, s.zero, Lam(j, G_term(j, i0)), range_list(i0)),
                s.zero,
            )
        )
        with ctx.focus():
            _bigop_zero_step(ctx, s.add, s.zero, hmon, Lam(j, G_term(j, i0)), range_list(i0))
            j0 = ctx.intro()
            hj_mem = ctx.intro()
            hj_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, i0, j0)), hj_mem)
            ctx.exact(
                ctx.mp(
                    _spec(
                        ctx,
                        ite_nat_le_false,
                        i0,
                        j0,
                        _app2(
                            s.mul,
                            _app2(s.mul, _app(p0, i0), _app(q0, M.sub(j0, i0))),
                            _app(r0, M.sub(k0, j0)),
                        ),
                        s.zero,
                        sorts={"A": A},
                    ),
                    hj_lt,
                )
            )
        ctx.rewrite(hfirst)
        hlid = ctx.and_right(ctx.and_left(hmon))
        ctx.rewrite(
            ctx.spec(
                hlid,
                bigop[Nat, A](
                    s.add,
                    s.zero,
                    Lam(t, G_term(N.add(i0, t), i0)),
                    range_list(N.succ(M.sub(k0, i0))),
                ),
            )
        )
        # Distribute p0(i0) into RHS sum
        qr_f = Lam(t, _app2(s.mul, _app(q0, t), _app(r0, M.sub(M.sub(k0, i0), t))))
        ctx.rewrite(
            ctx.spec(
                ctx.mp(_spec(ctx, BN.bigop_mul_left, *s.ops[:4], sorts={"A": A}), hcs),
                _app(p0, i0),
                qr_f,
                range_list(N.succ(M.sub(k0, i0))),
            )
        )
        ctx.apply(
            _spec(
                ctx,
                bigop_congr,
                s.add,
                s.zero,
                Lam(t, G_term(N.add(i0, t), i0)),
                Lam(
                    t,
                    _app2(
                        s.mul,
                        _app(p0, i0),
                        _app2(s.mul, _app(q0, t), _app(r0, M.sub(M.sub(k0, i0), t))),
                    ),
                ),
                range_list(N.succ(M.sub(k0, i0))),
                sorts={"A": Nat, "B": A},
            )
        )
        t0 = ctx.intro()
        ht_mem = ctx.intro()
        ht_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, N.succ(M.sub(k0, i0)), t0)), ht_mem)
        ht_le = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, t0, M.sub(k0, i0)), ht_lt)
        hi_le_it = ctx.have(NO.le(i0, N.add(i0, t0)))
        with ctx.focus():
            ctx.exists(t0)
            ctx.rfl()
        ctx.rewrite(
            ctx.mp(
                _spec(
                    ctx,
                    ite_nat_le_true,
                    i0,
                    N.add(i0, t0),
                    _app2(
                        s.mul,
                        _app2(s.mul, _app(p0, i0), _app(q0, M.sub(N.add(i0, t0), i0))),
                        _app(r0, M.sub(k0, N.add(i0, t0))),
                    ),
                    s.zero,
                    sorts={"A": A},
                ),
                hi_le_it,
            )
        )
        # (i0 + t0) - i0 = t0
        ctx.rewrite(_spec(ctx, M.add_sub_cancel_left, t0, i0))
        # k0 - (i0 + t0) = (k0 - i0) - t0
        # Using sub_add_right(i0, i0 + t0, k0):
        # Need i0 + t0 ≤ k0 from t0 ≤ k0 - i0 and i0 ≤ k0
        hit_le_k = ctx.have(NO.le(N.add(i0, t0), k0))
        with ctx.focus():
            u0, hu = ctx.obtain(ht_le)  # t0 + u0 = k0 - i0
            ctx.exists(u0)
            ctx.exact(
                chain(
                    ctx,
                    _spec(ctx, N.add_assoc, i0, t0, u0),
                    ctx.congr(hu, (Var("_x", Nat), N.add(i0, Var("_x", Nat)))),
                    _spec(ctx, N.add_comm, i0, M.sub(k0, i0)),
                    ctx.mp(_spec(ctx, M.sub_add_cancel, i0, k0), hi_le),
                )
            )
        hsub_k = ctx.mp(
            ctx.mp(_spec(ctx, sub_add_right, i0, N.add(i0, t0), k0), hi_le_it),
            hit_le_k,
        )
        # hsub_k: (k0 - i0) - ((i0 + t0) - i0) = k0 - (i0 + t0)
        hsub_k2 = ctx.trans(
            ctx.symm(hsub_k),
            ctx.congr(
                _spec(ctx, M.add_sub_cancel_left, t0, i0),
                (Var("_x", Nat), M.sub(M.sub(k0, i0), Var("_x", Nat))),
            ),
        )
        ctx.rewrite(hsub_k2)
        ctx.ring(using=hr)

    ctx.exact(chain(ctx, hlhs, hswap, hrhs))


@poly.theorem
def poly_one_mul() -> Prop:
    """`poly_one · p = p`."""
    return R.forall(
        ForAll(
            p,
            Eq(
                poly_mul(R.add, R.mul, R.zero, poly_one(R.zero, R.one), p),
                p,
            ),
        )
    )


@poly.proof(poly_one_mul)
def _prove_poly_one_mul(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    p0 = ctx.intro()
    k0 = _funext_poly(ctx, A, poly_mul(s.add, s.mul, s.zero, poly_one(s.zero, s.one), p0), p0)
    hmon = ctx.and_left(_add_cm(ctx, hr))
    b_shift = ctx.mp(_spec(ctx, bigop_range_succ_shift, s.add, s.zero, sorts={"C": A}), hmon)
    f0 = Lam(i, _app2(s.mul, _app(poly_one(s.zero, s.one), i), _app(p0, M.sub(k0, i))))
    ctx.rewrite(ctx.spec(b_shift, f0, k0))
    _m, _ih = Var("_pm", Nat), Var("_pih", A)
    ctx.rewrite(_spec(ctx, _nat_rec_zero, s.one, Lam([_m, _ih], s.zero), sorts={"R": A}))
    ctx.rewrite(_spec(ctx, M.sub_zero, k0))
    # Tail sum is 0
    htail = ctx.have(
        Eq(
            bigop[Nat, A](s.add, s.zero, Lam(j, _app(f0, N.succ(j))), range_list(k0)),
            s.zero,
        )
    )
    with ctx.focus():
        _bigop_zero_step(ctx, s.add, s.zero, hmon, Lam(j, _app(f0, N.succ(j))), range_list(k0))
        j0 = ctx.intro()
        ctx.intro()
        ctx.rewrite(_spec(ctx, _nat_rec_succ, s.one, Lam([_m, _ih], s.zero), j0, sorts={"R": A}))
        ctx.ring(using=hr)
    ctx.rewrite(htail)
    ctx.ring(using=hr)


@poly.theorem
def poly_mul_add() -> Prop:
    """`p · (q + r) = p · q + p · r`."""
    return R.forall(
        ForAll(
            [p, q, r],
            Eq(
                poly_mul(R.add, R.mul, R.zero, p, poly_add(R.add, q, r)),
                poly_add(
                    R.add,
                    poly_mul(R.add, R.mul, R.zero, p, q),
                    poly_mul(R.add, R.mul, R.zero, p, r),
                ),
            ),
        )
    )


@poly.proof(poly_mul_add)
def _prove_poly_mul_add(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    p0, q0, r0 = ctx.intro(), ctx.intro(), ctx.intro()
    k0 = _funext_poly(
        ctx,
        A,
        poly_mul(s.add, s.mul, s.zero, p0, poly_add(s.add, q0, r0)),
        poly_add(
            s.add,
            poly_mul(s.add, s.mul, s.zero, p0, q0),
            poly_mul(s.add, s.mul, s.zero, p0, r0),
        ),
    )
    hcm = _add_cm(ctx, hr)
    rk = range_list(N.succ(k0))
    f_pq = Lam(i, _app2(s.mul, _app(p0, i), _app(q0, M.sub(k0, i))))
    f_pr = Lam(i, _app2(s.mul, _app(p0, i), _app(r0, M.sub(k0, i))))
    ctx.rewrite(
        ctx.spec(
            ctx.mp(_spec(ctx, bigop_op, s.add, s.zero, sorts={"A": Nat, "B": A}), hcm),
            f_pq,
            f_pr,
            rk,
        ),
        reverse=True,
    )
    ctx.apply(
        _spec(
            ctx,
            bigop_congr,
            s.add,
            s.zero,
            Lam(
                i,
                _app2(
                    s.mul, _app(p0, i), _app2(s.add, _app(q0, M.sub(k0, i)), _app(r0, M.sub(k0, i)))
                ),
            ),
            Lam(i, _app2(s.add, _app(f_pq, i), _app(f_pr, i))),
            rk,
            sorts={"A": Nat, "B": A},
        )
    )
    ctx.intro()
    ctx.intro()
    ctx.ring(using=hr)


@poly.theorem
def poly_is_comm_ring() -> Prop:
    """`Poly(A)` with `(poly_add, poly_mul, poly_zero, poly_one, poly_neg)` is a `CommRing`."""
    return R.forall(is_comm_ring(*poly_ring_ops(R)))


@poly.proof(poly_is_comm_ring)
def _prove_poly_is_comm_ring(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    padd, _pmul, pzero, pone, pneg = poly_ring_ops(s)
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():  # additive comm group
            ctx.split()
            with ctx.focus():  # additive group
                ctx.split()
                with ctx.focus():
                    ctx.split()
                    with ctx.focus():  # additive monoid
                        ctx.split()
                        with ctx.focus():
                            ctx.split()
                            with ctx.focus():  # add_assoc
                                p1, p2, p3 = ctx.intro(), ctx.intro(), ctx.intro()
                                _funext_poly(
                                    ctx,
                                    A,
                                    _app2(padd, _app2(padd, p1, p2), p3),
                                    _app2(padd, p1, _app2(padd, p2, p3)),
                                )
                                ctx.ring(using=hr)
                            with ctx.focus():  # zero_add
                                p1 = ctx.intro()
                                _funext_poly(ctx, A, _app2(padd, pzero, p1), p1)
                                ctx.ring(using=hr)
                        with ctx.focus():  # add_zero
                            p1 = ctx.intro()
                            _funext_poly(ctx, A, _app2(padd, p1, pzero), p1)
                            ctx.ring(using=hr)
                    with ctx.focus():  # neg_add_cancel
                        p1 = ctx.intro()
                        _funext_poly(ctx, A, _app2(padd, _app(pneg, p1), p1), pzero)
                        ctx.ring(using=hr)
                with ctx.focus():  # add_neg_cancel
                    p1 = ctx.intro()
                    _funext_poly(ctx, A, _app2(padd, p1, _app(pneg, p1)), pzero)
                    ctx.ring(using=hr)
            with ctx.focus():  # add_comm
                p1, p2 = ctx.intro(), ctx.intro()
                _funext_poly(ctx, A, _app2(padd, p1, p2), _app2(padd, p2, p1))
                ctx.ring(using=hr)
        with ctx.focus():  # multiplicative comm monoid
            ctx.split()
            with ctx.focus():  # mul monoid
                ctx.split()
                with ctx.focus():
                    ctx.split()
                    with ctx.focus():  # mul_assoc
                        p1, p2, p3 = ctx.intro(), ctx.intro(), ctx.intro()
                        ctx.exact(s.use(ctx, poly_mul_assoc, hr, p1, p2, p3))
                    with ctx.focus():  # one_mul
                        p1 = ctx.intro()
                        ctx.exact(s.use(ctx, poly_one_mul, hr, p1))
                with ctx.focus():  # mul_one
                    p1 = ctx.intro()
                    ctx.exact(
                        ctx.trans(
                            s.use(ctx, poly_mul_comm, hr, p1, pone),
                            s.use(ctx, poly_one_mul, hr, p1),
                        )
                    )
            with ctx.focus():  # mul_comm
                p1, p2 = ctx.intro(), ctx.intro()
                ctx.exact(s.use(ctx, poly_mul_comm, hr, p1, p2))
    with ctx.focus():  # left distrib
        p1, p2, p3 = ctx.intro(), ctx.intro(), ctx.intro()
        ctx.exact(s.use(ctx, poly_mul_add, hr, p1, p2, p3))


@poly.theorem
def poly_mul_X_eq_shift() -> Prop:
    """`poly_X · p = poly_shift(p)`."""
    return R.forall(
        ForAll(
            p,
            Eq(
                poly_mul(R.add, R.mul, R.zero, poly_X(R.zero, R.one), p),
                poly_shift(R.zero, p),
            ),
        )
    )


@poly.proof(poly_mul_X_eq_shift)
def _prove_poly_mul_X_eq_shift(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    p0 = ctx.intro()
    px = poly_X(s.zero, s.one)
    ps = poly_shift(s.zero, p0)
    ctx.apply(
        _spec(ctx, funext, poly_mul(s.add, s.mul, s.zero, px, p0), ps, sorts={"A": Nat, "B": A})
    )
    hmon = ctx.and_left(_add_cm(ctx, hr))
    b_shift = ctx.mp(_spec(ctx, bigop_range_succ_shift, s.add, s.zero, sorts={"C": A}), hmon)
    _m, _n, _ih1, _ih2 = Var("_pm", Nat), Var("_pn", Nat), Var("_pih1", A), Var("_pih2", A)
    inner_x = _nat_rec_a(A, s.one, Lam([_n, _ih2], s.zero), _m)
    step_x = Lam([_m, _ih1], inner_x)
    step_s = Lam([_m, _ih1], _app(p0, _m))

    ctx.induction()
    with ctx.focus():  # k = 0
        f0 = Lam(i, _app2(s.mul, _app(px, i), _app(p0, M.sub(N.zero, i))))
        ctx.rewrite(ctx.spec(b_shift, f0, N.zero))
        ctx.rewrite(
            _spec(ctx, bigop_range_zero, s.add, s.zero, Lam(j, _app(f0, N.succ(j))), sorts={"C": A})
        )
        ctx.rewrite(_spec(ctx, _nat_rec_zero, s.zero, step_x, sorts={"R": A}))
        ctx.rewrite(_spec(ctx, _nat_rec_zero, s.zero, step_s, sorts={"R": A}))
        ctx.ring(using=hr)
    with ctx.focus():  # k = S(k1)
        k1 = ctx.intro()
        ctx.intro()  # ih unused
        f1 = Lam(i, _app2(s.mul, _app(px, i), _app(p0, M.sub(N.succ(k1), i))))
        ctx.rewrite(ctx.spec(b_shift, f1, N.succ(k1)))
        ctx.rewrite(_spec(ctx, _nat_rec_zero, s.zero, step_x, sorts={"R": A}))
        ctx.rewrite(ctx.spec(b_shift, Lam(j, _app(f1, N.succ(j))), k1))
        ctx.rewrite(_spec(ctx, _nat_rec_succ, s.zero, step_x, N.zero, sorts={"R": A}))
        ctx.rewrite(_spec(ctx, _nat_rec_zero, s.one, Lam([_n, _ih2], s.zero), sorts={"R": A}))
        ctx.rewrite(_spec(ctx, M.succ_sub_succ, k1, N.zero))
        ctx.rewrite(_spec(ctx, M.sub_zero, k1))
        ctx.rewrite(_spec(ctx, _nat_rec_succ, s.zero, step_s, k1, sorts={"R": A}))
        # Remaining tail sum (i = S(S(j))) is 0
        htail = ctx.have(
            Eq(
                bigop[Nat, A](
                    s.add,
                    s.zero,
                    Lam(j, _app(f1, N.succ(N.succ(j)))),
                    range_list(k1),
                ),
                s.zero,
            )
        )
        with ctx.focus():
            _bigop_zero_step(
                ctx, s.add, s.zero, hmon, Lam(j, _app(f1, N.succ(N.succ(j)))), range_list(k1)
            )
            j0 = ctx.intro()
            ctx.intro()
            ctx.rewrite(_spec(ctx, _nat_rec_succ, s.zero, step_x, N.succ(j0), sorts={"R": A}))
            ctx.rewrite(
                _spec(ctx, _nat_rec_succ, s.one, Lam([_n, _ih2], s.zero), j0, sorts={"R": A})
            )
            ctx.ring(using=hr)
        ctx.rewrite(htail)
        ctx.ring(using=hr)


@poly.theorem
def poly_C_mul_eq_smul() -> Prop:
    """`poly_C(c) · p = poly_smul(c, p)`."""
    return R.forall(
        ForAll(
            [c, p],
            Eq(
                poly_mul(R.add, R.mul, R.zero, poly_C(R.zero, c), p),
                poly_smul(R.mul, c, p),
            ),
        )
    )


@poly.proof(poly_C_mul_eq_smul)
def _prove_poly_C_mul_eq_smul(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    c0, p0 = ctx.intro(), ctx.intro()
    k0 = _funext_poly(
        ctx, A, poly_mul(s.add, s.mul, s.zero, poly_C(s.zero, c0), p0), poly_smul(s.mul, c0, p0)
    )
    hmon = ctx.and_left(_add_cm(ctx, hr))
    b_shift = ctx.mp(_spec(ctx, bigop_range_succ_shift, s.add, s.zero, sorts={"C": A}), hmon)
    f0 = Lam(i, _app2(s.mul, _app(poly_C(s.zero, c0), i), _app(p0, M.sub(k0, i))))
    ctx.rewrite(ctx.spec(b_shift, f0, k0))
    _m, _ih = Var("_pm", Nat), Var("_pih", A)
    ctx.rewrite(_spec(ctx, _nat_rec_zero, c0, Lam([_m, _ih], s.zero), sorts={"R": A}))
    ctx.rewrite(_spec(ctx, M.sub_zero, k0))
    htail = ctx.have(
        Eq(
            bigop[Nat, A](s.add, s.zero, Lam(j, _app(f0, N.succ(j))), range_list(k0)),
            s.zero,
        )
    )
    with ctx.focus():
        _bigop_zero_step(ctx, s.add, s.zero, hmon, Lam(j, _app(f0, N.succ(j))), range_list(k0))
        j0 = ctx.intro()
        ctx.intro()
        ctx.rewrite(_spec(ctx, _nat_rec_succ, c0, Lam([_m, _ih], s.zero), j0, sorts={"R": A}))
        ctx.ring(using=hr)
    ctx.rewrite(htail)
    ctx.ring(using=hr)


@poly.theorem
def poly_decomp_tail() -> Prop:
    """`p = poly_C(p(0)) + poly_shift(poly_tail(p))`."""
    return R.forall(
        ForAll(
            p,
            Eq(
                p,
                poly_add(R.add, poly_C(R.zero, _app(p, N.zero)), poly_shift(R.zero, poly_tail(p))),
            ),
        )
    )


@poly.proof(poly_decomp_tail)
def _prove_poly_decomp_tail(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    p0 = ctx.intro()
    rhs = poly_add(s.add, poly_C(s.zero, _app(p0, N.zero)), poly_shift(s.zero, poly_tail(p0)))
    ctx.apply(_spec(ctx, funext, p0, rhs, sorts={"A": Nat, "B": A}))
    _m, _ih = Var("_pm", Nat), Var("_pih", A)
    ctx.induction()
    with ctx.focus():  # k = 0
        ctx.rewrite(
            _spec(ctx, _nat_rec_zero, _app(p0, N.zero), Lam([_m, _ih], s.zero), sorts={"R": A})
        )
        ctx.rewrite(
            _spec(ctx, _nat_rec_zero, s.zero, Lam([_m, _ih], _app(p0, N.succ(_m))), sorts={"R": A})
        )
        ctx.ring(using=hr)
    with ctx.focus():  # k = S(k1)
        k1 = ctx.intro()
        ctx.intro()
        ctx.rewrite(
            _spec(ctx, _nat_rec_succ, _app(p0, N.zero), Lam([_m, _ih], s.zero), k1, sorts={"R": A})
        )
        ctx.rewrite(
            _spec(
                ctx, _nat_rec_succ, s.zero, Lam([_m, _ih], _app(p0, N.succ(_m))), k1, sorts={"R": A}
            )
        )
        ctx.ring(using=hr)


# --- finite-support closure and subring ------------------------------------------------


@poly.theorem
def has_support_mono() -> Prop:
    """`has_support(0, p, n) → n ≤ m → has_support(0, p, m)`."""
    return ForAll(
        [a, p, n, m],
        has_support(a, p, n) >> (NO.le(n, m) >> has_support(a, p, m)),
    )


@poly.proof(has_support_mono)
def _prove_has_support_mono(ctx: ProofContext) -> None:
    _z, _p, n0, m0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hsup, hle = ctx.intro(), ctx.intro()
    k0 = ctx.intro()
    hm_k = ctx.intro()
    hn_k = ctx.mp(ctx.mp(_spec(ctx, NO.le_trans, n0, m0, k0), hle), hm_k)
    ctx.exact(ctx.mp(ctx.spec(hsup, k0), hn_k))


@poly.theorem
def has_support_zero() -> Prop:
    """`has_support(0, poly_zero(0), 0)`."""
    return ForAll(a, has_support(a, poly_zero(a), N.zero))


@poly.proof(has_support_zero)
def _prove_has_support_zero(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.intro()
    ctx.rfl()


@poly.theorem
def has_support_C() -> Prop:
    """`has_support(0, poly_C(0, c), 1)`."""
    return ForAll([a, c], has_support(a, poly_C(a, c), one_n))


@poly.proof(has_support_C)
def _prove_has_support_C(ctx: ProofContext) -> None:
    z0, c0 = ctx.intro(), ctx.intro()
    ctx.intro()
    hle = ctx.intro()  # 1 ≤ k0
    d0, hd = ctx.obtain(hle)  # S(0) + d0 = k0 → k0 = S(d0)
    hks = ctx.trans(ctx.symm(hd), _spec(ctx, N.succ_add, N.zero, d0))
    hks2 = ctx.trans(
        hks, ctx.congr(_spec(ctx, N.zero_add, d0), (Var("_x", Nat), N.succ(Var("_x", Nat))))
    )
    ctx.rewrite(hks2)
    _m, _ih = Var("_pm", Nat), Var("_pih", A)
    ctx.exact(_spec(ctx, _nat_rec_succ, c0, Lam([_m, _ih], z0), d0, sorts={"R": A}))


@poly.theorem
def has_support_X() -> Prop:
    """`has_support(0, poly_X(0, 1), 2)`."""
    return ForAll([a, b], has_support(a, poly_X(a, b), N.succ(one_n)))


@poly.proof(has_support_X)
def _prove_has_support_X(ctx: ProofContext) -> None:
    z0, o0 = ctx.intro(), ctx.intro()
    ctx.intro()
    hle = ctx.intro()  # S(S(0)) ≤ k0
    d0, hd = ctx.obtain(hle)  # S(S(0)) + d0 = k0
    hks = chain(
        ctx,
        ctx.symm(hd),
        _spec(ctx, N.succ_add, one_n, d0),
        ctx.congr(
            ctx.trans(
                _spec(ctx, N.succ_add, N.zero, d0),
                ctx.congr(_spec(ctx, N.zero_add, d0), (Var("_x", Nat), N.succ(Var("_x", Nat)))),
            ),
            (Var("_x", Nat), N.succ(Var("_x", Nat))),
        ),
    )
    ctx.rewrite(hks)
    _m, _n, _ih1, _ih2 = Var("_pm", Nat), Var("_pn", Nat), Var("_pih1", A), Var("_pih2", A)
    inner_x = _nat_rec_a(A, o0, Lam([_n, _ih2], z0), _m)
    ctx.rewrite(_spec(ctx, _nat_rec_succ, z0, Lam([_m, _ih1], inner_x), N.succ(d0), sorts={"R": A}))
    ctx.exact(_spec(ctx, _nat_rec_succ, o0, Lam([_n, _ih2], z0), d0, sorts={"R": A}))


@poly.theorem
def has_support_add() -> Prop:
    """`has_support(p, n) → has_support(q, m) → has_support(p + q, n + m)`."""
    return R.forall(
        ForAll(
            [p, q, n, m],
            has_support(R.zero, p, n)
            >> (
                has_support(R.zero, q, m) >> has_support(R.zero, poly_add(R.add, p, q), N.add(n, m))
            ),
        )
    )


@poly.proof(has_support_add)
def _prove_has_support_add(ctx: ProofContext) -> None:
    _s, hr = RG._open(ctx, CommRing, A)
    _p, _q, n0, m0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hp, hq = ctx.intro(), ctx.intro()
    k0 = ctx.intro()
    hle = ctx.intro()
    hn_le = ctx.have(NO.le(n0, N.add(n0, m0)))
    with ctx.focus():
        ctx.exists(m0)
        ctx.rfl()
    hm_le = ctx.have(NO.le(m0, N.add(n0, m0)))
    with ctx.focus():
        ctx.exists(n0)
        ctx.exact(_spec(ctx, N.add_comm, m0, n0))
    hpk = ctx.mp(
        ctx.spec(hp, k0), ctx.mp(ctx.mp(_spec(ctx, NO.le_trans, n0, N.add(n0, m0), k0), hn_le), hle)
    )
    hqk = ctx.mp(
        ctx.spec(hq, k0), ctx.mp(ctx.mp(_spec(ctx, NO.le_trans, m0, N.add(n0, m0), k0), hm_le), hle)
    )
    ctx.rewrite(hpk)
    ctx.rewrite(hqk)
    ctx.ring(using=hr)


@poly.theorem
def has_support_neg() -> Prop:
    """`has_support(p, n) → has_support(-p, n)`."""
    return R.forall(
        ForAll([p, n], has_support(R.zero, p, n) >> has_support(R.zero, poly_neg(R.neg, p), n))
    )


@poly.proof(has_support_neg)
def _prove_has_support_neg(ctx: ProofContext) -> None:
    _s, hr = RG._open(ctx, CommRing, A)
    _p, _n = ctx.intro(), ctx.intro()
    hp = ctx.intro()
    k0 = ctx.intro()
    hle = ctx.intro()
    ctx.rewrite(ctx.mp(ctx.spec(hp, k0), hle))
    ctx.ring(using=hr)


@poly.theorem
def has_support_smul() -> Prop:
    """`has_support(p, n) → has_support(c · p, n)`."""
    return R.forall(
        ForAll(
            [c, p, n],
            has_support(R.zero, p, n) >> has_support(R.zero, poly_smul(R.mul, c, p), n),
        )
    )


@poly.proof(has_support_smul)
def _prove_has_support_smul(ctx: ProofContext) -> None:
    _s, hr = RG._open(ctx, CommRing, A)
    _c, _p, _n = ctx.intro(), ctx.intro(), ctx.intro()
    hp = ctx.intro()
    k0 = ctx.intro()
    hle = ctx.intro()
    ctx.rewrite(ctx.mp(ctx.spec(hp, k0), hle))
    ctx.ring(using=hr)


@poly.theorem
def has_support_shift() -> Prop:
    """`has_support(p, n) → has_support(shift(p), S(n))`."""
    return ForAll(
        [a, p, n],
        has_support(a, p, n) >> has_support(a, poly_shift(a, p), N.succ(n)),
    )


@poly.proof(has_support_shift)
def _prove_has_support_shift(ctx: ProofContext) -> None:
    z0, p0, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    hp = ctx.intro()
    ctx.intro()
    hle = ctx.intro()  # S(n0) ≤ k0
    d0, hd = ctx.obtain(hle)  # S(n0) + d0 = k0
    hks = ctx.trans(ctx.symm(hd), _spec(ctx, N.succ_add, n0, d0))
    ctx.rewrite(hks)
    _m, _ih = Var("_pm", Nat), Var("_pih", A)
    ctx.rewrite(
        _spec(ctx, _nat_rec_succ, z0, Lam([_m, _ih], _app(p0, _m)), N.add(n0, d0), sorts={"R": A})
    )
    hn_le = ctx.have(NO.le(n0, N.add(n0, d0)))
    with ctx.focus():
        ctx.exists(d0)
        ctx.rfl()
    ctx.exact(ctx.mp(ctx.spec(hp, N.add(n0, d0)), hn_le))


@poly.theorem
def has_support_mul() -> Prop:
    """`has_support(p, n) → has_support(q, m) → has_support(p · q, n + m)`."""
    return R.forall(
        ForAll(
            [p, q, n, m],
            has_support(R.zero, p, n)
            >> (
                has_support(R.zero, q, m)
                >> has_support(R.zero, poly_mul(R.add, R.mul, R.zero, p, q), N.add(n, m))
            ),
        )
    )


@poly.proof(has_support_mul)
def _prove_has_support_mul(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    p0, q0, n0, m0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hp, hq = ctx.intro(), ctx.intro()
    k0 = ctx.intro()
    hle = ctx.intro()  # n0 + m0 ≤ k0
    hmon = ctx.and_left(_add_cm(ctx, hr))
    f0 = Lam(i, _app2(s.mul, _app(p0, i), _app(q0, M.sub(k0, i))))
    _bigop_zero_step(ctx, s.add, s.zero, hmon, f0, range_list(N.succ(k0)))
    i0 = ctx.intro()
    hi_mem = ctx.intro()
    hi_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, N.succ(k0), i0)), hi_mem)
    ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, i0, k0), hi_lt)
    # Either n0 ≤ i0 (so p0(i0) = 0) or i0 ≤ n0 (so m0 ≤ k0 - i0 and q0(k0 - i0) = 0)
    hcases = _spec(ctx, NO.le_total, n0, i0)
    h1, h2 = ctx.cases(hcases)
    with ctx.focus():  # n0 ≤ i0
        ctx.rewrite(ctx.mp(ctx.spec(hp, i0), h1))
        ctx.ring(using=hr)
    with ctx.focus():  # i0 ≤ n0
        # From i0 + d1 = n0 and (n0 + m0) + d2 = k0, we get m0 + (d1 + d2) = k0 - i0
        d1_v, hd1 = ctx.obtain(h2)  # i0 + d1_v = n0
        d2_v, hd2 = ctx.obtain(hle)  # (n0 + m0) + d2_v = k0
        hm_le = ctx.have(NO.le(m0, M.sub(k0, i0)))
        with ctx.focus():
            ctx.exists(N.add(d1_v, d2_v))
            # Show i0 + (m0 + (d1_v + d2_v)) = k0, then subtract i0
            hsum = ctx.have(Eq(N.add(i0, N.add(m0, N.add(d1_v, d2_v))), k0))
            with ctx.focus():
                # (i0 + d1) + m0 + d2 = k0
                ctx.rewrite(hd2, reverse=True)
                ctx.rewrite(hd1, reverse=True)
                ctx.ring()
            ctx.exact(
                ctx.trans(
                    ctx.symm(_spec(ctx, M.add_sub_cancel_left, N.add(m0, N.add(d1_v, d2_v)), i0)),
                    ctx.congr(hsum, (Var("_x", Nat), M.sub(Var("_x", Nat), i0))),
                )
            )
        ctx.rewrite(ctx.mp(ctx.spec(hq, M.sub(k0, i0)), hm_le))
        ctx.ring(using=hr)


@poly.theorem
def has_support_deriv() -> Prop:
    """`has_support(p, n) → has_support(poly_deriv(p), n)`."""
    return R.forall(
        ForAll(
            [p, n],
            has_support(R.zero, p, n) >> has_support(R.zero, poly_deriv(R.add, R.zero, p), n),
        )
    )


@poly.proof(has_support_deriv)
def _prove_has_support_deriv(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    _p0, n0 = ctx.intro(), ctx.intro()
    hp = ctx.intro()
    k0 = ctx.intro()
    hle = ctx.intro()  # n0 ≤ k0 → n0 ≤ S(k0)
    hn_sk = ctx.mp(
        ctx.mp(_spec(ctx, NO.le_trans, n0, k0, N.succ(k0)), hle),
        ctx.have(NO.le(k0, N.succ(k0))),
    )
    with ctx.focus():
        ctx.exists(one_n)
        ctx.ring()
    ctx.rewrite(ctx.mp(ctx.spec(hp, N.succ(k0)), hn_sk))
    # nsmul(add, zero, zero, m) = zero by induction on m
    hnsz = ctx.have(ForAll(m, Eq(BN.nsmul[A](s.add, s.zero, s.zero, m), s.zero)))
    with ctx.focus():
        ctx.induction()
        with ctx.focus():
            ctx.exact(_spec(ctx, BN.nsmul_zero, s.add, s.zero, s.zero, sorts={"A": A}))
        with ctx.focus():
            m1, ihm = ctx.intro(), ctx.intro()
            ctx.rewrite(_spec(ctx, BN.nsmul_succ, s.add, s.zero, s.zero, m1, sorts={"A": A}))
            ctx.rewrite(ihm)
            ctx.ring(using=hr)
    ctx.exact(ctx.spec(hnsz, N.succ(k0)))


@poly.theorem
def is_poly_subring() -> Prop:
    """`is_poly(R.zero)` is a subring of `Poly(A)`."""
    return R.forall(Q.is_subring(*poly_ring_ops(R), Lam(p, is_poly(R.zero, p))))


@poly.proof(is_poly_subring)
def _prove_is_poly_subring(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():  # is_subgroup(add, zero, neg)
            ctx.split()
            with ctx.focus():
                ctx.split()
                with ctx.focus():  # 0 ∈ is_poly
                    ctx.exists(N.zero)
                    ctx.exact(_spec(ctx, has_support_zero, s.zero, sorts={"A": A}))
                with ctx.focus():  # closed under add
                    p0, q0 = ctx.intro(), ctx.intro()
                    hp, hq = ctx.intro(), ctx.intro()
                    n0, hn = ctx.obtain(hp)
                    m0, hm = ctx.obtain(hq)
                    ctx.exists(N.add(n0, m0))
                    ctx.exact(
                        ctx.mp(ctx.mp(s.use(ctx, has_support_add, hr, p0, q0, n0, m0), hn), hm)
                    )
            with ctx.focus():  # closed under neg
                p0 = ctx.intro()
                hp = ctx.intro()
                n0, hn = ctx.obtain(hp)
                ctx.exists(n0)
                ctx.exact(ctx.mp(s.use(ctx, has_support_neg, hr, p0, n0), hn))
        with ctx.focus():  # 1 ∈ is_poly
            ctx.exists(one_n)
            ctx.exact(_spec(ctx, has_support_C, s.zero, s.one, sorts={"A": A}))
    with ctx.focus():  # closed under mul
        p0, q0 = ctx.intro(), ctx.intro()
        hp, hq = ctx.intro(), ctx.intro()
        n0, hn = ctx.obtain(hp)
        m0, hm = ctx.obtain(hq)
        ctx.exists(N.add(n0, m0))
        ctx.exact(ctx.mp(ctx.mp(s.use(ctx, has_support_mul, hr, p0, q0, n0, m0), hn), hm))


# --- degree laws -----------------------------------------------------------------------


@poly.theorem
def has_deg_unique() -> Prop:
    """`has_deg(0, p, d1) → has_deg(0, p, d2) → d1 = d2`."""
    return ForAll(
        [a, p, d1, d2],
        has_deg(a, p, d1) >> (has_deg(a, p, d2) >> Eq(d1, d2)),
    )


@poly.proof(has_deg_unique)
def _prove_has_deg_unique(ctx: ProofContext) -> None:
    _z, _p, d1_0, d2_0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    hne1, hgt1 = ctx.and_left(h1), ctx.and_right(h1)
    hne2, hgt2 = ctx.and_left(h2), ctx.and_right(h2)
    h12, h21 = ctx.cases(_spec(ctx, NO.le_total, d1_0, d2_0))
    with ctx.focus():  # d1 ≤ d2
        hlt, heq = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, d1_0, d2_0), h12))
        with ctx.focus():
            ctx.exact(ctx.absurd(ctx.mp(hne2, ctx.mp(ctx.spec(hgt1, d2_0), hlt)), Eq(d1_0, d2_0)))
        with ctx.focus():
            ctx.exact(heq)
    with ctx.focus():  # d2 ≤ d1
        hlt, heq = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, d2_0, d1_0), h21))
        with ctx.focus():
            ctx.exact(ctx.absurd(ctx.mp(hne1, ctx.mp(ctx.spec(hgt2, d1_0), hlt)), Eq(d1_0, d2_0)))
        with ctx.focus():
            ctx.exact(ctx.symm(heq))


@poly.theorem
def has_deg_C() -> Prop:
    """`c ≠ 0 → has_deg(0, poly_C(0, c), 0)`."""
    return ForAll([a, c], _ne(c, a) >> has_deg(a, poly_C(a, c), N.zero))


@poly.proof(has_deg_C)
def _prove_has_deg_C(ctx: ProofContext) -> None:
    z0, c0 = ctx.intro(), ctx.intro()
    hne = ctx.intro()
    _m, _ih = Var("_pm", Nat), Var("_pih", A)
    ctx.split()
    with ctx.focus():
        ctx.rewrite(_spec(ctx, _nat_rec_zero, c0, Lam([_m, _ih], z0), sorts={"R": A}))
        ctx.exact(hne)
    with ctx.focus():
        k0 = ctx.intro()
        hlt = ctx.intro()  # 0 < k0 = 1 ≤ k0
        ctx.exact(ctx.mp(ctx.spec(_spec(ctx, has_support_C, z0, c0, sorts={"A": A}), k0), hlt))


@poly.theorem
def has_deg_X() -> Prop:
    """`1 ≠ 0 → has_deg(0, poly_X(0, 1), 1)`."""
    return ForAll([a, b], _ne(b, a) >> has_deg(a, poly_X(a, b), one_n))


@poly.proof(has_deg_X)
def _prove_has_deg_X(ctx: ProofContext) -> None:
    z0, o0 = ctx.intro(), ctx.intro()
    hne = ctx.intro()
    _m, _n, _ih1, _ih2 = Var("_pm", Nat), Var("_pn", Nat), Var("_pih1", A), Var("_pih2", A)
    inner_x = _nat_rec_a(A, o0, Lam([_n, _ih2], z0), _m)
    ctx.split()
    with ctx.focus():
        ctx.rewrite(_spec(ctx, _nat_rec_succ, z0, Lam([_m, _ih1], inner_x), N.zero, sorts={"R": A}))
        ctx.rewrite(_spec(ctx, _nat_rec_zero, o0, Lam([_n, _ih2], z0), sorts={"R": A}))
        ctx.exact(hne)
    with ctx.focus():
        k0 = ctx.intro()
        hlt = ctx.intro()  # 1 < k0 = 2 ≤ k0
        ctx.exact(ctx.mp(ctx.spec(_spec(ctx, has_support_X, z0, o0, sorts={"A": A}), k0), hlt))


@poly.theorem
def has_support_nat_deg() -> Prop:
    """`has_support(0, p, n) → ∃d. is_nat_deg(0, p, d)` (proved by induction on `n`)."""
    return ForAll(
        [a, p, n],
        has_support(a, p, n) >> Exists(d, is_nat_deg(a, p, d)),
    )


@poly.proof(has_support_nat_deg)
def _prove_has_support_nat_deg(ctx: ProofContext) -> None:
    z0, p0 = ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():  # n = 0 → p = poly_zero(z0)
        hsup = ctx.intro()
        ctx.exists(N.zero)
        ctx.left()
        ctx.split()
        with ctx.focus():
            k0 = _funext_poly(ctx, A, p0, poly_zero(z0))
            hz_le = ctx.have(NO.le(N.zero, k0))
            with ctx.focus():
                ctx.exists(k0)
                ctx.exact(_spec(ctx, N.zero_add, k0))
            ctx.exact(ctx.mp(ctx.spec(hsup, k0), hz_le))
        with ctx.focus():
            ctx.rfl()
    with ctx.focus():  # n = S(n0)
        n0, ih = ctx.intro(), ctx.intro()
        hsup = ctx.intro()
        # Classical case split on p0(n0) = z0
        heq, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(_app(p0, n0), z0)}))
        with ctx.focus():  # p0(n0) = z0 → has_support(z0, p0, n0)
            hsup_n0 = ctx.have(has_support(z0, p0, n0))
            with ctx.focus():
                k0 = ctx.intro()
                hle = ctx.intro()
                hlt, hkeq = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, n0, k0), hle))
                with ctx.focus():  # S(n0) ≤ k0
                    ctx.exact(ctx.mp(ctx.spec(hsup, k0), hlt))
                with ctx.focus():  # n0 = k0
                    ctx.rewrite(hkeq, reverse=True)
                    ctx.exact(heq)
            ctx.exact(ctx.mp(ih, hsup_n0))
        with ctx.focus():  # p0(n0) ≠ z0 → has_deg(z0, p0, n0)
            ctx.exists(n0)
            ctx.right()
            ctx.exact(ctx.and_intro(hne, hsup))


@poly.theorem
def is_poly_nat_deg_exists_unique() -> Prop:
    """Every `is_poly(0, p)` has a unique canonical degree `d` (`deg(0) = 0`)."""
    return ForAll(
        [a, p],
        is_poly(a, p)
        >> Exists(
            d,
            And(is_nat_deg(a, p, d), ForAll(d2, is_nat_deg(a, p, d2) >> Eq(d2, d))),
        ),
    )


@poly.proof(is_poly_nat_deg_exists_unique)
def _prove_is_poly_nat_deg_exists_unique(ctx: ProofContext) -> None:
    z0, p0 = ctx.intro(), ctx.intro()
    hpoly = ctx.intro()
    n0, hn = ctx.obtain(hpoly)
    d0, hd0 = ctx.obtain(ctx.mp(_spec(ctx, has_support_nat_deg, z0, p0, n0, sorts={"A": A}), hn))
    ctx.exists(d0)
    ctx.split()
    with ctx.focus():
        ctx.exact(hd0)
    with ctx.focus():
        d2_0 = ctx.intro()
        hd2 = ctx.intro()
        hz1, hdeg1 = ctx.cases(hd0)
        with ctx.focus():  # p0 = 0 ∧ d0 = 0
            hpz, hd0z = ctx.and_left(hz1), ctx.and_right(hz1)
            hz2, hdeg2 = ctx.cases(hd2)
            with ctx.focus():
                ctx.exact(ctx.trans(ctx.and_right(hz2), ctx.symm(hd0z)))
            with ctx.focus():
                # Contradiction: p0(d2_0) ≠ z0 but p0 = poly_zero(z0)
                hp_at = ctx.congr(hpz, (Var("_f", PA), _app(Var("_f", PA), d2_0)))
                ctx.exact(ctx.absurd(ctx.mp(ctx.and_left(hdeg2), hp_at), Eq(d2_0, d0)))
        with ctx.focus():  # has_deg(z0, p0, d0)
            hz2, hdeg2 = ctx.cases(hd2)
            with ctx.focus():
                hp_at = ctx.congr(ctx.and_left(hz2), (Var("_f", PA), _app(Var("_f", PA), d0)))
                ctx.exact(ctx.absurd(ctx.mp(ctx.and_left(hdeg1), hp_at), Eq(d2_0, d0)))
            with ctx.focus():
                ctx.exact(
                    ctx.mp(
                        ctx.mp(_spec(ctx, has_deg_unique, z0, p0, d2_0, d0, sorts={"A": A}), hdeg2),
                        hdeg1,
                    )
                )


# --- evaluation & evaluation homomorphism ----------------------------------------------


@poly.theorem
def eval_upto_stable() -> Prop:
    """`has_support(0, p, n) → n ≤ m → eval_upto(p, x, m) = eval_upto(p, x, n)`."""
    return R.forall(
        ForAll(
            [p, x, n, m],
            has_support(R.zero, p, n)
            >> (
                NO.le(n, m)
                >> Eq(
                    poly_eval_upto(R.add, R.mul, R.zero, R.one, p, x, m),
                    poly_eval_upto(R.add, R.mul, R.zero, R.one, p, x, n),
                )
            ),
        )
    )


@poly.proof(eval_upto_stable)
def _prove_eval_upto_stable(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    p0, x0, n0, m0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hsup, hle = ctx.intro(), ctx.intro()
    hcm = _add_cm(ctx, hr)
    f0 = Lam(i, _app2(s.mul, _app(p0, i), BN.cpow[A](s.mul, s.one, x0, i)))
    ctx.apply(
        ctx.mp(
            ctx.spec(
                ctx.mp(_spec(ctx, bigop_range_pad_zero, s.add, s.zero, sorts={"A": A}), hcm),
                n0,
                m0,
                f0,
            ),
            hle,
        )
    )
    k0 = ctx.intro()
    hk = ctx.intro()
    ctx.rewrite(ctx.mp(ctx.spec(hsup, k0), hk))
    ctx.ring(using=hr)


@poly.theorem
def eval_upto_add() -> Prop:
    """`eval_upto(p + q, x, n) = eval_upto(p, x, n) + eval_upto(q, x, n)`."""
    return R.forall(
        ForAll(
            [p, q, x, n],
            Eq(
                poly_eval_upto(R.add, R.mul, R.zero, R.one, poly_add(R.add, p, q), x, n),
                R.add(
                    poly_eval_upto(R.add, R.mul, R.zero, R.one, p, x, n),
                    poly_eval_upto(R.add, R.mul, R.zero, R.one, q, x, n),
                ),
            ),
        )
    )


@poly.proof(eval_upto_add)
def _prove_eval_upto_add(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    p0, q0, x0, n0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hcm = _add_cm(ctx, hr)
    fp = Lam(i, _app2(s.mul, _app(p0, i), BN.cpow[A](s.mul, s.one, x0, i)))
    fq = Lam(i, _app2(s.mul, _app(q0, i), BN.cpow[A](s.mul, s.one, x0, i)))
    fpq = Lam(
        i, _app2(s.mul, _app2(s.add, _app(p0, i), _app(q0, i)), BN.cpow[A](s.mul, s.one, x0, i))
    )
    ctx.rewrite(
        ctx.spec(
            ctx.mp(_spec(ctx, bigop_op, s.add, s.zero, sorts={"A": Nat, "B": A}), hcm),
            fp,
            fq,
            range_list(n0),
        ),
        reverse=True,
    )
    ctx.apply(
        _spec(
            ctx,
            bigop_congr,
            s.add,
            s.zero,
            fpq,
            Lam(i, _app2(s.add, _app(fp, i), _app(fq, i))),
            range_list(n0),
            sorts={"A": Nat, "B": A},
        )
    )
    ctx.intro()
    ctx.intro()
    ctx.ring(using=hr)


@poly.theorem
def eval_upto_smul() -> Prop:
    """`eval_upto(c · p, x, n) = c · eval_upto(p, x, n)`."""
    return R.forall(
        ForAll(
            [c, p, x, n],
            Eq(
                poly_eval_upto(R.add, R.mul, R.zero, R.one, poly_smul(R.mul, c, p), x, n),
                R.mul(c, poly_eval_upto(R.add, R.mul, R.zero, R.one, p, x, n)),
            ),
        )
    )


@poly.proof(eval_upto_smul)
def _prove_eval_upto_smul(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    c0, p0, x0, n0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hcs = _comm_semiring_of(ctx, s, hr)
    fp = Lam(i, _app2(s.mul, _app(p0, i), BN.cpow[A](s.mul, s.one, x0, i)))
    fcp = Lam(i, _app2(s.mul, _app2(s.mul, c0, _app(p0, i)), BN.cpow[A](s.mul, s.one, x0, i)))
    ctx.rewrite(
        ctx.spec(
            ctx.mp(_spec(ctx, BN.bigop_mul_left, *s.ops[:4], sorts={"A": A}), hcs),
            c0,
            fp,
            range_list(n0),
        )
    )
    ctx.apply(
        _spec(
            ctx,
            bigop_congr,
            s.add,
            s.zero,
            fcp,
            Lam(i, _app2(s.mul, c0, _app(fp, i))),
            range_list(n0),
            sorts={"A": Nat, "B": A},
        )
    )
    ctx.intro()
    ctx.intro()
    ctx.ring(using=hr)


@poly.theorem
def eval_upto_neg() -> Prop:
    """`eval_upto(-p, x, n) = -(eval_upto(p, x, n))`."""
    return R.forall(
        ForAll(
            [p, x, n],
            Eq(
                poly_eval_upto(R.add, R.mul, R.zero, R.one, poly_neg(R.neg, p), x, n),
                R.neg(poly_eval_upto(R.add, R.mul, R.zero, R.one, p, x, n)),
            ),
        )
    )


@poly.proof(eval_upto_neg)
def _prove_eval_upto_neg(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    p0, x0, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    hcongr = ctx.have(
        Eq(
            poly_eval_upto(s.add, s.mul, s.zero, s.one, poly_neg(s.neg, p0), x0, n0),
            poly_eval_upto(s.add, s.mul, s.zero, s.one, poly_smul(s.mul, s.neg(s.one), p0), x0, n0),
        )
    )
    with ctx.focus():
        ctx.apply(
            _spec(
                ctx,
                bigop_congr,
                s.add,
                s.zero,
                Lam(i, _app2(s.mul, s.neg(_app(p0, i)), BN.cpow[A](s.mul, s.one, x0, i))),
                Lam(
                    i,
                    _app2(s.mul, s.mul(s.neg(s.one), _app(p0, i)), BN.cpow[A](s.mul, s.one, x0, i)),
                ),
                range_list(n0),
                sorts={"A": Nat, "B": A},
            )
        )
        ctx.intro()
        ctx.intro()
        ctx.ring(using=hr)
    ctx.rewrite(hcongr)
    ctx.rewrite(s.use(ctx, eval_upto_smul, hr, s.neg(s.one), p0, x0, n0))
    ctx.ring(using=hr)


@poly.theorem
def eval_upto_C() -> Prop:
    """`eval_upto(poly_C(c), x, 1) = c`."""
    return R.forall(
        ForAll(
            [c, x], Eq(poly_eval_upto(R.add, R.mul, R.zero, R.one, poly_C(R.zero, c), x, one_n), c)
        )
    )


@poly.proof(eval_upto_C)
def _prove_eval_upto_C(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    c0, x0 = ctx.intro(), ctx.intro()
    hmon = ctx.and_left(_add_cm(ctx, hr))
    b_succ = ctx.mp(_spec(ctx, bigop_range_succ, s.add, s.zero, sorts={"C": A}), hmon)
    f0 = Lam(i, _app2(s.mul, _app(poly_C(s.zero, c0), i), BN.cpow[A](s.mul, s.one, x0, i)))
    ctx.rewrite(ctx.spec(b_succ, f0, N.zero))
    ctx.rewrite(_spec(ctx, bigop_range_zero, s.add, s.zero, f0, sorts={"C": A}))
    _m, _ih = Var("_pm", Nat), Var("_pih", A)
    ctx.rewrite(_spec(ctx, _nat_rec_zero, c0, Lam([_m, _ih], s.zero), sorts={"R": A}))
    ctx.rewrite(_spec(ctx, BN.cpow_zero, s.mul, s.one, x0, sorts={"A": A}))
    ctx.ring(using=hr)


@poly.theorem
def eval_upto_X() -> Prop:
    """`eval_upto(poly_X, x, 2) = x`."""
    return R.forall(
        ForAll(
            x,
            Eq(
                poly_eval_upto(
                    R.add, R.mul, R.zero, R.one, poly_X(R.zero, R.one), x, N.succ(one_n)
                ),
                x,
            ),
        )
    )


@poly.proof(eval_upto_X)
def _prove_eval_upto_X(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    x0 = ctx.intro()
    hmon = ctx.and_left(_add_cm(ctx, hr))
    b_succ = ctx.mp(_spec(ctx, bigop_range_succ, s.add, s.zero, sorts={"C": A}), hmon)
    px = poly_X(s.zero, s.one)
    f0 = Lam(i, _app2(s.mul, _app(px, i), BN.cpow[A](s.mul, s.one, x0, i)))
    ctx.rewrite(ctx.spec(b_succ, f0, one_n))
    ctx.rewrite(ctx.spec(b_succ, f0, N.zero))
    ctx.rewrite(_spec(ctx, bigop_range_zero, s.add, s.zero, f0, sorts={"C": A}))
    _m, _n, _ih1, _ih2 = Var("_pm", Nat), Var("_pn", Nat), Var("_pih1", A), Var("_pih2", A)
    inner_x = _nat_rec_a(A, s.one, Lam([_n, _ih2], s.zero), _m)
    step_x = Lam([_m, _ih1], inner_x)
    ctx.rewrite(_spec(ctx, _nat_rec_zero, s.zero, step_x, sorts={"R": A}))
    ctx.rewrite(_spec(ctx, _nat_rec_succ, s.zero, step_x, N.zero, sorts={"R": A}))
    ctx.rewrite(_spec(ctx, _nat_rec_zero, s.one, Lam([_n, _ih2], s.zero), sorts={"R": A}))
    ctx.rewrite(_spec(ctx, BN.cpow_succ, s.mul, s.one, x0, N.zero, sorts={"A": A}))
    ctx.rewrite(_spec(ctx, BN.cpow_zero, s.mul, s.one, x0, sorts={"A": A}))
    ctx.ring(using=hr)


@poly.theorem
def eval_upto_shift() -> Prop:
    """`eval_upto(poly_shift(p), x, S(n)) = x · eval_upto(p, x, n)`."""
    return R.forall(
        ForAll(
            [p, x, n],
            Eq(
                poly_eval_upto(R.add, R.mul, R.zero, R.one, poly_shift(R.zero, p), x, N.succ(n)),
                R.mul(x, poly_eval_upto(R.add, R.mul, R.zero, R.one, p, x, n)),
            ),
        )
    )


@poly.proof(eval_upto_shift)
def _prove_eval_upto_shift(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    p0, x0, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    hmon = ctx.and_left(_add_cm(ctx, hr))
    hcs = _comm_semiring_of(ctx, s, hr)
    b_shift = ctx.mp(_spec(ctx, bigop_range_succ_shift, s.add, s.zero, sorts={"C": A}), hmon)
    ps = poly_shift(s.zero, p0)
    fs = Lam(i, _app2(s.mul, _app(ps, i), BN.cpow[A](s.mul, s.one, x0, i)))
    fp = Lam(i, _app2(s.mul, _app(p0, i), BN.cpow[A](s.mul, s.one, x0, i)))
    ctx.rewrite(ctx.spec(b_shift, fs, n0))
    _m, _ih = Var("_pm", Nat), Var("_pih", A)
    step_s = Lam([_m, _ih], _app(p0, _m))
    ctx.rewrite(_spec(ctx, _nat_rec_zero, s.zero, step_s, sorts={"R": A}))
    ctx.rewrite(
        ctx.spec(
            ctx.mp(_spec(ctx, BN.bigop_mul_left, *s.ops[:4], sorts={"A": A}), hcs),
            x0,
            fp,
            range_list(n0),
        )
    )
    hcongr = ctx.have(
        Eq(
            bigop[Nat, A](s.add, s.zero, Lam(j, _app(fs, N.succ(j))), range_list(n0)),
            bigop[Nat, A](s.add, s.zero, Lam(j, _app2(s.mul, x0, _app(fp, j))), range_list(n0)),
        )
    )
    with ctx.focus():
        ctx.apply(
            _spec(
                ctx,
                bigop_congr,
                s.add,
                s.zero,
                Lam(j, _app(fs, N.succ(j))),
                Lam(j, _app2(s.mul, x0, _app(fp, j))),
                range_list(n0),
                sorts={"A": Nat, "B": A},
            )
        )
        j0 = ctx.intro()
        ctx.intro()
        ctx.rewrite(_spec(ctx, _nat_rec_succ, s.zero, step_s, j0, sorts={"R": A}))
        ctx.rewrite(_spec(ctx, BN.cpow_succ, s.mul, s.one, x0, j0, sorts={"A": A}))
        ctx.ring(using=hr)
    ctx.rewrite(hcongr)
    ctx.ring(using=hr)


@poly.theorem
def eval_upto_mul() -> Prop:
    """`has_support(p, n) → has_support(q, m) → eval_upto(p · q, x, n + m) = eval_upto(p, x, n) · eval_upto(q, x, m)`."""
    return R.forall(
        ForAll(
            [n, m, p, q, x],
            has_support(R.zero, p, n)
            >> (
                has_support(R.zero, q, m)
                >> Eq(
                    poly_eval_upto(
                        R.add,
                        R.mul,
                        R.zero,
                        R.one,
                        poly_mul(R.add, R.mul, R.zero, p, q),
                        x,
                        N.add(n, m),
                    ),
                    R.mul(
                        poly_eval_upto(R.add, R.mul, R.zero, R.one, p, x, n),
                        poly_eval_upto(R.add, R.mul, R.zero, R.one, q, x, m),
                    ),
                )
            ),
        )
    )


@poly.proof(eval_upto_mul)
def _prove_eval_upto_mul(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    ctx.induction()
    with ctx.focus():  # n = 0
        m0, p0, q0, x0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
        hp, hq = ctx.intro(), ctx.intro()
        # p0 = poly_zero(s.zero)
        hpz = ctx.have(Eq(p0, poly_zero(s.zero)))
        with ctx.focus():
            k0 = _funext_poly(ctx, A, p0, poly_zero(s.zero))
            hz_le = ctx.have(NO.le(N.zero, k0))
            with ctx.focus():
                ctx.exists(k0)
                ctx.exact(_spec(ctx, N.zero_add, k0))
            ctx.exact(ctx.mp(ctx.spec(hp, k0), hz_le))
        ctx.rewrite(hpz)
        # poly_zero · q0 = poly_zero (directly via funext + bigop_eq_id)
        hpz_mul = ctx.have(
            Eq(poly_mul(s.add, s.mul, s.zero, poly_zero(s.zero), q0), poly_zero(s.zero))
        )
        with ctx.focus():
            k0 = _funext_poly(
                ctx, A, poly_mul(s.add, s.mul, s.zero, poly_zero(s.zero), q0), poly_zero(s.zero)
            )
            hmon = ctx.and_left(_add_cm(ctx, hr))
            _bigop_zero_step(
                ctx,
                s.add,
                s.zero,
                hmon,
                Lam(i, _app2(s.mul, s.zero, _app(q0, M.sub(k0, i)))),
                range_list(N.succ(k0)),
            )
            ctx.intro()
            ctx.intro()
            ctx.ring(using=hr)
        ctx.rewrite(
            ctx.congr(
                hpz_mul,
                (
                    Var("_p", PA),
                    poly_eval_upto(
                        s.add, s.mul, s.zero, s.one, Var("_p", PA), x0, N.add(N.zero, m0)
                    ),
                ),
            )
        )
        # eval_upto(0, x, 0 + m) = eval_upto(0, x, 0) = 0
        hz_le_m = ctx.have(NO.le(N.zero, N.add(N.zero, m0)))
        with ctx.focus():
            ctx.exists(N.add(N.zero, m0))
            ctx.exact(_spec(ctx, N.zero_add, N.add(N.zero, m0)))
        ctx.rewrite(
            ctx.mp(
                ctx.mp(
                    s.use(
                        ctx, eval_upto_stable, hr, poly_zero(s.zero), x0, N.zero, N.add(N.zero, m0)
                    ),
                    _spec(ctx, has_support_zero, s.zero, sorts={"A": A}),
                ),
                hz_le_m,
            )
        )
        f0 = Lam(i, _app2(s.mul, _app(poly_zero(s.zero), i), BN.cpow[A](s.mul, s.one, x0, i)))
        ctx.rewrite(_spec(ctx, bigop_range_zero, s.add, s.zero, f0, sorts={"C": A}))
        ctx.ring(using=hr)
    with ctx.focus():  # n = S(n0)
        n0, ih = ctx.intro(), ctx.intro()
        m0, p0, q0, x0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
        hp, hq = ctx.intro(), ctx.intro()
        pt = poly_tail(p0)
        c0 = _app(p0, N.zero)
        # has_support(pt, n0)
        hpt = ctx.have(has_support(s.zero, pt, n0))
        with ctx.focus():
            k0 = ctx.intro()
            hle = ctx.intro()
            ctx.exact(
                ctx.mp(ctx.spec(hp, N.succ(k0)), ctx.mp(_spec(ctx, NO.succ_le_succ, n0, k0), hle))
            )
        # p0 = C(c0) + shift(pt)
        hdec = s.use(ctx, poly_decomp_tail, hr, p0)
        # p0 · q0 = smul(c0, q0) + shift(pt · q0)
        px = poly_X(s.zero, s.one)
        c_p = poly_C(s.zero, c0)
        x_pt = poly_mul(s.add, s.mul, s.zero, px, pt)
        hpq_eq = chain(
            ctx,
            ctx.congr(hdec, (Var("_p", PA), poly_mul(s.add, s.mul, s.zero, Var("_p", PA), q0))),
            ctx.congr(
                ctx.symm(s.use(ctx, poly_mul_X_eq_shift, hr, pt)),
                (
                    Var("_p", PA),
                    poly_mul(s.add, s.mul, s.zero, poly_add(s.add, c_p, Var("_p", PA)), q0),
                ),
            ),
            s.use(ctx, poly_mul_comm, hr, poly_add(s.add, c_p, x_pt), q0),
            s.use(ctx, poly_mul_add, hr, q0, c_p, x_pt),
            ctx.congr(
                ctx.trans(
                    s.use(ctx, poly_mul_comm, hr, q0, c_p),
                    s.use(ctx, poly_C_mul_eq_smul, hr, c0, q0),
                ),
                (
                    Var("_p", PA),
                    poly_add(s.add, Var("_p", PA), poly_mul(s.add, s.mul, s.zero, q0, x_pt)),
                ),
            ),
            ctx.congr(
                chain(
                    ctx,
                    s.use(ctx, poly_mul_comm, hr, q0, x_pt),
                    s.use(ctx, poly_mul_assoc, hr, px, pt, q0),
                    s.use(ctx, poly_mul_X_eq_shift, hr, poly_mul(s.add, s.mul, s.zero, pt, q0)),
                ),
                (
                    Var("_p", PA),
                    poly_add(s.add, poly_smul(s.mul, c0, q0), Var("_p", PA)),
                ),
            ),
        )
        ctx.rewrite(
            ctx.congr(
                hpq_eq,
                (
                    Var("_p", PA),
                    poly_eval_upto(
                        s.add, s.mul, s.zero, s.one, Var("_p", PA), x0, N.add(N.succ(n0), m0)
                    ),
                ),
            )
        )
        ctx.rewrite(_spec(ctx, N.succ_add, n0, m0))
        ctx.rewrite(
            s.use(
                ctx,
                eval_upto_add,
                hr,
                poly_smul(s.mul, c0, q0),
                poly_shift(s.zero, poly_mul(s.add, s.mul, s.zero, pt, q0)),
                x0,
                N.succ(N.add(n0, m0)),
            )
        )
        ctx.rewrite(s.use(ctx, eval_upto_smul, hr, c0, q0, x0, N.succ(N.add(n0, m0))))
        ctx.rewrite(
            s.use(
                ctx,
                eval_upto_shift,
                hr,
                poly_mul(s.add, s.mul, s.zero, pt, q0),
                x0,
                N.add(n0, m0),
            )
        )
        # Stabilize eval_upto(q0, x0, S(n0 + m0)) = eval_upto(q0, x0, m0)
        hm_le = ctx.have(NO.le(m0, N.succ(N.add(n0, m0))))
        with ctx.focus():
            ctx.exists(N.succ(n0))
            ctx.ring()
        ctx.rewrite(
            ctx.mp(
                ctx.mp(s.use(ctx, eval_upto_stable, hr, q0, x0, m0, N.succ(N.add(n0, m0))), hq),
                hm_le,
            )
        )
        # Apply IH to pt · q0
        ctx.rewrite(ctx.mp(ctx.mp(ctx.spec(ih, m0, pt, q0, x0), hpt), hq))
        # Expand eval_upto(p0, x0, S(n0)) using p0 = C(c0) + shift(pt)
        hp_ev = chain(
            ctx,
            ctx.congr(
                hdec,
                (
                    Var("_p", PA),
                    poly_eval_upto(s.add, s.mul, s.zero, s.one, Var("_p", PA), x0, N.succ(n0)),
                ),
            ),
            s.use(
                ctx, eval_upto_add, hr, poly_C(s.zero, c0), poly_shift(s.zero, pt), x0, N.succ(n0)
            ),
            ctx.congr(
                ctx.trans(
                    ctx.mp(
                        ctx.mp(
                            s.use(
                                ctx, eval_upto_stable, hr, poly_C(s.zero, c0), x0, one_n, N.succ(n0)
                            ),
                            _spec(ctx, has_support_C, s.zero, c0, sorts={"A": A}),
                        ),
                        ctx.mp(
                            _spec(ctx, NO.succ_le_succ, N.zero, n0), ctx.have(NO.le(N.zero, n0))
                        ),
                    ),
                    s.use(ctx, eval_upto_C, hr, c0, x0),
                ),
                (
                    Var("_v", A),
                    s.add(
                        Var("_v", A),
                        poly_eval_upto(
                            s.add, s.mul, s.zero, s.one, poly_shift(s.zero, pt), x0, N.succ(n0)
                        ),
                    ),
                ),
            ),
            ctx.congr(
                s.use(ctx, eval_upto_shift, hr, pt, x0, n0),
                (Var("_v", A), s.add(c0, Var("_v", A))),
            ),
        )
        with ctx.focus():
            ctx.exists(n0)
            ctx.exact(_spec(ctx, N.zero_add, n0))
        ctx.rewrite(hp_ev)
        ctx.ring(using=hr)


@poly.theorem
def poly_eval_exists() -> Prop:
    """For every `x : A`, there exists a unique evaluation function `ev : Poly(A) → A`
    agreeing with `poly_eval_upto(p, x, n)` on every supported polynomial and acting as a
    ring homomorphism on `is_poly(0)`."""
    ev = Var("ev", Fun(PA, A))
    return R.forall(
        ForAll(
            x,
            Exists(
                ev,
                And(
                    ForAll(
                        [p, n],
                        has_support(R.zero, p, n)
                        >> Eq(_app(ev, p), poly_eval_upto(R.add, R.mul, R.zero, R.one, p, x, n)),
                    ),
                    And(
                        And(
                            Eq(_app(ev, poly_zero(R.zero)), R.zero),
                            And(
                                Eq(_app(ev, poly_one(R.zero, R.one)), R.one),
                                Eq(_app(ev, poly_X(R.zero, R.one)), x),
                            ),
                        ),
                        And(
                            ForAll(
                                [p, q],
                                is_poly(R.zero, p)
                                >> (
                                    is_poly(R.zero, q)
                                    >> Eq(
                                        _app(ev, poly_add(R.add, p, q)),
                                        R.add(_app(ev, p), _app(ev, q)),
                                    )
                                ),
                            ),
                            ForAll(
                                [p, q],
                                is_poly(R.zero, p)
                                >> (
                                    is_poly(R.zero, q)
                                    >> Eq(
                                        _app(ev, poly_mul(R.add, R.mul, R.zero, p, q)),
                                        R.mul(_app(ev, p), _app(ev, q)),
                                    )
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
    )


@poly.proof(poly_eval_exists)
def _prove_poly_eval_exists(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    x0 = ctx.intro()
    pv, yv, zv = Var("_ep", PA), Var("_ey", A), Var("_ez", A)
    rel = Lam(
        [pv, yv],
        Or(
            evals_to(s.add, s.mul, s.zero, s.one, pv, x0, yv),
            And(Not(is_poly(s.zero, pv)), Eq(yv, s.zero)),
        ),
    )

    def _eval_unique(p_t: Term, n1: Term, h1: Fact, n2: Term, h2: Fact) -> Fact:
        e1 = poly_eval_upto(s.add, s.mul, s.zero, s.one, p_t, x0, n1)
        e2 = poly_eval_upto(s.add, s.mul, s.zero, s.one, p_t, x0, n2)
        h = ctx.have(Eq(e1, e2))
        with ctx.focus():
            h12, h21 = ctx.cases(_spec(ctx, NO.le_total, n1, n2))
            with ctx.focus():
                ctx.exact(
                    ctx.symm(
                        ctx.mp(ctx.mp(s.use(ctx, eval_upto_stable, hr, p_t, x0, n1, n2), h1), h12)
                    )
                )
            with ctx.focus():
                ctx.exact(
                    ctx.mp(ctx.mp(s.use(ctx, eval_upto_stable, hr, p_t, x0, n2, n1), h2), h21)
                )
        return h

    def _rel_at(p_t: Term, y_t: Term) -> Prop:
        res = rel(p_t, y_t)
        assert isinstance(res, Prop)
        return res

    huc = ctx.have(
        ForAll(
            pv,
            Exists(
                yv,
                And(
                    _rel_at(pv, yv),
                    ForAll(zv, _rel_at(pv, zv) >> Eq(zv, yv)),
                ),
            ),
        )
    )
    with ctx.focus():
        p0 = ctx.intro()
        hip, hnip = ctx.cases(ctx.thm(em, {EM_P: is_poly(s.zero, p0)}))
        with ctx.focus():  # is_poly(p0)
            n0, hn0 = ctx.obtain(hip)
            v0 = poly_eval_upto(s.add, s.mul, s.zero, s.one, p0, x0, n0)
            ctx.exists(v0)
            ctx.split()
            with ctx.focus():
                ctx.left()
                ctx.exists(n0)
                ctx.exact(ctx.and_intro(hn0, ctx.refl(v0)))
            with ctx.focus():
                z0 = ctx.intro()
                hz = ctx.intro()
                hev, hno = ctx.cases(hz)
                with ctx.focus():
                    n1, hn1_pair = ctx.obtain(hev)
                    ctx.exact(
                        ctx.trans(
                            ctx.and_right(hn1_pair),
                            _eval_unique(p0, n1, ctx.and_left(hn1_pair), n0, hn0),
                        )
                    )
                with ctx.focus():
                    ctx.exact(ctx.absurd(ctx.mp(ctx.and_left(hno), hip), Eq(z0, v0)))
        with ctx.focus():  # ¬is_poly(p0)
            ctx.exists(s.zero)
            ctx.split()
            with ctx.focus():
                ctx.right()
                ctx.exact(ctx.and_intro(hnip, ctx.refl(s.zero)))
            with ctx.focus():
                z0 = ctx.intro()
                hz = ctx.intro()
                hev, hno = ctx.cases(hz)
                with ctx.focus():
                    n1, hn1_pair = ctx.obtain(hev)
                    hip_bad = ctx.have(is_poly(s.zero, p0))
                    with ctx.focus():
                        ctx.exists(n1)
                        ctx.exact(ctx.and_left(hn1_pair))
                    ctx.exact(ctx.absurd(ctx.mp(hnip, hip_bad), Eq(z0, s.zero)))
                with ctx.focus():
                    ctx.exact(ctx.and_right(hno))

    ev0, hev0 = ctx.obtain(ctx.mp(_spec(ctx, unique_choice, rel, sorts={"A": PA, "B": A}), huc))
    # Derive the agreement lemma: has_support(p, n) → ev0(p) = eval_upto(p, x0, n)
    hagree = ctx.have(
        ForAll(
            [p, n],
            has_support(s.zero, p, n)
            >> Eq(_app(ev0, p), poly_eval_upto(s.add, s.mul, s.zero, s.one, p, x0, n)),
        )
    )
    with ctx.focus():
        p0, n0 = ctx.intro(), ctx.intro()
        hn0 = ctx.intro()
        hrel = ctx.spec(hev0, p0)
        he1, hno = ctx.cases(hrel)
        with ctx.focus():
            n1, hn1_pair = ctx.obtain(he1)
            ctx.exact(
                ctx.trans(
                    ctx.and_right(hn1_pair),
                    _eval_unique(p0, n1, ctx.and_left(hn1_pair), n0, hn0),
                )
            )
        with ctx.focus():
            hip = ctx.have(is_poly(s.zero, p0))
            with ctx.focus():
                ctx.exists(n0)
                ctx.exact(hn0)
            ctx.exact(
                ctx.absurd(
                    ctx.mp(ctx.and_left(hno), hip),
                    Eq(_app(ev0, p0), poly_eval_upto(s.add, s.mul, s.zero, s.one, p0, x0, n0)),
                )
            )

    ctx.exists(ev0)
    ctx.split()
    with ctx.focus():
        ctx.exact(hagree)
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.split()
            with ctx.focus():  # ev(0) = 0
                ctx.rewrite(
                    ctx.mp(
                        ctx.spec(hagree, poly_zero(s.zero), N.zero),
                        _spec(ctx, has_support_zero, s.zero, sorts={"A": A}),
                    )
                )
                f0 = Lam(
                    i, _app2(s.mul, _app(poly_zero(s.zero), i), BN.cpow[A](s.mul, s.one, x0, i))
                )
                ctx.exact(_spec(ctx, bigop_range_zero, s.add, s.zero, f0, sorts={"C": A}))
            with ctx.focus():
                ctx.split()
                with ctx.focus():  # ev(1) = 1
                    ctx.rewrite(
                        ctx.mp(
                            ctx.spec(hagree, poly_one(s.zero, s.one), one_n),
                            _spec(ctx, has_support_C, s.zero, s.one, sorts={"A": A}),
                        )
                    )
                    ctx.exact(s.use(ctx, eval_upto_C, hr, s.one, x0))
                with ctx.focus():  # ev(X) = x0
                    ctx.rewrite(
                        ctx.mp(
                            ctx.spec(hagree, poly_X(s.zero, s.one), N.succ(one_n)),
                            _spec(ctx, has_support_X, s.zero, s.one, sorts={"A": A}),
                        )
                    )
                    ctx.exact(s.use(ctx, eval_upto_X, hr, x0))
        with ctx.focus():
            ctx.split()
            with ctx.focus():  # ev(p + q) = ev(p) + ev(q)
                p0, q0 = ctx.intro(), ctx.intro()
                hp, hq = ctx.intro(), ctx.intro()
                n0, hn = ctx.obtain(hp)
                m0, hm = ctx.obtain(hq)
                hadd_sup = ctx.mp(ctx.mp(s.use(ctx, has_support_add, hr, p0, q0, n0, m0), hn), hm)
                ctx.rewrite(
                    ctx.mp(ctx.spec(hagree, poly_add(s.add, p0, q0), N.add(n0, m0)), hadd_sup)
                )
                ctx.rewrite(s.use(ctx, eval_upto_add, hr, p0, q0, x0, N.add(n0, m0)))
                hn_le = ctx.have(NO.le(n0, N.add(n0, m0)))
                with ctx.focus():
                    ctx.exists(m0)
                    ctx.rfl()
                hm_le = ctx.have(NO.le(m0, N.add(n0, m0)))
                with ctx.focus():
                    ctx.exists(n0)
                    ctx.exact(_spec(ctx, N.add_comm, m0, n0))
                ctx.rewrite(
                    ctx.mp(
                        ctx.mp(s.use(ctx, eval_upto_stable, hr, p0, x0, n0, N.add(n0, m0)), hn),
                        hn_le,
                    )
                )
                ctx.rewrite(
                    ctx.mp(
                        ctx.mp(s.use(ctx, eval_upto_stable, hr, q0, x0, m0, N.add(n0, m0)), hm),
                        hm_le,
                    )
                )
                ctx.rewrite(ctx.mp(ctx.spec(hagree, p0, n0), hn))
                ctx.rewrite(ctx.mp(ctx.spec(hagree, q0, m0), hm))
                ctx.rfl()
            with ctx.focus():  # ev(p · q) = ev(p) · ev(q)
                p0, q0 = ctx.intro(), ctx.intro()
                hp, hq = ctx.intro(), ctx.intro()
                n0, hn = ctx.obtain(hp)
                m0, hm = ctx.obtain(hq)
                hmul_sup = ctx.mp(ctx.mp(s.use(ctx, has_support_mul, hr, p0, q0, n0, m0), hn), hm)
                ctx.rewrite(
                    ctx.mp(
                        ctx.spec(hagree, poly_mul(s.add, s.mul, s.zero, p0, q0), N.add(n0, m0)),
                        hmul_sup,
                    )
                )
                ctx.rewrite(
                    ctx.mp(ctx.mp(s.use(ctx, eval_upto_mul, hr, n0, m0, p0, q0, x0), hn), hm)
                )
                ctx.rewrite(ctx.mp(ctx.spec(hagree, p0, n0), hn))
                ctx.rewrite(ctx.mp(ctx.spec(hagree, q0, m0), hm))
                ctx.rfl()


# --- composition and formal derivative -------------------------------------------------


@poly.theorem
def poly_comp_eval() -> Prop:
    """`has_support(q, m) → evals_to(comp_upto(p, q, n), x, eval_upto(p, eval_upto(q, x, m), n))`."""
    return R.forall(
        ForAll(
            [n, m, p, q, x],
            has_support(R.zero, q, m)
            >> evals_to(
                R.add,
                R.mul,
                R.zero,
                R.one,
                poly_comp_upto(R.add, R.mul, R.zero, R.one, p, q, n),
                x,
                poly_eval_upto(
                    R.add,
                    R.mul,
                    R.zero,
                    R.one,
                    p,
                    poly_eval_upto(R.add, R.mul, R.zero, R.one, q, x, m),
                    n,
                ),
            ),
        )
    )


@poly.proof(poly_comp_eval)
def _prove_poly_comp_eval(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    padd, pmul, pzero, pone, _pneg = poly_ring_ops(s)
    hpr = s.use(ctx, poly_is_comm_ring, hr)
    phmon = ctx.and_left(_add_cm(ctx, hpr))
    pb_succ = ctx.mp(_spec(ctx, bigop_range_succ, padd, pzero, sorts={"C": PA}), phmon)
    ahmon = ctx.and_left(_add_cm(ctx, hr))
    ab_succ = ctx.mp(_spec(ctx, bigop_range_succ, s.add, s.zero, sorts={"C": A}), ahmon)

    ctx.induction()
    with ctx.focus():  # n = 0
        m0, p0, q0, x0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
        ctx.intro()  # hq unused
        cf = Lam(
            Var("_ci", Nat),
            poly_smul(
                s.mul, _app(p0, Var("_ci", Nat)), BN.cpow[PA](pmul, pone, q0, Var("_ci", Nat))
            ),
        )
        hbz = _spec(ctx, bigop_range_zero, padd, pzero, cf, sorts={"C": PA})
        ctx.exists(N.zero)
        ctx.split()
        with ctx.focus():
            k0 = ctx.intro()
            ctx.intro()
            ctx.exact(ctx.congr(hbz, (Var("_cp", PA), _app(Var("_cp", PA), k0))))
        with ctx.focus():
            evq = poly_eval_upto(s.add, s.mul, s.zero, s.one, q0, x0, m0)
            ef1 = Lam(
                Var("_ei", Nat),
                _app2(
                    s.mul, _app(p0, Var("_ei", Nat)), BN.cpow[A](s.mul, s.one, evq, Var("_ei", Nat))
                ),
            )
            ef2 = Lam(
                Var("_ei", Nat),
                _app2(
                    s.mul,
                    _app(
                        poly_comp_upto(s.add, s.mul, s.zero, s.one, p0, q0, N.zero), Var("_ei", Nat)
                    ),
                    BN.cpow[A](s.mul, s.one, x0, Var("_ei", Nat)),
                ),
            )
            ctx.rewrite(_spec(ctx, bigop_range_zero, s.add, s.zero, ef1, sorts={"C": A}))
            ctx.rewrite(_spec(ctx, bigop_range_zero, s.add, s.zero, ef2, sorts={"C": A}))
            ctx.rfl()
    with ctx.focus():  # n = S(n0)
        n0, ih = ctx.intro(), ctx.intro()
        m0, p0, q0, x0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
        hq = ctx.intro()
        evq = poly_eval_upto(s.add, s.mul, s.zero, s.one, q0, x0, m0)
        # First show q0^n0 evaluates to evq^n0
        hqpow = ctx.have(
            ForAll(
                k,
                evals_to(
                    s.add,
                    s.mul,
                    s.zero,
                    s.one,
                    BN.cpow[PA](pmul, pone, q0, k),
                    x0,
                    BN.cpow[A](s.mul, s.one, evq, k),
                ),
            )
        )
        with ctx.focus():
            ctx.induction()
            with ctx.focus():  # k = 0
                h0_ev = ctx.have(
                    evals_to(
                        s.add,
                        s.mul,
                        s.zero,
                        s.one,
                        pone,
                        x0,
                        BN.cpow[A](s.mul, s.one, evq, N.zero),
                    )
                )
                with ctx.focus():
                    ctx.rewrite(_spec(ctx, BN.cpow_zero, s.mul, s.one, evq, sorts={"A": A}))
                    ctx.exists(one_n)
                    ctx.split()
                    with ctx.focus():
                        ctx.exact(_spec(ctx, has_support_C, s.zero, s.one, sorts={"A": A}))
                    with ctx.focus():
                        ctx.exact(ctx.symm(s.use(ctx, eval_upto_C, hr, s.one, x0)))
                ctx.exact(
                    ctx.subst(
                        ctx.symm(_spec(ctx, BN.cpow_zero, pmul, pone, q0, sorts={"A": PA})),
                        h0_ev,
                        (
                            Var("_cp", PA),
                            evals_to(
                                s.add,
                                s.mul,
                                s.zero,
                                s.one,
                                Var("_cp", PA),
                                x0,
                                BN.cpow[A](s.mul, s.one, evq, N.zero),
                            ),
                        ),
                    )
                )
            with ctx.focus():  # k = S(k0)
                k0, ihk = ctx.intro(), ctx.intro()
                d_k, hdk_pair = ctx.obtain(ihk)
                hdk_sup, hdk_ev = ctx.and_left(hdk_pair), ctx.and_right(hdk_pair)
                hs_ev = ctx.have(
                    evals_to(
                        s.add,
                        s.mul,
                        s.zero,
                        s.one,
                        poly_mul(s.add, s.mul, s.zero, q0, BN.cpow[PA](pmul, pone, q0, k0)),
                        x0,
                        BN.cpow[A](s.mul, s.one, evq, N.succ(k0)),
                    )
                )
                with ctx.focus():
                    ctx.rewrite(_spec(ctx, BN.cpow_succ, s.mul, s.one, evq, k0, sorts={"A": A}))
                    ctx.exists(N.add(m0, d_k))
                    ctx.split()
                    with ctx.focus():
                        ctx.exact(
                            ctx.mp(
                                ctx.mp(
                                    s.use(
                                        ctx,
                                        has_support_mul,
                                        hr,
                                        q0,
                                        BN.cpow[PA](pmul, pone, q0, k0),
                                        m0,
                                        d_k,
                                    ),
                                    hq,
                                ),
                                hdk_sup,
                            )
                        )
                    with ctx.focus():
                        ctx.rewrite(
                            ctx.mp(
                                ctx.mp(
                                    s.use(
                                        ctx,
                                        eval_upto_mul,
                                        hr,
                                        m0,
                                        d_k,
                                        q0,
                                        BN.cpow[PA](pmul, pone, q0, k0),
                                        x0,
                                    ),
                                    hq,
                                ),
                                hdk_sup,
                            )
                        )
                        ctx.rewrite(hdk_ev)
                        ctx.rfl()
                ctx.exact(
                    ctx.subst(
                        ctx.symm(_spec(ctx, BN.cpow_succ, pmul, pone, q0, k0, sorts={"A": PA})),
                        hs_ev,
                        (
                            Var("_cp", PA),
                            evals_to(
                                s.add,
                                s.mul,
                                s.zero,
                                s.one,
                                Var("_cp", PA),
                                x0,
                                BN.cpow[A](s.mul, s.one, evq, N.succ(k0)),
                            ),
                        ),
                    )
                )

        # Combine IH for range(n0) and term n0
        d1_v, hd1_pair = ctx.obtain(ctx.mp(ctx.spec(ih, m0, p0, q0, x0), hq))
        hd1_sup, hd1_ev = ctx.and_left(hd1_pair), ctx.and_right(hd1_pair)
        d2_v, hd2_pair = ctx.obtain(ctx.spec(hqpow, n0))
        hd2_sup, hd2_ev = ctx.and_left(hd2_pair), ctx.and_right(hd2_pair)

        cf = Lam(
            Var("_ci", Nat),
            poly_smul(
                s.mul, _app(p0, Var("_ci", Nat)), BN.cpow[PA](pmul, pone, q0, Var("_ci", Nat))
            ),
        )
        ef = Lam(
            Var("_ei", Nat),
            _app2(s.mul, _app(p0, Var("_ei", Nat)), BN.cpow[A](s.mul, s.one, evq, Var("_ei", Nat))),
        )
        comp_n0 = poly_comp_upto(s.add, s.mul, s.zero, s.one, p0, q0, n0)
        term_n0 = poly_smul(s.mul, _app(p0, n0), BN.cpow[PA](pmul, pone, q0, n0))
        hterm_sup = ctx.mp(
            s.use(ctx, has_support_smul, hr, _app(p0, n0), BN.cpow[PA](pmul, pone, q0, n0), d2_v),
            hd2_sup,
        )

        hb_step = ctx.spec(pb_succ, cf, n0)
        # Prove evals_to(comp_n0 + term_n0, ...), then substitute comp(S(n0)) = comp_n0 + term_n0
        hres = ctx.have(
            evals_to(
                s.add,
                s.mul,
                s.zero,
                s.one,
                poly_add(s.add, comp_n0, term_n0),
                x0,
                s.add(
                    poly_eval_upto(s.add, s.mul, s.zero, s.one, p0, evq, n0),
                    s.mul(_app(p0, n0), BN.cpow[A](s.mul, s.one, evq, n0)),
                ),
            )
        )
        with ctx.focus():
            ctx.exists(N.add(d1_v, d2_v))
            ctx.split()
            with ctx.focus():
                ctx.exact(
                    ctx.mp(
                        ctx.mp(
                            s.use(ctx, has_support_add, hr, comp_n0, term_n0, d1_v, d2_v), hd1_sup
                        ),
                        hterm_sup,
                    )
                )
            with ctx.focus():
                ctx.rewrite(s.use(ctx, eval_upto_add, hr, comp_n0, term_n0, x0, N.add(d1_v, d2_v)))
                hd1_le = ctx.have(NO.le(d1_v, N.add(d1_v, d2_v)))
                with ctx.focus():
                    ctx.exists(d2_v)
                    ctx.rfl()
                hd2_le = ctx.have(NO.le(d2_v, N.add(d1_v, d2_v)))
                with ctx.focus():
                    ctx.exists(d1_v)
                    ctx.exact(_spec(ctx, N.add_comm, d2_v, d1_v))
                ctx.rewrite(
                    ctx.mp(
                        ctx.mp(
                            s.use(ctx, eval_upto_stable, hr, comp_n0, x0, d1_v, N.add(d1_v, d2_v)),
                            hd1_sup,
                        ),
                        hd1_le,
                    )
                )
                ctx.rewrite(
                    ctx.mp(
                        ctx.mp(
                            s.use(ctx, eval_upto_stable, hr, term_n0, x0, d2_v, N.add(d1_v, d2_v)),
                            hterm_sup,
                        ),
                        hd2_le,
                    )
                )
                ctx.rewrite(
                    s.use(
                        ctx,
                        eval_upto_smul,
                        hr,
                        _app(p0, n0),
                        BN.cpow[PA](pmul, pone, q0, n0),
                        x0,
                        d2_v,
                    )
                )
                ctx.rewrite(hd1_ev)
                ctx.rewrite(hd2_ev)
                ctx.rfl()
        ctx.rewrite(ctx.spec(ab_succ, ef, n0))
        ctx.exact(
            ctx.subst(
                ctx.symm(hb_step),
                hres,
                (
                    Var("_cp", PA),
                    evals_to(
                        s.add,
                        s.mul,
                        s.zero,
                        s.one,
                        Var("_cp", PA),
                        x0,
                        s.add(
                            poly_eval_upto(s.add, s.mul, s.zero, s.one, p0, evq, n0),
                            s.mul(_app(p0, n0), BN.cpow[A](s.mul, s.one, evq, n0)),
                        ),
                    ),
                ),
            )
        )


@poly.theorem
def poly_deriv_C() -> Prop:
    """`poly_deriv(poly_C(c)) = poly_zero`."""
    return R.forall(ForAll(c, Eq(poly_deriv(R.add, R.zero, poly_C(R.zero, c)), poly_zero(R.zero))))


@poly.proof(poly_deriv_C)
def _prove_poly_deriv_C(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    c0 = ctx.intro()
    k0 = _funext_poly(ctx, A, poly_deriv(s.add, s.zero, poly_C(s.zero, c0)), poly_zero(s.zero))
    _m, _ih = Var("_pm", Nat), Var("_pih", A)
    ctx.rewrite(_spec(ctx, _nat_rec_succ, c0, Lam([_m, _ih], s.zero), k0, sorts={"R": A}))
    hnsz = ctx.have(ForAll(m, Eq(BN.nsmul[A](s.add, s.zero, s.zero, m), s.zero)))
    with ctx.focus():
        ctx.induction()
        with ctx.focus():
            ctx.exact(_spec(ctx, BN.nsmul_zero, s.add, s.zero, s.zero, sorts={"A": A}))
        with ctx.focus():
            m1, ihm = ctx.intro(), ctx.intro()
            ctx.rewrite(_spec(ctx, BN.nsmul_succ, s.add, s.zero, s.zero, m1, sorts={"A": A}))
            ctx.rewrite(ihm)
            ctx.ring(using=hr)
    ctx.exact(ctx.spec(hnsz, N.succ(k0)))


@poly.theorem
def poly_deriv_X() -> Prop:
    """`poly_deriv(poly_X) = poly_one`."""
    return R.forall(Eq(poly_deriv(R.add, R.zero, poly_X(R.zero, R.one)), poly_one(R.zero, R.one)))


@poly.proof(poly_deriv_X)
def _prove_poly_deriv_X(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    ctx.apply(
        _spec(
            ctx,
            funext,
            poly_deriv(s.add, s.zero, poly_X(s.zero, s.one)),
            poly_one(s.zero, s.one),
            sorts={"A": Nat, "B": A},
        )
    )
    _m, _n, _ih1, _ih2 = Var("_pm", Nat), Var("_pn", Nat), Var("_pih1", A), Var("_pih2", A)
    inner_x = _nat_rec_a(A, s.one, Lam([_n, _ih2], s.zero), _m)
    step_x = Lam([_m, _ih1], inner_x)
    Lam([_m, _ih1], s.zero)
    ctx.induction()
    with ctx.focus():  # k = 0
        ctx.rewrite(_spec(ctx, _nat_rec_succ, s.zero, step_x, N.zero, sorts={"R": A}))
        ctx.rewrite(_spec(ctx, _nat_rec_zero, s.one, Lam([_n, _ih2], s.zero), sorts={"R": A}))
        ctx.rewrite(_spec(ctx, BN.nsmul_succ, s.add, s.zero, s.one, N.zero, sorts={"A": A}))
        ctx.rewrite(_spec(ctx, BN.nsmul_zero, s.add, s.zero, s.one, sorts={"A": A}))
        ctx.ring(using=hr)
    with ctx.focus():  # k = S(k0)
        k0 = ctx.intro()
        ctx.intro()
        ctx.rewrite(_spec(ctx, _nat_rec_succ, s.zero, step_x, N.succ(k0), sorts={"R": A}))
        ctx.rewrite(_spec(ctx, _nat_rec_succ, s.one, Lam([_n, _ih2], s.zero), k0, sorts={"R": A}))
        hnsz = ctx.have(ForAll(m, Eq(BN.nsmul[A](s.add, s.zero, s.zero, m), s.zero)))
        with ctx.focus():
            ctx.induction()
            with ctx.focus():
                ctx.exact(_spec(ctx, BN.nsmul_zero, s.add, s.zero, s.zero, sorts={"A": A}))
            with ctx.focus():
                m1, ihm = ctx.intro(), ctx.intro()
                ctx.rewrite(_spec(ctx, BN.nsmul_succ, s.add, s.zero, s.zero, m1, sorts={"A": A}))
                ctx.rewrite(ihm)
                ctx.ring(using=hr)
        ctx.exact(ctx.spec(hnsz, N.succ(N.succ(k0))))


@poly.theorem
def poly_deriv_add() -> Prop:
    """`poly_deriv(p + q) = poly_deriv(p) + poly_deriv(q)`."""
    return R.forall(
        ForAll(
            [p, q],
            Eq(
                poly_deriv(R.add, R.zero, poly_add(R.add, p, q)),
                poly_add(
                    R.add,
                    poly_deriv(R.add, R.zero, p),
                    poly_deriv(R.add, R.zero, q),
                ),
            ),
        )
    )


@poly.proof(poly_deriv_add)
def _prove_poly_deriv_add(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    p0, q0 = ctx.intro(), ctx.intro()
    k0 = _funext_poly(
        ctx,
        A,
        poly_deriv(s.add, s.zero, poly_add(s.add, p0, q0)),
        poly_add(s.add, poly_deriv(s.add, s.zero, p0), poly_deriv(s.add, s.zero, q0)),
    )
    hdist = ctx.have(
        ForAll(
            [m, a, b],
            Eq(
                BN.nsmul[A](s.add, s.zero, s.add(a, b), m),
                s.add(BN.nsmul[A](s.add, s.zero, a, m), BN.nsmul[A](s.add, s.zero, b, m)),
            ),
        )
    )
    with ctx.focus():
        ctx.induction()
        with ctx.focus():
            a0, b0 = ctx.intro(), ctx.intro()
            ctx.rewrite(_spec(ctx, BN.nsmul_zero, s.add, s.zero, s.add(a0, b0), sorts={"A": A}))
            ctx.rewrite(_spec(ctx, BN.nsmul_zero, s.add, s.zero, a0, sorts={"A": A}))
            ctx.rewrite(_spec(ctx, BN.nsmul_zero, s.add, s.zero, b0, sorts={"A": A}))
            ctx.ring(using=hr)
        with ctx.focus():
            m1, ihm = ctx.intro(), ctx.intro()
            a0, b0 = ctx.intro(), ctx.intro()
            ctx.rewrite(_spec(ctx, BN.nsmul_succ, s.add, s.zero, s.add(a0, b0), m1, sorts={"A": A}))
            ctx.rewrite(_spec(ctx, BN.nsmul_succ, s.add, s.zero, a0, m1, sorts={"A": A}))
            ctx.rewrite(_spec(ctx, BN.nsmul_succ, s.add, s.zero, b0, m1, sorts={"A": A}))
            ctx.rewrite(ctx.spec(ihm, a0, b0))
            ctx.ring(using=hr)
    ctx.exact(ctx.spec(hdist, N.succ(k0), _app(p0, N.succ(k0)), _app(q0, N.succ(k0))))


@poly.theorem
def poly_deriv_mul() -> Prop:
    """Leibniz product rule: `(p · q)' = p' · q + p · q'`."""
    return R.forall(
        ForAll(
            [p, q],
            Eq(
                poly_deriv(R.add, R.zero, poly_mul(R.add, R.mul, R.zero, p, q)),
                poly_add(
                    R.add,
                    poly_mul(R.add, R.mul, R.zero, poly_deriv(R.add, R.zero, p), q),
                    poly_mul(R.add, R.mul, R.zero, p, poly_deriv(R.add, R.zero, q)),
                ),
            ),
        )
    )


@poly.proof(poly_deriv_mul)
def _prove_poly_deriv_mul(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    p0, q0 = ctx.intro(), ctx.intro()
    lhs = poly_deriv(s.add, s.zero, poly_mul(s.add, s.mul, s.zero, p0, q0))
    rhs = poly_add(
        s.add,
        poly_mul(s.add, s.mul, s.zero, poly_deriv(s.add, s.zero, p0), q0),
        poly_mul(s.add, s.mul, s.zero, p0, poly_deriv(s.add, s.zero, q0)),
    )
    k0 = _funext_poly(ctx, A, lhs, rhs)
    hcm = _add_cm(ctx, hr)
    hmon = ctx.and_left(hcm)
    hcs = _comm_semiring_of(ctx, s, hr)

    # Helper: nsmul(add, zero, bigop(f, xs), m) = bigop(λi. nsmul(add, zero, f(i), m), xs)
    # Using nsmul(x, m) = nsmul(1, m) · x and bigop_mul_left!
    hnsmul_one_mul = ctx.have(
        ForAll(
            [m, a],
            Eq(BN.nsmul[A](s.add, s.zero, a, m), s.mul(BN.nsmul[A](s.add, s.zero, s.one, m), a)),
        )
    )
    with ctx.focus():
        ctx.induction()
        with ctx.focus():
            a0 = ctx.intro()
            ctx.rewrite(_spec(ctx, BN.nsmul_zero, s.add, s.zero, a0, sorts={"A": A}))
            ctx.rewrite(_spec(ctx, BN.nsmul_zero, s.add, s.zero, s.one, sorts={"A": A}))
            ctx.ring(using=hr)
        with ctx.focus():
            m1, ihm = ctx.intro(), ctx.intro()
            a0 = ctx.intro()
            ctx.rewrite(_spec(ctx, BN.nsmul_succ, s.add, s.zero, a0, m1, sorts={"A": A}))
            ctx.rewrite(_spec(ctx, BN.nsmul_succ, s.add, s.zero, s.one, m1, sorts={"A": A}))
            ctx.rewrite(ctx.spec(ihm, a0))
            ctx.ring(using=hr)

    rk1 = range_list(N.succ(N.succ(k0)))
    rk = range_list(N.succ(k0))
    f_pq = Lam(i, _app2(s.mul, _app(p0, i), _app(q0, M.sub(N.succ(k0), i))))

    ctx.rewrite(ctx.spec(hnsmul_one_mul, N.succ(k0), bigop[Nat, A](s.add, s.zero, f_pq, rk1)))
    ctx.rewrite(
        ctx.spec(
            ctx.mp(_spec(ctx, BN.bigop_mul_left, *s.ops[:4], sorts={"A": A}), hcs),
            BN.nsmul[A](s.add, s.zero, s.one, N.succ(k0)),
            f_pq,
            rk1,
        )
    )

    # Split (k0 + 1) = i + (k0 + 1 - i) inside the sum
    f1 = Lam(
        i, _app2(s.mul, BN.nsmul[A](s.add, s.zero, _app(p0, i), i), _app(q0, M.sub(N.succ(k0), i)))
    )
    f2 = Lam(
        i,
        _app2(
            s.mul,
            _app(p0, i),
            BN.nsmul[A](s.add, s.zero, _app(q0, M.sub(N.succ(k0), i)), M.sub(N.succ(k0), i)),
        ),
    )

    hsplit = ctx.have(
        Eq(
            bigop[Nat, A](
                s.add,
                s.zero,
                Lam(i, s.mul(BN.nsmul[A](s.add, s.zero, s.one, N.succ(k0)), _app(f_pq, i))),
                rk1,
            ),
            s.add(bigop[Nat, A](s.add, s.zero, f1, rk1), bigop[Nat, A](s.add, s.zero, f2, rk1)),
        )
    )
    with ctx.focus():
        ctx.rewrite(
            ctx.spec(
                ctx.mp(_spec(ctx, bigop_op, s.add, s.zero, sorts={"A": Nat, "B": A}), hcm),
                f1,
                f2,
                rk1,
            ),
            reverse=True,
        )
        ctx.apply(
            _spec(
                ctx,
                bigop_congr,
                s.add,
                s.zero,
                Lam(i, s.mul(BN.nsmul[A](s.add, s.zero, s.one, N.succ(k0)), _app(f_pq, i))),
                Lam(i, s.add(_app(f1, i), _app(f2, i))),
                rk1,
                sorts={"A": Nat, "B": A},
            )
        )
        i0 = ctx.intro()
        hi_mem = ctx.intro()
        hi_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, N.succ(N.succ(k0)), i0)), hi_mem)
        hi_le = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, i0, N.succ(k0)), hi_lt)
        # i0 + (S(k0) - i0) = S(k0)
        hadd_sk = ctx.trans(
            _spec(ctx, N.add_comm, i0, M.sub(N.succ(k0), i0)),
            ctx.mp(_spec(ctx, M.sub_add_cancel, i0, N.succ(k0)), hi_le),
        )
        hns_split = ctx.trans(
            ctx.congr(
                ctx.symm(hadd_sk),
                (Var("_x", Nat), BN.nsmul[A](s.add, s.zero, s.one, Var("_x", Nat))),
            ),
            ctx.spec(
                ctx.mp(_spec(ctx, BN.nsmul_add, *s.ops[:4], sorts={"A": A}), hcs),
                s.one,
                i0,
                M.sub(N.succ(k0), i0),
            ),
        )
        ctx.rewrite(hns_split)
        ctx.rewrite(ctx.spec(hnsmul_one_mul, i0, _app(p0, i0)))
        ctx.rewrite(
            ctx.spec(hnsmul_one_mul, M.sub(N.succ(k0), i0), _app(q0, M.sub(N.succ(k0), i0)))
        )
        ctx.ring(using=hr)

    ctx.rewrite(hsplit)

    # First sum: shift off i = 0 (which is 0) to get (p' · q)(k0)
    b_shift = ctx.mp(_spec(ctx, bigop_range_succ_shift, s.add, s.zero, sorts={"C": A}), hmon)
    b_succ = ctx.mp(_spec(ctx, bigop_range_succ, s.add, s.zero, sorts={"C": A}), hmon)

    hsum1 = ctx.have(
        Eq(
            bigop[Nat, A](s.add, s.zero, f1, rk1),
            _app(poly_mul(s.add, s.mul, s.zero, poly_deriv(s.add, s.zero, p0), q0), k0),
        )
    )
    with ctx.focus():
        ctx.rewrite(ctx.spec(b_shift, f1, N.succ(k0)))
        ctx.rewrite(_spec(ctx, BN.nsmul_zero, s.add, s.zero, _app(p0, N.zero), sorts={"A": A}))
        hcongr1 = ctx.have(
            Eq(
                bigop[Nat, A](s.add, s.zero, Lam(j, _app(f1, N.succ(j))), rk),
                _app(poly_mul(s.add, s.mul, s.zero, poly_deriv(s.add, s.zero, p0), q0), k0),
            )
        )
        with ctx.focus():
            ctx.apply(
                _spec(
                    ctx,
                    bigop_congr,
                    s.add,
                    s.zero,
                    Lam(j, _app(f1, N.succ(j))),
                    Lam(
                        j,
                        s.mul(
                            BN.nsmul[A](s.add, s.zero, _app(p0, N.succ(j)), N.succ(j)),
                            _app(q0, M.sub(k0, j)),
                        ),
                    ),
                    rk,
                    sorts={"A": Nat, "B": A},
                )
            )
            j0 = ctx.intro()
            ctx.intro()
            ctx.rewrite(_spec(ctx, M.succ_sub_succ, k0, j0))
            ctx.rfl()
        ctx.rewrite(hcongr1)
        ctx.ring(using=hr)

    # Second sum: peel off i = S(k0) (which is 0) to get (p · q')(k0)
    hsum2 = ctx.have(
        Eq(
            bigop[Nat, A](s.add, s.zero, f2, rk1),
            _app(poly_mul(s.add, s.mul, s.zero, p0, poly_deriv(s.add, s.zero, q0)), k0),
        )
    )
    with ctx.focus():
        ctx.rewrite(ctx.spec(b_succ, f2, N.succ(k0)))
        ctx.rewrite(_spec(ctx, M.sub_self, N.succ(k0)))
        ctx.rewrite(_spec(ctx, BN.nsmul_zero, s.add, s.zero, _app(q0, N.zero), sorts={"A": A}))
        hcongr2 = ctx.have(
            Eq(
                bigop[Nat, A](s.add, s.zero, f2, rk),
                _app(poly_mul(s.add, s.mul, s.zero, p0, poly_deriv(s.add, s.zero, q0)), k0),
            )
        )
        with ctx.focus():
            ctx.apply(
                _spec(
                    ctx,
                    bigop_congr,
                    s.add,
                    s.zero,
                    f2,
                    Lam(
                        i,
                        s.mul(
                            _app(p0, i),
                            BN.nsmul[A](
                                s.add, s.zero, _app(q0, N.succ(M.sub(k0, i))), N.succ(M.sub(k0, i))
                            ),
                        ),
                    ),
                    rk,
                    sorts={"A": Nat, "B": A},
                )
            )
            i0 = ctx.intro()
            hi_mem = ctx.intro()
            hi_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, N.succ(k0), i0)), hi_mem)
            # S(k0) - i0 = S(k0 - i0) via BN.sub_succ_of_lt (since i0 < S(k0))
            hsub_s = ctx.mp(_spec(ctx, BN.sub_succ_of_lt, i0, N.succ(k0)), hi_lt)
            hsub_s2 = ctx.trans(
                hsub_s,
                ctx.congr(
                    _spec(ctx, M.succ_sub_succ, k0, i0), (Var("_x", Nat), N.succ(Var("_x", Nat)))
                ),
            )
            ctx.rewrite(hsub_s2)
            ctx.rfl()
        ctx.rewrite(hcongr2)
        ctx.ring(using=hr)

    ctx.rewrite(hsum1)
    ctx.rewrite(hsum2)
    ctx.rfl()
