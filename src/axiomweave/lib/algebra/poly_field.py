"""Univariate polynomials over fields (`alg.poly_field`, M20).

Builds on `alg.poly` and `alg.field` to establish the field-level theory of
univariate polynomials:
- Integral domain & degree of product (`has_deg_mul`, `poly_mul_eq_zero`, `has_deg_X_sub_C`).
- Polynomial division with remainder and uniqueness (`poly_div_mod_exists`, `poly_div_mod_unique`).
- Remainder Theorem & Factor Theorem (`remainder_theorem`, `factor_theorem`).
- Euclidean algorithm / Bézout GCD (`poly_dvd`, `is_poly_gcd`, `poly_gcd_bezout`).
- Root count upper bound (`roots_card_le_deg` using `data.finset.nodup`).
"""

from axiomweave import (
    And,
    Eq,
    Exists,
    ForAll,
    Fun,
    Iff,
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
from axiomweave.lib.algebra import field as FL
from axiomweave.lib.algebra import poly as P
from axiomweave.lib.algebra.structures import CommMonoid, CommRing, Field
from axiomweave.lib.arithmetic import modular as M
from axiomweave.lib.arithmetic import order as NO
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.data.bigop import bigop
from axiomweave.lib.data.fin_bigop import (
    bigop_range_succ_shift,
    mem_range_iff,
    range_list,
)
from axiomweave.lib.data.finset import _mem_cons_iff, _nodup_cons_iff, nodup
from axiomweave.lib.data.list import List, cons, length, length_cons, length_nil, mem
from axiomweave.lib.hol.hol import funext
from axiomweave.lib.logic.classical import P as EM_P
from axiomweave.lib.logic.classical import em
from axiomweave.lib.numbers.quotient import chain

poly_field = Theory("alg.poly_field", imports=[P.poly, FL.field])

A = SortParam("A")
Nat = N.Nat
one_n = N.succ(N.zero)
PA = P.Poly(A)
F = Field.over(A)

a, b, c, r_el, v, x = (Var(name, A) for name in ("a", "b", "c", "r_el", "v", "x"))
p, q, r, g, q1, q2, r1, r2, d_p, u_p, v_p, c_p = (
    Var(name, PA)
    for name in ("p", "q", "r", "g", "q1", "q2", "r1", "r2", "d_p", "u_p", "v_p", "c_p")
)
d, d1, d2, dg, dr, i, k, m, n, s_n = (
    Var(name, Nat) for name in ("d", "d1", "d2", "dg", "dr", "i", "k", "m", "n", "s_n")
)
f_n = Var("f_n", Fun(Nat, A))
xs_a = Var("xs_a", List(A))

_, _nat_rec_zero, _nat_rec_succ = make_nat_rec(Nat, N.zero, N.succ)


def _app(fn: Term, arg: Term) -> Term:
    res = fn(arg)
    assert isinstance(res, Term)
    return res


def _app2(fn: Term, arg1: Term, arg2: Term) -> Term:
    res = fn(arg1, arg2)
    assert isinstance(res, Term)
    return res


def _ne(u: Term, w: Term) -> Prop:
    return Not(Eq(u, w))


def _spec(
    ctx: ProofContext, decl: object, *terms: Term, sorts: dict[str, Sort] | None = None
) -> Fact:
    thm = ctx.thm(decl, sorts=sorts) if sorts is not None else ctx.thm(decl)
    return ctx.spec(thm, *terms) if terms else thm


def _comm_ring_of(f: Field) -> CommRing:
    return CommRing(f.carrier, f.add, f.mul, f.zero, f.one, f.neg)


def _funext_poly(ctx: ProofContext, carrier: Sort, p1: Term, p2: Term) -> Term:
    ctx.apply(_spec(ctx, funext, p1, p2, sorts={"A": Nat, "B": carrier}))
    return ctx.intro()


def _poly_mul_neg(ctx: ProofContext, fl: Field, hr: Fact, p_t: Term, q_t: Term) -> Fact:
    """Prove `p · (-q) = -(p · q)` in `Poly(A)`."""
    s = _comm_ring_of(fl)
    h = ctx.have(
        Eq(
            P.poly_mul(fl.add, fl.mul, fl.zero, p_t, P.poly_neg(fl.neg, q_t)),
            P.poly_neg(fl.neg, P.poly_mul(fl.add, fl.mul, fl.zero, p_t, q_t)),
        )
    )
    with ctx.focus():
        k0 = _funext_poly(
            ctx,
            A,
            P.poly_mul(fl.add, fl.mul, fl.zero, p_t, P.poly_neg(fl.neg, q_t)),
            P.poly_neg(fl.neg, P.poly_mul(fl.add, fl.mul, fl.zero, p_t, q_t)),
        )
        hcs = P._comm_semiring_of(ctx, s, hr)
        f_pq = Lam(i, fl.mul(_app(p_t, i), _app(q_t, M.sub(k0, i))))
        hml = ctx.spec(
            ctx.mp(_spec(ctx, BN.bigop_mul_left, *s.ops[:4], sorts={"A": A}), hcs),
            fl.neg(fl.one),
            f_pq,
            range_list(N.succ(k0)),
        )
        hprem = ctx.have(
            ForAll(
                i,
                mem[Nat](i, range_list(N.succ(k0)))
                >> Eq(
                    fl.mul(_app(p_t, i), fl.neg(_app(q_t, M.sub(k0, i)))),
                    fl.mul(fl.neg(fl.one), _app(f_pq, i)),
                ),
            )
        )
        with ctx.focus():
            ctx.intro()
            ctx.intro()
            ctx.ring(using=hr)
        ctx.exact(
            chain(
                ctx,
                ctx.mp(
                    _spec(
                        ctx,
                        P.bigop_congr,
                        fl.add,
                        fl.zero,
                        Lam(i, fl.mul(_app(p_t, i), fl.neg(_app(q_t, M.sub(k0, i))))),
                        Lam(i, fl.mul(fl.neg(fl.one), _app(f_pq, i))),
                        range_list(N.succ(k0)),
                        sorts={"A": Nat, "B": A},
                    ),
                    hprem,
                ),
                ctx.symm(hml),
                ctx.ring_eq(
                    fl.mul(
                        fl.neg(fl.one),
                        bigop[Nat, A](fl.add, fl.zero, f_pq, range_list(N.succ(k0))),
                    ),
                    fl.neg(bigop[Nat, A](fl.add, fl.zero, f_pq, range_list(N.succ(k0)))),
                    using=hr,
                ),
            )
        )
    return h


def poly_sub(add_t: Term, neg_t: Term, p_t: Term, q_t: Term) -> Term:
    """`p - q := p + (-q)`."""
    return P.poly_add(add_t, p_t, P.poly_neg(neg_t, q_t))


def poly_lin(add_t: Term, neg_t: Term, zero_t: Term, one_t: Term, a_t: Term) -> Term:
    """Linear monic polynomial `X - C(a)`."""
    return poly_sub(add_t, neg_t, P.poly_X(zero_t, one_t), P.poly_C(zero_t, a_t))


def poly_monomial(zero_t: Term, c_t: Term, n_t: Term) -> Term:
    """Monomial `c · X^n`: `c` at index `n` and `0` elsewhere."""
    carrier = zero_t.sort
    kk = Var("_mk", Nat)
    return Lam(kk, P._ite_nat(carrier, M.eqb(kk, n_t), c_t, zero_t))


def poly_dvd(add_t: Term, mul_t: Term, zero_t: Term, p_t: Term, q_t: Term) -> Prop:
    """Polynomial divisibility `p | q := ∃k. is_poly(0, k) ∧ q = p · k`."""
    p_sort = p_t.sort
    kk = Var("_dk_p", p_sort)
    return Exists(
        kk,
        And(P.is_poly(zero_t, kk), Eq(q_t, P.poly_mul(add_t, mul_t, zero_t, p_t, kk))),
    )


def is_poly_gcd(add_t: Term, mul_t: Term, zero_t: Term, p_t: Term, q_t: Term, d_t: Term) -> Prop:
    """`d` is a greatest common divisor of `p` and `q` in `Poly(A)`."""
    p_sort = p_t.sort
    cc = Var("_gc", p_sort)
    return And(
        P.is_poly(zero_t, d_t),
        And(
            And(poly_dvd(add_t, mul_t, zero_t, d_t, p_t), poly_dvd(add_t, mul_t, zero_t, d_t, q_t)),
            ForAll(
                cc,
                P.is_poly(zero_t, cc)
                >> (
                    poly_dvd(add_t, mul_t, zero_t, cc, p_t)
                    >> (
                        poly_dvd(add_t, mul_t, zero_t, cc, q_t)
                        >> poly_dvd(add_t, mul_t, zero_t, cc, d_t)
                    )
                ),
            ),
        ),
    )


# --- single-term sum helper ------------------------------------------------------------


@poly_field.theorem
def bigop_range_single() -> Prop:
    """If `d < n` and `f(i) = id` for all `i < n` with `i ≠ d`, then `Σ_{range(n)} f = f(d)`."""
    cm = CommMonoid.over(A)
    return cm.forall(
        ForAll(
            [d, n, f_n],
            NO.lt(d, n)
            >> (
                ForAll(i, NO.lt(i, n) >> (_ne(i, d) >> Eq(_app(f_n, i), cm.one)))
                >> Eq(bigop[Nat, A](cm.mul, cm.one, f_n, range_list(n)), _app(f_n, d))
            ),
        )
    )


@poly_field.proof(bigop_range_single)
def _prove_bigop_range_single(ctx: ProofContext) -> None:
    op0, id0 = ctx.intro(), ctx.intro()
    hcm = ctx.intro()
    hmon = ctx.and_left(hcm)
    hlid = ctx.and_right(ctx.and_left(hmon))
    hrid = ctx.and_right(hmon)
    d0, n0, f0 = ctx.intro(), ctx.intro(), ctx.intro()
    hlt, hother = ctx.intro(), ctx.intro()
    # S(d0) + m0 = n0 → d0 + S(m0) = n0
    m0, hm = ctx.obtain(hlt)
    hsplit = chain(
        ctx,
        ctx.symm(hm),
        _spec(ctx, N.succ_add, d0, m0),
        ctx.symm(_spec(ctx, N.add_succ, d0, m0)),
    )
    ctx.rewrite(hsplit)
    ctx.rewrite(
        ctx.spec(
            ctx.mp(_spec(ctx, P.bigop_range_add, op0, id0, sorts={"A": A}), hcm),
            d0,
            N.succ(m0),
            f0,
        )
    )
    # Left sum over range(d0) is id0
    hleft = ctx.have(Eq(bigop[Nat, A](op0, id0, f0, range_list(d0)), id0))
    with ctx.focus():
        P._bigop_zero_step(ctx, op0, id0, hmon, f0, range_list(d0))
        i0 = ctx.intro()
        hi_mem = ctx.intro()
        hi_lt_d = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, d0, i0)), hi_mem)
        hi_lt_n = ctx.mp(ctx.mp(_spec(ctx, NO.lt_trans, i0, d0, n0), hi_lt_d), hlt)
        hi_ne_d = ctx.have(_ne(i0, d0))
        with ctx.focus():
            heq = ctx.intro()
            hbad = ctx.subst(heq, hi_lt_d, (Var("_x", Nat), NO.lt(Var("_x", Nat), d0)))
            ctx.exact(ctx.mp(_spec(ctx, NO.lt_irrefl, d0), hbad))
        ctx.exact(ctx.mp(ctx.mp(ctx.spec(hother, i0), hi_lt_n), hi_ne_d))
    ctx.rewrite(hleft)
    g0 = Lam(Var("t", Nat), _app(f0, N.add(d0, Var("t", Nat))))
    ctx.rewrite(ctx.spec(hlid, bigop[Nat, A](op0, id0, g0, range_list(N.succ(m0)))))
    # Peel t = 0 off range(S(m0))
    b_shift = ctx.mp(_spec(ctx, bigop_range_succ_shift, op0, id0, sorts={"C": A}), hmon)
    ctx.rewrite(ctx.spec(b_shift, g0, m0))
    ctx.rewrite(_spec(ctx, N.add_zero, d0))
    # Tail sum for t = S(j) is id0
    gtail = Lam(Var("k", Nat), _app(g0, N.succ(Var("k", Nat))))
    hright = ctx.have(Eq(bigop[Nat, A](op0, id0, gtail, range_list(m0)), id0))
    with ctx.focus():
        P._bigop_zero_step(ctx, op0, id0, hmon, gtail, range_list(m0))
        j0 = ctx.intro()
        hj_mem = ctx.intro()
        hj_lt_m = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, m0, j0)), hj_mem)
        # d0 + S(j0) < n0
        hidx = N.add(d0, N.succ(j0))
        hidx_lt = ctx.have(NO.lt(hidx, n0))
        with ctx.focus():
            u0, hu = ctx.obtain(hj_lt_m)  # S(j0) + u0 = m0
            ctx.exists(u0)
            ctx.rewrite(hm, reverse=True)
            ctx.rewrite(hu, reverse=True)
            ctx.ring()
        hidx_ne = ctx.have(_ne(hidx, d0))
        with ctx.focus():
            heq = ctx.intro()
            hsz = ctx.mp(_spec(ctx, NO.add_eq_self, d0, N.succ(j0)), heq)
            ctx.exact(ctx.mp(_spec(ctx, N.succ_ne_zero, j0), hsz))
        ctx.exact(ctx.mp(ctx.mp(ctx.spec(hother, hidx), hidx_lt), hidx_ne))
    ctx.rewrite(hright)
    ctx.exact(ctx.spec(hrid, _app(f0, d0)))


# --- integral domain and degree of product ---------------------------------------------


@poly_field.theorem
def has_deg_mul() -> Prop:
    """Over a field, `has_deg(p, d1) → has_deg(q, d2) → has_deg(p · q, d1 + d2)`."""
    return F.forall(
        ForAll(
            [p, q, d1, d2],
            P.has_deg(F.zero, p, d1)
            >> (
                P.has_deg(F.zero, q, d2)
                >> P.has_deg(F.zero, P.poly_mul(F.add, F.mul, F.zero, p, q), N.add(d1, d2))
            ),
        )
    )


@poly_field.proof(has_deg_mul)
def _prove_has_deg_mul(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    hr = ctx.and_left(hf)
    _comm_ring_of(fl)
    p0, q0, d1_0, d2_0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hp, hq = ctx.intro(), ctx.intro()
    hp_ne, hp_gt = ctx.and_left(hp), ctx.and_right(hp)
    hq_ne, hq_gt = ctx.and_left(hq), ctx.and_right(hq)
    hcm = P._add_cm(ctx, hr)
    hmon = ctx.and_left(hcm)

    ctx.split()
    with ctx.focus():  # (p · q)(d1 + d2) = p(d1) · q(d2) ≠ 0
        f0 = Lam(i, _app2(fl.mul, _app(p0, i), _app(q0, M.sub(N.add(d1_0, d2_0), i))))
        hd1_lt = ctx.have(NO.lt(d1_0, N.succ(N.add(d1_0, d2_0))))
        with ctx.focus():
            ctx.exists(d2_0)
            ctx.ring()
        hsingle = ctx.have(
            Eq(
                bigop[Nat, A](fl.add, fl.zero, f0, range_list(N.succ(N.add(d1_0, d2_0)))),
                _app(f0, d1_0),
            )
        )
        with ctx.focus():
            ctx.apply(
                ctx.mp(
                    ctx.spec(
                        ctx.mp(
                            _spec(ctx, bigop_range_single, fl.add, fl.zero, sorts={"A": A}), hcm
                        ),
                        d1_0,
                        N.succ(N.add(d1_0, d2_0)),
                        f0,
                    ),
                    hd1_lt,
                )
            )
            i0 = ctx.intro()
            ctx.intro()
            hi_ne = ctx.intro()
            h1, h2 = ctx.cases(_spec(ctx, NO.le_total, d1_0, i0))
            with ctx.focus():  # d1_0 ≤ i0, i0 ≠ d1_0 → d1_0 < i0 → p0(i0) = 0
                hlt_i, heq_i = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, d1_0, i0), h1))
                with ctx.focus():
                    ctx.rewrite(ctx.mp(ctx.spec(hp_gt, i0), hlt_i))
                    ctx.ring(using=hr)
                with ctx.focus():
                    ctx.exact(
                        ctx.absurd(
                            ctx.mp(hi_ne, ctx.symm(heq_i)),
                            Eq(_app(f0, i0), fl.zero),
                        )
                    )
            with ctx.focus():  # i0 ≤ d1_0, i0 ≠ d1_0 → i0 < d1_0 → d2_0 < (d1_0 + d2_0) - i0
                hlt_i, heq_i = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, i0, d1_0), h2))
                with ctx.focus():
                    u0, hu = ctx.obtain(hlt_i)  # S(i0) + u0 = d1_0
                    hd2_lt = ctx.have(NO.lt(d2_0, M.sub(N.add(d1_0, d2_0), i0)))
                    with ctx.focus():
                        ctx.exists(u0)
                        hsum = ctx.have(Eq(N.add(i0, N.add(N.succ(d2_0), u0)), N.add(d1_0, d2_0)))
                        with ctx.focus():
                            ctx.rewrite(hu, reverse=True)
                            ctx.ring()
                        ctx.exact(
                            ctx.trans(
                                ctx.symm(
                                    _spec(ctx, M.add_sub_cancel_left, N.add(N.succ(d2_0), u0), i0)
                                ),
                                ctx.congr(hsum, (Var("_x", Nat), M.sub(Var("_x", Nat), i0))),
                            )
                        )
                    ctx.rewrite(ctx.mp(ctx.spec(hq_gt, M.sub(N.add(d1_0, d2_0), i0)), hd2_lt))
                    ctx.ring(using=hr)
                with ctx.focus():
                    ctx.exact(ctx.absurd(ctx.mp(hi_ne, heq_i), Eq(_app(f0, i0), fl.zero)))

        hlead = ctx.trans(
            hsingle,
            ctx.congr(
                _spec(ctx, M.add_sub_cancel_left, d2_0, d1_0),
                (Var("_x", Nat), fl.mul(_app(p0, d1_0), _app(q0, Var("_x", Nat)))),
            ),
        )
        hz = ctx.intro()
        hmul_z = ctx.trans(ctx.symm(hlead), hz)
        hpa, hqb = ctx.cases(
            ctx.mp(fl.use(ctx, FL.mul_eq_zero, hf, _app(p0, d1_0), _app(q0, d2_0)), hmul_z)
        )
        with ctx.focus():
            ctx.exact(ctx.mp(hp_ne, hpa))
        with ctx.focus():
            ctx.exact(ctx.mp(hq_ne, hqb))
    with ctx.focus():  # k > d1 + d2 → (p · q)(k) = 0
        k0 = ctx.intro()
        hlt_k = ctx.intro()  # S(d1 + d2) ≤ k0
        f0 = Lam(i, _app2(fl.mul, _app(p0, i), _app(q0, M.sub(k0, i))))
        P._bigop_zero_step(ctx, fl.add, fl.zero, hmon, f0, range_list(N.succ(k0)))
        i0 = ctx.intro()
        ctx.intro()
        h1, h2 = ctx.cases(_spec(ctx, NO.le_total, N.succ(d1_0), i0))
        with ctx.focus():  # d1_0 < i0 → p0(i0) = 0
            ctx.rewrite(ctx.mp(ctx.spec(hp_gt, i0), h1))
            ctx.ring(using=hr)
        with ctx.focus():  # i0 ≤ S(d1_0) → either i0 = S(d1_0) or i0 ≤ d1_0
            hlt_i, heq_i = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, i0, N.succ(d1_0)), h2))
            with ctx.focus():  # i0 < S(d1_0) → i0 ≤ d1_0 → d2_0 < k0 - i0
                hi_le_d1 = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, i0, d1_0), hlt_i)
                u1, hu1 = ctx.obtain(hi_le_d1)  # i0 + u1 = d1_0
                u2, hu2 = ctx.obtain(hlt_k)  # S(d1_0 + d2_0) + u2 = k0
                hd2_lt = ctx.have(NO.lt(d2_0, M.sub(k0, i0)))
                with ctx.focus():
                    ctx.exists(N.add(u1, u2))
                    hsum = ctx.have(Eq(N.add(i0, N.add(N.succ(d2_0), N.add(u1, u2))), k0))
                    with ctx.focus():
                        ctx.rewrite(hu2, reverse=True)
                        ctx.rewrite(hu1, reverse=True)
                        ctx.ring()
                    ctx.exact(
                        ctx.trans(
                            ctx.symm(
                                _spec(
                                    ctx,
                                    M.add_sub_cancel_left,
                                    N.add(N.succ(d2_0), N.add(u1, u2)),
                                    i0,
                                )
                            ),
                            ctx.congr(hsum, (Var("_x", Nat), M.sub(Var("_x", Nat), i0))),
                        )
                    )
                ctx.rewrite(ctx.mp(ctx.spec(hq_gt, M.sub(k0, i0)), hd2_lt))
                ctx.ring(using=hr)
            with ctx.focus():  # i0 = S(d1_0) → d1_0 < i0 → p0(i0) = 0
                ctx.rewrite(heq_i)
                ctx.rewrite(ctx.mp(ctx.spec(hp_gt, N.succ(d1_0)), _spec(ctx, NO.lt_succ, d1_0)))
                ctx.ring(using=hr)


@poly_field.theorem
def poly_mul_eq_zero() -> Prop:
    """Over a field, `is_poly(p) → is_poly(q) → p · q = 0 → p = 0 ∨ q = 0`."""
    return F.forall(
        ForAll(
            [p, q],
            P.is_poly(F.zero, p)
            >> (
                P.is_poly(F.zero, q)
                >> (
                    Eq(P.poly_mul(F.add, F.mul, F.zero, p, q), P.poly_zero(F.zero))
                    >> Or(Eq(p, P.poly_zero(F.zero)), Eq(q, P.poly_zero(F.zero)))
                )
            ),
        )
    )


@poly_field.proof(poly_mul_eq_zero)
def _prove_poly_mul_eq_zero(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    p0, q0 = ctx.intro(), ctx.intro()
    hp, hq, hmul = ctx.intro(), ctx.intro(), ctx.intro()
    dp, hdp_u = ctx.obtain(
        ctx.mp(_spec(ctx, P.is_poly_nat_deg_exists_unique, fl.zero, p0, sorts={"A": A}), hp)
    )
    dq, hdq_u = ctx.obtain(
        ctx.mp(_spec(ctx, P.is_poly_nat_deg_exists_unique, fl.zero, q0, sorts={"A": A}), hq)
    )
    hpz, hpd = ctx.cases(ctx.and_left(hdp_u))
    with ctx.focus():
        ctx.left()
        ctx.exact(ctx.and_left(hpz))
    with ctx.focus():
        hqz, hqd = ctx.cases(ctx.and_left(hdq_u))
        with ctx.focus():
            ctx.right()
            ctx.exact(ctx.and_left(hqz))
        with ctx.focus():
            hdeg_pq = ctx.mp(ctx.mp(fl.use(ctx, has_deg_mul, hf, p0, q0, dp, dq), hpd), hqd)
            hpq_at = ctx.congr(hmul, (Var("_f", PA), _app(Var("_f", PA), N.add(dp, dq))))
            ctx.exact(
                ctx.absurd(
                    ctx.mp(ctx.and_left(hdeg_pq), hpq_at),
                    Or(Eq(p0, P.poly_zero(fl.zero)), Eq(q0, P.poly_zero(fl.zero))),
                )
            )


@poly_field.theorem
def has_deg_X_sub_C() -> Prop:
    """Over a field, `has_deg(0, X - C(a), 1)`."""
    return F.forall(ForAll(a, P.has_deg(F.zero, poly_lin(F.add, F.neg, F.zero, F.one, a), one_n)))


@poly_field.proof(has_deg_X_sub_C)
def _prove_has_deg_X_sub_C(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    hr = ctx.and_left(hf)
    hne01 = ctx.and_left(ctx.and_right(hf))  # 0 ≠ 1
    a0 = ctx.intro()
    _m, _n, _ih1, _ih2 = Var("_pm", Nat), Var("_pn", Nat), Var("_pih1", A), Var("_pih2", A)
    inner_x = P._nat_rec_a(A, fl.one, Lam([_n, _ih2], fl.zero), _m)
    step_x = Lam([_m, _ih1], inner_x)
    step_c = Lam([_m, _ih1], fl.zero)
    ctx.split()
    with ctx.focus():  # (X - C(a))(1) = 1 + (-0) = 1 ≠ 0
        ctx.rewrite(_spec(ctx, _nat_rec_succ, fl.zero, step_x, N.zero, sorts={"R": A}))
        ctx.rewrite(_spec(ctx, _nat_rec_zero, fl.one, Lam([_n, _ih2], fl.zero), sorts={"R": A}))
        ctx.rewrite(_spec(ctx, _nat_rec_succ, a0, step_c, N.zero, sorts={"R": A}))
        hz = ctx.intro()
        h01 = ctx.trans(
            ctx.symm(hz),
            ctx.ring_eq(fl.add(fl.one, fl.neg(fl.zero)), fl.one, using=hr),
        )
        ctx.exact(ctx.mp(hne01, h01))
    with ctx.focus():  # k > 1 → (X - C(a))(k) = 0 + (-0) = 0
        k0 = ctx.intro()
        hlt = ctx.intro()  # 2 ≤ k0
        hx0 = ctx.mp(
            ctx.spec(_spec(ctx, P.has_support_X, fl.zero, fl.one, sorts={"A": A}), k0), hlt
        )
        h12 = ctx.have(NO.le(one_n, N.succ(one_n)))
        with ctx.focus():
            ctx.exists(one_n)
            ctx.ring()
        h1_le = ctx.mp(ctx.mp(_spec(ctx, NO.le_trans, one_n, N.succ(one_n), k0), h12), hlt)
        hc0 = ctx.mp(ctx.spec(_spec(ctx, P.has_support_C, fl.zero, a0, sorts={"A": A}), k0), h1_le)
        ctx.rewrite(hx0)
        ctx.rewrite(hc0)
        ctx.ring(using=hr)


# --- polynomial division over a field --------------------------------------------------


@poly_field.theorem
def monomial_mul_deg() -> Prop:
    """If `has_deg(g, dg)`, then `(monomial(c, s) · g)(s + dg) = c · g(dg)` and `0` for `k > s + dg`."""
    return F.forall(
        ForAll(
            [g, dg, c, s_n],
            P.has_deg(F.zero, g, dg)
            >> And(
                Eq(
                    _app(
                        P.poly_mul(F.add, F.mul, F.zero, poly_monomial(F.zero, c, s_n), g),
                        N.add(s_n, dg),
                    ),
                    F.mul(c, _app(g, dg)),
                ),
                ForAll(
                    k,
                    NO.lt(N.add(s_n, dg), k)
                    >> Eq(
                        _app(P.poly_mul(F.add, F.mul, F.zero, poly_monomial(F.zero, c, s_n), g), k),
                        F.zero,
                    ),
                ),
            ),
        )
    )


@poly_field.proof(monomial_mul_deg)
def _prove_monomial_mul_deg(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    hr = ctx.and_left(hf)
    g0, dg0, c0, s0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hg = ctx.intro()
    hg_gt = ctx.and_right(hg)
    hcm = P._add_cm(ctx, hr)
    hmon = ctx.and_left(hcm)
    mon_p = poly_monomial(fl.zero, c0, s0)
    _m, _ih = Var("_im", Nat), Var("_iih", A)

    def _mon_at_eq(k_t: Term, heq: Fact) -> Fact:
        heqb = ctx.mp(_spec(ctx, M.eqb_of_eq, k_t, s0), heq)
        return ctx.trans(
            ctx.congr(heqb, (Var("_x", Nat), P._ite_nat(A, Var("_x", Nat), c0, fl.zero))),
            _spec(ctx, _nat_rec_succ, fl.zero, Lam([_m, _ih], c0), N.zero, sorts={"R": A}),
        )

    def _mon_at_ne(k_t: Term, hne: Fact) -> Fact:
        heqb = ctx.mp(_spec(ctx, M.eqb_of_ne, k_t, s0), hne)
        return ctx.trans(
            ctx.congr(heqb, (Var("_x", Nat), P._ite_nat(A, Var("_x", Nat), c0, fl.zero))),
            _spec(ctx, _nat_rec_zero, fl.zero, Lam([_m, _ih], c0), sorts={"R": A}),
        )

    ctx.split()
    with ctx.focus():  # at s0 + dg0
        f0 = Lam(i, _app2(fl.mul, _app(mon_p, i), _app(g0, M.sub(N.add(s0, dg0), i))))
        hs_lt = ctx.have(NO.lt(s0, N.succ(N.add(s0, dg0))))
        with ctx.focus():
            ctx.exists(dg0)
            ctx.ring()
        hsingle = ctx.have(
            Eq(
                bigop[Nat, A](fl.add, fl.zero, f0, range_list(N.succ(N.add(s0, dg0)))),
                _app(f0, s0),
            )
        )
        with ctx.focus():
            ctx.apply(
                ctx.mp(
                    ctx.spec(
                        ctx.mp(
                            _spec(ctx, bigop_range_single, fl.add, fl.zero, sorts={"A": A}), hcm
                        ),
                        s0,
                        N.succ(N.add(s0, dg0)),
                        f0,
                    ),
                    hs_lt,
                )
            )
            i0 = ctx.intro()
            ctx.intro()
            hi_ne = ctx.intro()
            ctx.rewrite(_mon_at_ne(i0, hi_ne))
            ctx.ring(using=hr)
        ctx.rewrite(hsingle)
        ctx.rewrite(_mon_at_eq(s0, ctx.refl(s0)))
        ctx.rewrite(_spec(ctx, M.add_sub_cancel_left, dg0, s0))
        ctx.rfl()
    with ctx.focus():  # for k > s0 + dg0
        k0 = ctx.intro()
        hlt_k = ctx.intro()  # S(s0 + dg0) ≤ k0
        f0 = Lam(i, _app2(fl.mul, _app(mon_p, i), _app(g0, M.sub(k0, i))))
        P._bigop_zero_step(ctx, fl.add, fl.zero, hmon, f0, range_list(N.succ(k0)))
        i0 = ctx.intro()
        ctx.intro()
        heq, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(i0, s0)}))
        with ctx.focus():  # i0 = s0 → dg0 < k0 - s0 → g0(k0 - s0) = 0
            ctx.rewrite(heq)
            u0, hu = ctx.obtain(hlt_k)  # S(s0 + dg0) + u0 = k0
            hdg_lt = ctx.have(NO.lt(dg0, M.sub(k0, s0)))
            with ctx.focus():
                ctx.exists(u0)
                hsum = ctx.have(Eq(N.add(s0, N.add(N.succ(dg0), u0)), k0))
                with ctx.focus():
                    ctx.rewrite(hu, reverse=True)
                    ctx.ring()
                ctx.exact(
                    ctx.trans(
                        ctx.symm(_spec(ctx, M.add_sub_cancel_left, N.add(N.succ(dg0), u0), s0)),
                        ctx.congr(hsum, (Var("_x", Nat), M.sub(Var("_x", Nat), s0))),
                    )
                )
            ctx.rewrite(ctx.mp(ctx.spec(hg_gt, M.sub(k0, s0)), hdg_lt))
            ctx.ring(using=hr)
        with ctx.focus():  # i0 ≠ s0 → mon(i0) = 0
            ctx.rewrite(_mon_at_ne(i0, hne))
            ctx.ring(using=hr)


@poly_field.theorem
def poly_div_mod_bounded() -> Prop:
    """Division with remainder by induction on support bound `n` of `p`."""
    return F.forall(
        ForAll(
            [g, dg],
            P.has_deg(F.zero, g, dg)
            >> ForAll(
                [n, p],
                P.has_support(F.zero, p, n)
                >> Exists(
                    q,
                    Exists(
                        r,
                        And(
                            And(P.is_poly(F.zero, q), P.has_support(F.zero, r, dg)),
                            Eq(p, P.poly_add(F.add, P.poly_mul(F.add, F.mul, F.zero, g, q), r)),
                        ),
                    ),
                ),
            ),
        )
    )


@poly_field.proof(poly_div_mod_bounded)
def _prove_poly_div_mod_bounded(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    hr = ctx.and_left(hf)
    s = _comm_ring_of(fl)
    hinv = ctx.and_right(ctx.and_right(hf))
    g0, dg0 = ctx.intro(), ctx.intro()
    hg = ctx.intro()
    hg_ne = ctx.and_left(hg)
    pz = P.poly_zero(fl.zero)

    ctx.induction()
    with ctx.focus():  # n = 0 → p = 0
        p0 = ctx.intro()
        hsup = ctx.intro()
        hpz = ctx.have(Eq(p0, pz))
        with ctx.focus():
            k0 = _funext_poly(ctx, A, p0, pz)
            hz_le = ctx.have(NO.le(N.zero, k0))
            with ctx.focus():
                ctx.exists(k0)
                ctx.exact(_spec(ctx, N.zero_add, k0))
            ctx.exact(ctx.mp(ctx.spec(hsup, k0), hz_le))
        ctx.exists(pz)
        ctx.exists(pz)
        ctx.split()
        with ctx.focus():
            ctx.split()
            with ctx.focus():
                ctx.exists(N.zero)
                ctx.exact(_spec(ctx, P.has_support_zero, fl.zero, sorts={"A": A}))
            with ctx.focus():
                k0 = ctx.intro()
                ctx.intro()
                ctx.rfl()
        with ctx.focus():
            ctx.rewrite(hpz)
            k0 = _funext_poly(
                ctx, A, pz, P.poly_add(fl.add, P.poly_mul(fl.add, fl.mul, fl.zero, g0, pz), pz)
            )
            hmon = ctx.and_left(P._add_cm(ctx, hr))
            hgz = ctx.have(Eq(_app(P.poly_mul(fl.add, fl.mul, fl.zero, g0, pz), k0), fl.zero))
            with ctx.focus():
                P._bigop_zero_step(
                    ctx,
                    fl.add,
                    fl.zero,
                    hmon,
                    Lam(i, fl.mul(_app(g0, i), fl.zero)),
                    range_list(N.succ(k0)),
                )
                ctx.intro()
                ctx.intro()
                ctx.ring(using=hr)
            ctx.rewrite(hgz)
            ctx.ring(using=hr)
    with ctx.focus():  # n = S(n0)
        n0, ih = ctx.intro(), ctx.intro()
        p0 = ctx.intro()
        hsup = ctx.intro()
        heq0, _hne0 = ctx.cases(ctx.thm(em, {EM_P: Eq(_app(p0, n0), fl.zero)}))
        with ctx.focus():  # p0(n0) = 0 → has_support(p0, n0) → IH
            hsup_n0 = ctx.have(P.has_support(fl.zero, p0, n0))
            with ctx.focus():
                k0 = ctx.intro()
                hle = ctx.intro()
                hlt, hkeq = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, n0, k0), hle))
                with ctx.focus():
                    ctx.exact(ctx.mp(ctx.spec(hsup, k0), hlt))
                with ctx.focus():
                    ctx.rewrite(hkeq, reverse=True)
                    ctx.exact(heq0)
            ctx.exact(ctx.mp(ctx.spec(ih, p0), hsup_n0))
        with ctx.focus():  # p0(n0) ≠ 0
            h1, h2 = ctx.cases(_spec(ctx, NO.le_total, dg0, n0))
            with ctx.focus():  # dg0 ≤ n0: cancel leading term!
                s0, hs0 = ctx.obtain(h1)  # dg0 + s0 = n0
                hadd_eq = ctx.trans(_spec(ctx, N.add_comm, s0, dg0), hs0)  # s0 + dg0 = n0
                c0 = fl.mul(_app(p0, n0), fl.inv(_app(g0, dg0)))
                t_p = poly_monomial(fl.zero, c0, s0)
                tg = P.poly_mul(fl.add, fl.mul, fl.zero, t_p, g0)
                p_next = poly_sub(fl.add, fl.neg, p0, tg)
                hmd = ctx.mp(fl.use(ctx, monomial_mul_deg, hf, g0, dg0, c0, s0), hg)
                hmd_at, hmd_gt = ctx.and_left(hmd), ctx.and_right(hmd)
                # Show has_support(p_next, n0)
                hnext_sup = ctx.have(P.has_support(fl.zero, p_next, n0))
                with ctx.focus():
                    k0 = ctx.intro()
                    hle = ctx.intro()
                    hlt, hkeq = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, n0, k0), hle))
                    with ctx.focus():  # n0 < k0
                        ctx.rewrite(ctx.mp(ctx.spec(hsup, k0), hlt))
                        hlt_sd = ctx.subst(
                            ctx.symm(hadd_eq), hlt, (Var("_x", Nat), NO.lt(Var("_x", Nat), k0))
                        )
                        ctx.rewrite(ctx.mp(ctx.spec(hmd_gt, k0), hlt_sd))
                        ctx.ring(using=hr)
                    with ctx.focus():  # n0 = k0
                        ctx.rewrite(hkeq, reverse=True)
                        hlead = ctx.subst(
                            hadd_eq,
                            hmd_at,
                            (
                                Var("_x", Nat),
                                Eq(_app(tg, Var("_x", Nat)), fl.mul(c0, _app(g0, dg0))),
                            ),
                        )
                        ctx.rewrite(hlead)
                        hinv_g = ctx.mp(ctx.spec(hinv, _app(g0, dg0)), hg_ne)
                        ctx.exact(
                            chain(
                                ctx,
                                ctx.ring_eq(
                                    fl.add(
                                        _app(p0, n0),
                                        fl.neg(
                                            fl.mul(
                                                fl.mul(_app(p0, n0), fl.inv(_app(g0, dg0))),
                                                _app(g0, dg0),
                                            )
                                        ),
                                    ),
                                    fl.add(
                                        _app(p0, n0),
                                        fl.neg(
                                            fl.mul(
                                                _app(p0, n0),
                                                fl.mul(_app(g0, dg0), fl.inv(_app(g0, dg0))),
                                            )
                                        ),
                                    ),
                                    using=hr,
                                ),
                                ctx.congr(
                                    hinv_g,
                                    (
                                        Var("_v", A),
                                        fl.add(
                                            _app(p0, n0), fl.neg(fl.mul(_app(p0, n0), Var("_v", A)))
                                        ),
                                    ),
                                ),
                                ctx.ring_eq(
                                    fl.add(_app(p0, n0), fl.neg(fl.mul(_app(p0, n0), fl.one))),
                                    fl.zero,
                                    using=hr,
                                ),
                            )
                        )
                # Apply IH to p_next
                q_ih, hq_ex = ctx.obtain(ctx.mp(ctx.spec(ih, p_next), hnext_sup))
                r_ih, hr_pair = ctx.obtain(hq_ex)
                hqr_s, heq_next = ctx.and_left(hr_pair), ctx.and_right(hr_pair)
                hq_poly, hr_sup = ctx.and_left(hqr_s), ctx.and_right(hqr_s)
                # t_p has support S(s0)
                ht_poly = ctx.have(P.is_poly(fl.zero, t_p))
                with ctx.focus():
                    ctx.exists(N.succ(s0))
                    k0 = ctx.intro()
                    hle_k = ctx.intro()  # S(s0) ≤ k0 → k0 ≠ s0
                    hk_ne = ctx.have(_ne(k0, s0))
                    with ctx.focus():
                        heqk = ctx.intro()
                        hbad = ctx.subst(heqk, hle_k, (Var("_x", Nat), NO.lt(s0, Var("_x", Nat))))
                        ctx.exact(ctx.mp(_spec(ctx, NO.lt_irrefl, s0), hbad))
                    heqb = ctx.mp(_spec(ctx, M.eqb_of_ne, k0, s0), hk_ne)
                    _m, _ih = Var("_im", Nat), Var("_iih", A)
                    ctx.exact(
                        ctx.trans(
                            ctx.congr(
                                heqb, (Var("_x", Nat), P._ite_nat(A, Var("_x", Nat), c0, fl.zero))
                            ),
                            _spec(ctx, _nat_rec_zero, fl.zero, Lam([_m, _ih], c0), sorts={"R": A}),
                        )
                    )
                q_final = P.poly_add(fl.add, t_p, q_ih)
                ctx.exists(q_final)
                ctx.exists(r_ih)
                ctx.split()
                with ctx.focus():
                    ctx.split()
                    with ctx.focus():
                        nt, hnt = ctx.obtain(ht_poly)
                        nq, hnq = ctx.obtain(hq_poly)
                        ctx.exists(N.add(nt, nq))
                        ctx.exact(
                            ctx.mp(
                                ctx.mp(s.use(ctx, P.has_support_add, hr, t_p, q_ih, nt, nq), hnt),
                                hnq,
                            )
                        )
                    with ctx.focus():
                        ctx.exact(hr_sup)
                with ctx.focus():
                    # p0 = g0 · (t_p + q_ih) + r_ih from p0 - t_p·g0 = g0·q_ih + r_ih
                    hgt = s.use(ctx, P.poly_mul_comm, hr, g0, t_p)
                    hdist = s.use(ctx, P.poly_mul_add, hr, g0, t_p, q_ih)
                    k0 = _funext_poly(
                        ctx,
                        A,
                        p0,
                        P.poly_add(fl.add, P.poly_mul(fl.add, fl.mul, fl.zero, g0, q_final), r_ih),
                    )
                    ctx.rewrite(ctx.congr(hdist, (Var("_f", PA), _app(Var("_f", PA), k0))))
                    ctx.rewrite(ctx.congr(hgt, (Var("_f", PA), _app(Var("_f", PA), k0))))
                    hnext_k = ctx.congr(heq_next, (Var("_f", PA), _app(Var("_f", PA), k0)))
                    ctx.exact(
                        chain(
                            ctx,
                            ctx.ring_eq(
                                _app(p0, k0),
                                fl.add(_app(tg, k0), fl.add(_app(p0, k0), fl.neg(_app(tg, k0)))),
                                using=hr,
                            ),
                            ctx.congr(hnext_k, (Var("_v", A), fl.add(_app(tg, k0), Var("_v", A)))),
                            ctx.ring_eq(
                                fl.add(
                                    _app(tg, k0),
                                    fl.add(
                                        _app(P.poly_mul(fl.add, fl.mul, fl.zero, g0, q_ih), k0),
                                        _app(r_ih, k0),
                                    ),
                                ),
                                fl.add(
                                    fl.add(
                                        _app(tg, k0),
                                        _app(P.poly_mul(fl.add, fl.mul, fl.zero, g0, q_ih), k0),
                                    ),
                                    _app(r_ih, k0),
                                ),
                                using=hr,
                            ),
                        )
                    )
            with ctx.focus():  # n0 ≤ dg0 → if n0 = dg0 same as above, if n0 < dg0 then S(n0) ≤ dg0 so q = 0, r = p0
                hlt_d, heq_d = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, n0, dg0), h2))
                with ctx.focus():  # S(n0) ≤ dg0 → has_support(p0, dg0)
                    ctx.exists(pz)
                    ctx.exists(p0)
                    ctx.split()
                    with ctx.focus():
                        ctx.split()
                        with ctx.focus():
                            ctx.exists(N.zero)
                            ctx.exact(_spec(ctx, P.has_support_zero, fl.zero, sorts={"A": A}))
                        with ctx.focus():
                            ctx.exact(
                                ctx.mp(
                                    ctx.mp(
                                        _spec(
                                            ctx,
                                            P.has_support_mono,
                                            fl.zero,
                                            p0,
                                            N.succ(n0),
                                            dg0,
                                            sorts={"A": A},
                                        ),
                                        hsup,
                                    ),
                                    hlt_d,
                                )
                            )
                    with ctx.focus():
                        k0 = _funext_poly(
                            ctx,
                            A,
                            p0,
                            P.poly_add(fl.add, P.poly_mul(fl.add, fl.mul, fl.zero, g0, pz), p0),
                        )
                        hmon = ctx.and_left(P._add_cm(ctx, hr))
                        hgz = ctx.have(
                            Eq(_app(P.poly_mul(fl.add, fl.mul, fl.zero, g0, pz), k0), fl.zero)
                        )
                        with ctx.focus():
                            P._bigop_zero_step(
                                ctx,
                                fl.add,
                                fl.zero,
                                hmon,
                                Lam(i, fl.mul(_app(g0, i), fl.zero)),
                                range_list(N.succ(k0)),
                            )
                            ctx.intro()
                            ctx.intro()
                            ctx.ring(using=hr)
                        ctx.rewrite(hgz)
                        ctx.ring(using=hr)
                with ctx.focus():  # n0 = dg0: subtract C(p0(dg0)·g0(dg0)⁻¹)·g0!
                    c0 = fl.mul(_app(p0, n0), fl.inv(_app(g0, dg0)))
                    t_p = poly_monomial(fl.zero, c0, N.zero)
                    tg = P.poly_mul(fl.add, fl.mul, fl.zero, t_p, g0)
                    p_next = poly_sub(fl.add, fl.neg, p0, tg)
                    hmd = ctx.mp(fl.use(ctx, monomial_mul_deg, hf, g0, dg0, c0, N.zero), hg)
                    hmd_at, hmd_gt = ctx.and_left(hmd), ctx.and_right(hmd)
                    hadd_eq = ctx.trans(
                        _spec(ctx, N.zero_add, dg0), ctx.symm(heq_d)
                    )  # 0 + dg0 = n0
                    hnext_sup = ctx.have(P.has_support(fl.zero, p_next, n0))
                    with ctx.focus():
                        k0 = ctx.intro()
                        hle = ctx.intro()
                        hlt, hkeq = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, n0, k0), hle))
                        with ctx.focus():
                            ctx.rewrite(ctx.mp(ctx.spec(hsup, k0), hlt))
                            hlt_sd = ctx.subst(
                                ctx.symm(hadd_eq), hlt, (Var("_x", Nat), NO.lt(Var("_x", Nat), k0))
                            )
                            ctx.rewrite(ctx.mp(ctx.spec(hmd_gt, k0), hlt_sd))
                            ctx.ring(using=hr)
                        with ctx.focus():
                            ctx.rewrite(hkeq, reverse=True)
                            hlead = ctx.subst(
                                hadd_eq,
                                hmd_at,
                                (
                                    Var("_x", Nat),
                                    Eq(_app(tg, Var("_x", Nat)), fl.mul(c0, _app(g0, dg0))),
                                ),
                            )
                            ctx.rewrite(hlead)
                            hinv_g = ctx.mp(ctx.spec(hinv, _app(g0, dg0)), hg_ne)
                            ctx.exact(
                                chain(
                                    ctx,
                                    ctx.ring_eq(
                                        fl.add(
                                            _app(p0, n0),
                                            fl.neg(
                                                fl.mul(
                                                    fl.mul(_app(p0, n0), fl.inv(_app(g0, dg0))),
                                                    _app(g0, dg0),
                                                )
                                            ),
                                        ),
                                        fl.add(
                                            _app(p0, n0),
                                            fl.neg(
                                                fl.mul(
                                                    _app(p0, n0),
                                                    fl.mul(_app(g0, dg0), fl.inv(_app(g0, dg0))),
                                                )
                                            ),
                                        ),
                                        using=hr,
                                    ),
                                    ctx.congr(
                                        hinv_g,
                                        (
                                            Var("_v", A),
                                            fl.add(
                                                _app(p0, n0),
                                                fl.neg(fl.mul(_app(p0, n0), Var("_v", A))),
                                            ),
                                        ),
                                    ),
                                    ctx.ring_eq(
                                        fl.add(_app(p0, n0), fl.neg(fl.mul(_app(p0, n0), fl.one))),
                                        fl.zero,
                                        using=hr,
                                    ),
                                )
                            )
                    ctx.exists(t_p)
                    ctx.exists(p_next)
                    ctx.split()
                    with ctx.focus():
                        ctx.split()
                        with ctx.focus():
                            ctx.exists(one_n)
                            k0 = ctx.intro()
                            hle_k = ctx.intro()
                            hk_ne = ctx.have(_ne(k0, N.zero))
                            with ctx.focus():
                                heqk = ctx.intro()
                                hbad = ctx.subst(
                                    heqk, hle_k, (Var("_x", Nat), NO.lt(N.zero, Var("_x", Nat)))
                                )
                                ctx.exact(ctx.mp(_spec(ctx, NO.lt_irrefl, N.zero), hbad))
                            heqb = ctx.mp(_spec(ctx, M.eqb_of_ne, k0, N.zero), hk_ne)
                            _m, _ih = Var("_im", Nat), Var("_iih", A)
                            ctx.exact(
                                ctx.trans(
                                    ctx.congr(
                                        heqb,
                                        (
                                            Var("_x", Nat),
                                            P._ite_nat(A, Var("_x", Nat), c0, fl.zero),
                                        ),
                                    ),
                                    _spec(
                                        ctx,
                                        _nat_rec_zero,
                                        fl.zero,
                                        Lam([_m, _ih], c0),
                                        sorts={"R": A},
                                    ),
                                )
                            )
                        with ctx.focus():
                            ctx.exact(
                                ctx.subst(
                                    heq_d,
                                    hnext_sup,
                                    (
                                        Var("_x", Nat),
                                        P.has_support(fl.zero, p_next, Var("_x", Nat)),
                                    ),
                                )
                            )
                    with ctx.focus():
                        k0 = _funext_poly(
                            ctx,
                            A,
                            p0,
                            P.poly_add(
                                fl.add, P.poly_mul(fl.add, fl.mul, fl.zero, g0, t_p), p_next
                            ),
                        )
                        ctx.rewrite(
                            ctx.congr(
                                s.use(ctx, P.poly_mul_comm, hr, g0, t_p),
                                (Var("_f", PA), _app(Var("_f", PA), k0)),
                            )
                        )
                        ctx.ring(using=hr)


@poly_field.theorem
def poly_div_mod_exists() -> Prop:
    """Polynomial division over a field: for `g ≠ 0` (`has_deg(g, dg)`), `p = g · q + r`
    with `r = 0 ∨ deg(r) < dg`."""
    return F.forall(
        ForAll(
            [p, g, dg],
            P.is_poly(F.zero, p)
            >> (
                P.has_deg(F.zero, g, dg)
                >> Exists(
                    q,
                    Exists(
                        r,
                        And(
                            And(P.is_poly(F.zero, q), P.is_poly(F.zero, r)),
                            And(
                                Eq(p, P.poly_add(F.add, P.poly_mul(F.add, F.mul, F.zero, g, q), r)),
                                Or(
                                    Eq(r, P.poly_zero(F.zero)),
                                    ForAll(dr, P.has_deg(F.zero, r, dr) >> NO.lt(dr, dg)),
                                ),
                            ),
                        ),
                    ),
                )
            ),
        )
    )


@poly_field.proof(poly_div_mod_exists)
def _prove_poly_div_mod_exists(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    p0, g0, dg0 = ctx.intro(), ctx.intro(), ctx.intro()
    hp, hg = ctx.intro(), ctx.intro()
    n0, hn = ctx.obtain(hp)
    q0, hq_ex = ctx.obtain(
        ctx.mp(ctx.spec(ctx.mp(fl.use(ctx, poly_div_mod_bounded, hf, g0, dg0), hg), n0, p0), hn)
    )
    r0, hr_pair = ctx.obtain(hq_ex)
    hqr, heq = ctx.and_left(hr_pair), ctx.and_right(hr_pair)
    hq_poly, hr_sup = ctx.and_left(hqr), ctx.and_right(hqr)
    ctx.exists(q0)
    ctx.exists(r0)
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.exact(hq_poly)
        with ctx.focus():
            ctx.exists(dg0)
            ctx.exact(hr_sup)
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.exact(heq)
        with ctx.focus():
            ctx.right()
            dr0 = ctx.intro()
            hdr = ctx.intro()
            # has_support(r0, dg0) and r0(dr0) ≠ 0 → dr0 < dg0
            h1, h2 = ctx.cases(_spec(ctx, NO.le_total, dg0, dr0))
            with ctx.focus():  # dg0 ≤ dr0 → r0(dr0) = 0, contradiction
                ctx.exact(
                    ctx.absurd(
                        ctx.mp(ctx.and_left(hdr), ctx.mp(ctx.spec(hr_sup, dr0), h1)),
                        NO.lt(dr0, dg0),
                    )
                )
            with ctx.focus():  # dr0 ≤ dg0
                hlt, heq_d = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, dr0, dg0), h2))
                with ctx.focus():
                    ctx.exact(hlt)
                with ctx.focus():
                    hge = ctx.have(NO.le(dg0, dr0))
                    with ctx.focus():
                        ctx.exists(N.zero)
                        ctx.exact(ctx.trans(_spec(ctx, N.add_zero, dg0), ctx.symm(heq_d)))
                    ctx.exact(
                        ctx.absurd(
                            ctx.mp(ctx.and_left(hdr), ctx.mp(ctx.spec(hr_sup, dr0), hge)),
                            NO.lt(dr0, dg0),
                        )
                    )


@poly_field.theorem
def poly_div_mod_unique() -> Prop:
    """Uniqueness of quotient and remainder over a field."""
    return F.forall(
        ForAll(
            [g, dg, q1, r1, q2, r2],
            P.has_deg(F.zero, g, dg)
            >> (
                P.is_poly(F.zero, q1)
                >> (
                    P.is_poly(F.zero, q2)
                    >> (
                        P.has_support(F.zero, r1, dg)
                        >> (
                            P.has_support(F.zero, r2, dg)
                            >> (
                                Eq(
                                    P.poly_add(F.add, P.poly_mul(F.add, F.mul, F.zero, g, q1), r1),
                                    P.poly_add(F.add, P.poly_mul(F.add, F.mul, F.zero, g, q2), r2),
                                )
                                >> And(Eq(q1, q2), Eq(r1, r2))
                            )
                        )
                    )
                )
            ),
        )
    )


@poly_field.proof(poly_div_mod_unique)
def _prove_poly_div_mod_unique(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    hr = ctx.and_left(hf)
    s = _comm_ring_of(fl)
    g0, dg0, q1_0, r1_0, q2_0, r2_0 = (
        ctx.intro(),
        ctx.intro(),
        ctx.intro(),
        ctx.intro(),
        ctx.intro(),
        ctx.intro(),
    )
    hg, hq1, hq2, hr1, hr2, heq = (
        ctx.intro(),
        ctx.intro(),
        ctx.intro(),
        ctx.intro(),
        ctx.intro(),
        ctx.intro(),
    )
    dq_diff = poly_sub(fl.add, fl.neg, q1_0, q2_0)
    dr_diff = poly_sub(fl.add, fl.neg, r2_0, r1_0)
    # g0 · (q1 - q2) = r2 - r1
    hdiff_eq = ctx.have(Eq(P.poly_mul(fl.add, fl.mul, fl.zero, g0, dq_diff), dr_diff))
    with ctx.focus():
        ctx.rewrite(s.use(ctx, P.poly_mul_add, hr, g0, q1_0, P.poly_neg(fl.neg, q2_0)))
        hneg_m = _poly_mul_neg(ctx, fl, hr, g0, q2_0)
        k0 = _funext_poly(
            ctx,
            A,
            P.poly_add(
                fl.add,
                P.poly_mul(fl.add, fl.mul, fl.zero, g0, q1_0),
                P.poly_mul(fl.add, fl.mul, fl.zero, g0, P.poly_neg(fl.neg, q2_0)),
            ),
            dr_diff,
        )
        ctx.rewrite(ctx.congr(hneg_m, (Var("_f", PA), _app(Var("_f", PA), k0))))
        heq_k = ctx.congr(heq, (Var("_f", PA), _app(Var("_f", PA), k0)))
        gq1_k = _app(P.poly_mul(fl.add, fl.mul, fl.zero, g0, q1_0), k0)
        gq2_k = _app(P.poly_mul(fl.add, fl.mul, fl.zero, g0, q2_0), k0)
        ctx.exact(
            chain(
                ctx,
                ctx.ring_eq(
                    fl.add(gq1_k, fl.neg(gq2_k)),
                    fl.add(fl.add(gq1_k, _app(r1_0, k0)), fl.neg(fl.add(gq2_k, _app(r1_0, k0)))),
                    using=hr,
                ),
                ctx.congr(
                    heq_k,
                    (Var("_v", A), fl.add(Var("_v", A), fl.neg(fl.add(gq2_k, _app(r1_0, k0))))),
                ),
                ctx.ring_eq(
                    fl.add(fl.add(gq2_k, _app(r2_0, k0)), fl.neg(fl.add(gq2_k, _app(r1_0, k0)))),
                    fl.add(_app(r2_0, k0), fl.neg(_app(r1_0, k0))),
                    using=hr,
                ),
            )
        )

    # Show dq_diff = 0
    hq_eq = ctx.have(Eq(q1_0, q2_0))
    with ctx.focus():
        hdq_poly = ctx.have(P.is_poly(fl.zero, dq_diff))
        with ctx.focus():
            n1, hn1 = ctx.obtain(hq1)
            n2, hn2 = ctx.obtain(hq2)
            ctx.exists(N.add(n1, n2))
            ctx.exact(
                ctx.mp(
                    ctx.mp(
                        s.use(ctx, P.has_support_add, hr, q1_0, P.poly_neg(fl.neg, q2_0), n1, n2),
                        hn1,
                    ),
                    ctx.mp(s.use(ctx, P.has_support_neg, hr, q2_0, n2), hn2),
                )
            )
        dd, hdd_u = ctx.obtain(
            ctx.mp(
                _spec(ctx, P.is_poly_nat_deg_exists_unique, fl.zero, dq_diff, sorts={"A": A}),
                hdq_poly,
            )
        )
        hz, hdeg_dq = ctx.cases(ctx.and_left(hdd_u))
        with ctx.focus():  # dq_diff = 0 → q1 = q2
            k0 = _funext_poly(ctx, A, q1_0, q2_0)
            hdk = ctx.congr(ctx.and_left(hz), (Var("_f", PA), _app(Var("_f", PA), k0)))
            ctx.exact(
                chain(
                    ctx,
                    ctx.ring_eq(
                        _app(q1_0, k0),
                        fl.add(fl.add(_app(q1_0, k0), fl.neg(_app(q2_0, k0))), _app(q2_0, k0)),
                        using=hr,
                    ),
                    ctx.congr(hdk, (Var("_v", A), fl.add(Var("_v", A), _app(q2_0, k0)))),
                    ctx.ring_eq(fl.add(fl.zero, _app(q2_0, k0)), _app(q2_0, k0), using=hr),
                )
            )
        with ctx.focus():  # has_deg(dq_diff, dd) → has_deg(g0 · dq_diff, dg0 + dd), contradicts dr_diff(dg0 + dd) = 0
            hdeg_prod = ctx.mp(
                ctx.mp(fl.use(ctx, has_deg_mul, hf, g0, dq_diff, dg0, dd), hg), hdeg_dq
            )
            hdg_le = ctx.have(NO.le(dg0, N.add(dg0, dd)))
            with ctx.focus():
                ctx.exists(dd)
                ctx.rfl()
            hr1_z = ctx.mp(ctx.spec(hr1, N.add(dg0, dd)), hdg_le)
            hr2_z = ctx.mp(ctx.spec(hr2, N.add(dg0, dd)), hdg_le)
            hdr_z = chain(
                ctx,
                ctx.congr(hdiff_eq, (Var("_f", PA), _app(Var("_f", PA), N.add(dg0, dd)))),
                ctx.congr(
                    hr2_z, (Var("_v", A), fl.add(Var("_v", A), fl.neg(_app(r1_0, N.add(dg0, dd)))))
                ),
                ctx.congr(hr1_z, (Var("_v", A), fl.add(fl.zero, fl.neg(Var("_v", A))))),
                ctx.ring_eq(fl.add(fl.zero, fl.neg(fl.zero)), fl.zero, using=hr),
            )
            ctx.exact(ctx.absurd(ctx.mp(ctx.and_left(hdeg_prod), hdr_z), Eq(q1_0, q2_0)))

    ctx.split()
    with ctx.focus():
        ctx.exact(hq_eq)
    with ctx.focus():
        heq2 = ctx.subst(
            hq_eq,
            heq,
            (
                Var("_q", PA),
                Eq(
                    P.poly_add(
                        fl.add, P.poly_mul(fl.add, fl.mul, fl.zero, g0, Var("_q", PA)), r1_0
                    ),
                    P.poly_add(fl.add, P.poly_mul(fl.add, fl.mul, fl.zero, g0, q2_0), r2_0),
                ),
            ),
        )
        k0 = _funext_poly(ctx, A, r1_0, r2_0)
        heq2_k = ctx.congr(heq2, (Var("_f", PA), _app(Var("_f", PA), k0)))
        gq2_k = _app(P.poly_mul(fl.add, fl.mul, fl.zero, g0, q2_0), k0)
        ctx.exact(
            chain(
                ctx,
                ctx.ring_eq(
                    _app(r1_0, k0),
                    fl.add(fl.add(gq2_k, _app(r1_0, k0)), fl.neg(gq2_k)),
                    using=hr,
                ),
                ctx.congr(heq2_k, (Var("_v", A), fl.add(Var("_v", A), fl.neg(gq2_k)))),
                ctx.ring_eq(
                    fl.add(fl.add(gq2_k, _app(r2_0, k0)), fl.neg(gq2_k)), _app(r2_0, k0), using=hr
                ),
            )
        )


# --- remainder theorem and factor theorem ----------------------------------------------


@poly_field.theorem
def eval_lin_at() -> Prop:
    """`eval_upto(X - C(a), x, 2) = x - a`."""
    return F.forall(
        ForAll(
            [a, x],
            Eq(
                P.poly_eval_upto(
                    F.add,
                    F.mul,
                    F.zero,
                    F.one,
                    poly_lin(F.add, F.neg, F.zero, F.one, a),
                    x,
                    N.succ(one_n),
                ),
                F.add(x, F.neg(a)),
            ),
        )
    )


@poly_field.proof(eval_lin_at)
def _prove_eval_lin_at(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    hr = ctx.and_left(hf)
    s = _comm_ring_of(fl)
    a0, x0 = ctx.intro(), ctx.intro()
    ctx.rewrite(
        s.use(
            ctx,
            P.eval_upto_add,
            hr,
            P.poly_X(fl.zero, fl.one),
            P.poly_neg(fl.neg, P.poly_C(fl.zero, a0)),
            x0,
            N.succ(one_n),
        )
    )
    ctx.rewrite(s.use(ctx, P.eval_upto_X, hr, x0))
    ctx.rewrite(s.use(ctx, P.eval_upto_neg, hr, P.poly_C(fl.zero, a0), x0, N.succ(one_n)))
    h12 = ctx.have(NO.le(one_n, N.succ(one_n)))
    with ctx.focus():
        ctx.exists(one_n)
        ctx.ring()
    ctx.rewrite(
        ctx.mp(
            ctx.mp(
                s.use(ctx, P.eval_upto_stable, hr, P.poly_C(fl.zero, a0), x0, one_n, N.succ(one_n)),
                _spec(ctx, P.has_support_C, fl.zero, a0, sorts={"A": A}),
            ),
            h12,
        )
    )
    ctx.rewrite(s.use(ctx, P.eval_upto_C, hr, a0, x0))
    ctx.rfl()


@poly_field.theorem
def remainder_theorem() -> Prop:
    """Remainder Theorem: `has_support(p, n) → ∃q. is_poly(q) ∧ p = (X - C(a)) · q + C(eval_upto(p, a, n))`."""
    return F.forall(
        ForAll(
            [p, a, n],
            P.has_support(F.zero, p, n)
            >> Exists(
                q,
                And(
                    P.is_poly(F.zero, q),
                    Eq(
                        p,
                        P.poly_add(
                            F.add,
                            P.poly_mul(
                                F.add, F.mul, F.zero, poly_lin(F.add, F.neg, F.zero, F.one, a), q
                            ),
                            P.poly_C(
                                F.zero,
                                P.poly_eval_upto(F.add, F.mul, F.zero, F.one, p, a, n),
                            ),
                        ),
                    ),
                ),
            ),
        )
    )


@poly_field.proof(remainder_theorem)
def _prove_remainder_theorem(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    hr = ctx.and_left(hf)
    s = _comm_ring_of(fl)
    p0, a0, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    hsup = ctx.intro()
    lin = poly_lin(fl.add, fl.neg, fl.zero, fl.one, a0)
    hdeg_lin = fl.use(ctx, has_deg_X_sub_C, hf, a0)
    q0, hq_ex = ctx.obtain(
        ctx.mp(
            ctx.spec(ctx.mp(fl.use(ctx, poly_div_mod_bounded, hf, lin, one_n), hdeg_lin), n0, p0),
            hsup,
        )
    )
    r0, hr_pair = ctx.obtain(hq_ex)
    hqr, heq = ctx.and_left(hr_pair), ctx.and_right(hr_pair)
    hq_poly, hr_sup = ctx.and_left(hqr), ctx.and_right(hqr)

    # r0 = poly_C(r0(0)) since has_support(r0, 1)
    hr_eq_C = ctx.have(Eq(r0, P.poly_C(fl.zero, _app(r0, N.zero))))
    with ctx.focus():
        ctx.apply(
            _spec(ctx, funext, r0, P.poly_C(fl.zero, _app(r0, N.zero)), sorts={"A": Nat, "B": A})
        )
        _m, _ih = Var("_pm", Nat), Var("_pih", A)
        ctx.induction()
        with ctx.focus():
            ctx.rewrite(
                _spec(ctx, _nat_rec_zero, _app(r0, N.zero), Lam([_m, _ih], fl.zero), sorts={"R": A})
            )
            ctx.rfl()
        with ctx.focus():
            k1 = ctx.intro()
            ctx.intro()
            ctx.rewrite(
                _spec(
                    ctx,
                    _nat_rec_succ,
                    _app(r0, N.zero),
                    Lam([_m, _ih], fl.zero),
                    k1,
                    sorts={"R": A},
                )
            )
            h1_le = ctx.have(NO.le(one_n, N.succ(k1)))
            with ctx.focus():
                ctx.exists(k1)
                ctx.ring()
            ctx.exact(ctx.mp(ctx.spec(hr_sup, N.succ(k1)), h1_le))

    # Show r0(0) = eval_upto(p0, a0, n0) by evaluating both sides at a0
    nq, hnq = ctx.obtain(hq_poly)
    hlin_sup = ctx.have(P.has_support(fl.zero, lin, N.succ(one_n)))
    with ctx.focus():
        k0 = ctx.intro()
        hle = ctx.intro()
        ctx.exact(ctx.mp(ctx.spec(ctx.and_right(hdeg_lin), k0), hle))
    hbig = N.add(N.add(N.succ(one_n), nq), one_n)
    hmul_sup = ctx.mp(
        ctx.mp(s.use(ctx, P.has_support_mul, hr, lin, q0, N.succ(one_n), nq), hlin_sup), hnq
    )
    hsum_sup = ctx.mp(
        ctx.mp(
            s.use(
                ctx,
                P.has_support_add,
                hr,
                P.poly_mul(fl.add, fl.mul, fl.zero, lin, q0),
                r0,
                N.add(N.succ(one_n), nq),
                one_n,
            ),
            hmul_sup,
        ),
        hr_sup,
    )
    # Stabilize eval_upto(p0, a0, n0) = eval_upto(p0, a0, hbig)
    hp_ev_big = ctx.have(
        Eq(
            P.poly_eval_upto(fl.add, fl.mul, fl.zero, fl.one, p0, a0, n0),
            P.poly_eval_upto(fl.add, fl.mul, fl.zero, fl.one, p0, a0, hbig),
        )
    )
    with ctx.focus():
        hp_sup_big = ctx.subst(
            ctx.symm(heq), hsum_sup, (Var("_p", PA), P.has_support(fl.zero, Var("_p", PA), hbig))
        )
        h1, h2 = ctx.cases(_spec(ctx, NO.le_total, n0, hbig))
        with ctx.focus():
            ctx.exact(
                ctx.symm(
                    ctx.mp(ctx.mp(s.use(ctx, P.eval_upto_stable, hr, p0, a0, n0, hbig), hsup), h1)
                )
            )
        with ctx.focus():
            ctx.exact(
                ctx.mp(ctx.mp(s.use(ctx, P.eval_upto_stable, hr, p0, a0, hbig, n0), hp_sup_big), h2)
            )

    hr0_eq = ctx.have(
        Eq(_app(r0, N.zero), P.poly_eval_upto(fl.add, fl.mul, fl.zero, fl.one, p0, a0, n0))
    )
    with ctx.focus():
        ctx.rewrite(hp_ev_big)
        ctx.rewrite(
            ctx.congr(
                heq,
                (
                    Var("_p", PA),
                    P.poly_eval_upto(fl.add, fl.mul, fl.zero, fl.one, Var("_p", PA), a0, hbig),
                ),
            )
        )
        ctx.rewrite(
            s.use(
                ctx,
                P.eval_upto_add,
                hr,
                P.poly_mul(fl.add, fl.mul, fl.zero, lin, q0),
                r0,
                a0,
                hbig,
            )
        )
        hm_le = ctx.have(NO.le(N.add(N.succ(one_n), nq), hbig))
        with ctx.focus():
            ctx.exists(one_n)
            ctx.rfl()
        hr_le = ctx.have(NO.le(one_n, hbig))
        with ctx.focus():
            ctx.exists(N.add(N.succ(one_n), nq))
            ctx.exact(_spec(ctx, N.add_comm, one_n, N.add(N.succ(one_n), nq)))
        ctx.rewrite(
            ctx.mp(
                ctx.mp(
                    s.use(
                        ctx,
                        P.eval_upto_stable,
                        hr,
                        P.poly_mul(fl.add, fl.mul, fl.zero, lin, q0),
                        a0,
                        N.add(N.succ(one_n), nq),
                        hbig,
                    ),
                    hmul_sup,
                ),
                hm_le,
            )
        )
        ctx.rewrite(
            ctx.mp(ctx.mp(s.use(ctx, P.eval_upto_stable, hr, r0, a0, one_n, hbig), hr_sup), hr_le)
        )
        ctx.rewrite(
            ctx.mp(
                ctx.mp(s.use(ctx, P.eval_upto_mul, hr, N.succ(one_n), nq, lin, q0, a0), hlin_sup),
                hnq,
            )
        )
        ctx.rewrite(fl.use(ctx, eval_lin_at, hf, a0, a0))
        ctx.rewrite(
            ctx.congr(
                hr_eq_C,
                (
                    Var("_p", PA),
                    P.poly_eval_upto(fl.add, fl.mul, fl.zero, fl.one, Var("_p", PA), a0, one_n),
                ),
            )
        )
        ctx.rewrite(s.use(ctx, P.eval_upto_C, hr, _app(r0, N.zero), a0))
        ctx.ring(using=hr)

    ctx.exists(q0)
    ctx.split()
    with ctx.focus():
        ctx.exact(hq_poly)
    with ctx.focus():
        ctx.rewrite(hr0_eq, reverse=True)
        ctx.exact(
            ctx.subst(
                hr_eq_C,
                heq,
                (
                    Var("_r", PA),
                    Eq(
                        p0,
                        P.poly_add(
                            fl.add, P.poly_mul(fl.add, fl.mul, fl.zero, lin, q0), Var("_r", PA)
                        ),
                    ),
                ),
            )
        )


@poly_field.theorem
def factor_theorem() -> Prop:
    """Factor Theorem: `is_poly(p) → (is_root(p, a) ↔ (X - C(a)) | p)`."""
    return F.forall(
        ForAll(
            [p, a],
            P.is_poly(F.zero, p)
            >> Iff(
                P.is_root(F.add, F.mul, F.zero, F.one, p, a),
                poly_dvd(F.add, F.mul, F.zero, poly_lin(F.add, F.neg, F.zero, F.one, a), p),
            ),
        )
    )


@poly_field.proof(factor_theorem)
def _prove_factor_theorem(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    hr = ctx.and_left(hf)
    s = _comm_ring_of(fl)
    p0, a0 = ctx.intro(), ctx.intro()
    _hp = ctx.intro()
    lin = poly_lin(fl.add, fl.neg, fl.zero, fl.one, a0)
    ctx.split()
    with ctx.focus():  # is_root → lin | p0
        hroot = ctx.intro()
        n0, hn_pair = ctx.obtain(hroot)
        hsup, hev = ctx.and_left(hn_pair), ctx.and_right(hn_pair)
        q0, hq_pair = ctx.obtain(ctx.mp(fl.use(ctx, remainder_theorem, hf, p0, a0, n0), hsup))
        hq_poly, heq = ctx.and_left(hq_pair), ctx.and_right(hq_pair)
        ctx.exists(q0)
        ctx.split()
        with ctx.focus():
            ctx.exact(hq_poly)
        with ctx.focus():
            # C(eval_upto(p0, a0, n0)) = C(0) = poly_zero
            hc0 = ctx.have(
                Eq(
                    P.poly_C(
                        fl.zero, P.poly_eval_upto(fl.add, fl.mul, fl.zero, fl.one, p0, a0, n0)
                    ),
                    P.poly_zero(fl.zero),
                )
            )
            with ctx.focus():
                ctx.rewrite(hev, reverse=True)
                ctx.apply(
                    _spec(
                        ctx,
                        funext,
                        P.poly_C(fl.zero, fl.zero),
                        P.poly_zero(fl.zero),
                        sorts={"A": Nat, "B": A},
                    )
                )
                _m, _ih = Var("_pm", Nat), Var("_pih", A)
                ctx.induction()
                with ctx.focus():
                    ctx.exact(
                        _spec(ctx, _nat_rec_zero, fl.zero, Lam([_m, _ih], fl.zero), sorts={"R": A})
                    )
                with ctx.focus():
                    k1 = ctx.intro()
                    ctx.intro()
                    ctx.exact(
                        _spec(
                            ctx, _nat_rec_succ, fl.zero, Lam([_m, _ih], fl.zero), k1, sorts={"R": A}
                        )
                    )
            hfinal = ctx.subst(
                hc0,
                heq,
                (
                    Var("_p", PA),
                    Eq(
                        p0,
                        P.poly_add(
                            fl.add, P.poly_mul(fl.add, fl.mul, fl.zero, lin, q0), Var("_p", PA)
                        ),
                    ),
                ),
            )
            ctx.rewrite(hfinal)
            _funext_poly(
                ctx,
                A,
                P.poly_add(
                    fl.add, P.poly_mul(fl.add, fl.mul, fl.zero, lin, q0), P.poly_zero(fl.zero)
                ),
                P.poly_mul(fl.add, fl.mul, fl.zero, lin, q0),
            )
            ctx.ring(using=hr)
    with ctx.focus():  # lin | p0 → is_root
        hdvd = ctx.intro()
        q0, hq_pair = ctx.obtain(hdvd)
        hq_poly, heq = ctx.and_left(hq_pair), ctx.and_right(hq_pair)
        nq, hnq = ctx.obtain(hq_poly)
        hdeg_lin = fl.use(ctx, has_deg_X_sub_C, hf, a0)
        hlin_sup = ctx.have(P.has_support(fl.zero, lin, N.succ(one_n)))
        with ctx.focus():
            k0 = ctx.intro()
            hle = ctx.intro()
            ctx.exact(ctx.mp(ctx.spec(ctx.and_right(hdeg_lin), k0), hle))
        ctx.exists(N.add(N.succ(one_n), nq))
        ctx.split()
        with ctx.focus():
            ctx.rewrite(heq)
            ctx.exact(
                ctx.mp(
                    ctx.mp(s.use(ctx, P.has_support_mul, hr, lin, q0, N.succ(one_n), nq), hlin_sup),
                    hnq,
                )
            )
        with ctx.focus():
            ctx.rewrite(
                ctx.congr(
                    heq,
                    (
                        Var("_p", PA),
                        P.poly_eval_upto(
                            fl.add,
                            fl.mul,
                            fl.zero,
                            fl.one,
                            Var("_p", PA),
                            a0,
                            N.add(N.succ(one_n), nq),
                        ),
                    ),
                )
            )
            ctx.rewrite(
                ctx.mp(
                    ctx.mp(
                        s.use(ctx, P.eval_upto_mul, hr, N.succ(one_n), nq, lin, q0, a0), hlin_sup
                    ),
                    hnq,
                )
            )
            ctx.rewrite(fl.use(ctx, eval_lin_at, hf, a0, a0))
            ctx.ring(using=hr)


# --- Euclidean algorithm and Bézout GCD ------------------------------------------------


@poly_field.theorem
def poly_gcd_bezout_bounded() -> Prop:
    """Euclidean algorithm / Bézout GCD by induction on support bound `n` of `q`."""
    return F.forall(
        ForAll(
            [n, p, q],
            P.is_poly(F.zero, p)
            >> (
                P.has_support(F.zero, q, n)
                >> Exists(
                    d_p,
                    Exists(
                        u_p,
                        Exists(
                            v_p,
                            And(
                                is_poly_gcd(F.add, F.mul, F.zero, p, q, d_p),
                                And(
                                    And(P.is_poly(F.zero, u_p), P.is_poly(F.zero, v_p)),
                                    Eq(
                                        d_p,
                                        P.poly_add(
                                            F.add,
                                            P.poly_mul(F.add, F.mul, F.zero, u_p, p),
                                            P.poly_mul(F.add, F.mul, F.zero, v_p, q),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                )
            ),
        )
    )


@poly_field.proof(poly_gcd_bezout_bounded)
def _prove_poly_gcd_bezout_bounded(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    hr = ctx.and_left(hf)
    s = _comm_ring_of(fl)
    pz = P.poly_zero(fl.zero)
    po = P.poly_one(fl.zero, fl.one)
    hpo_poly = ctx.have(P.is_poly(fl.zero, po))
    with ctx.focus():
        ctx.exists(one_n)
        ctx.exact(_spec(ctx, P.has_support_C, fl.zero, fl.one, sorts={"A": A}))
    hpz_poly = ctx.have(P.is_poly(fl.zero, pz))
    with ctx.focus():
        ctx.exists(N.zero)
        ctx.exact(_spec(ctx, P.has_support_zero, fl.zero, sorts={"A": A}))

    def _mul_zero_right(p_t: Term) -> Fact:
        h = ctx.have(Eq(P.poly_mul(fl.add, fl.mul, fl.zero, p_t, pz), pz))
        with ctx.focus():
            k0 = _funext_poly(ctx, A, P.poly_mul(fl.add, fl.mul, fl.zero, p_t, pz), pz)
            hmon = ctx.and_left(P._add_cm(ctx, hr))
            P._bigop_zero_step(
                ctx,
                fl.add,
                fl.zero,
                hmon,
                Lam(i, fl.mul(_app(p_t, i), fl.zero)),
                range_list(N.succ(k0)),
            )
            ctx.intro()
            ctx.intro()
            ctx.ring(using=hr)
        return h

    ctx.induction()
    with ctx.focus():  # n = 0 → q = 0 → d = p, u = 1, v = 0
        p0, q0 = ctx.intro(), ctx.intro()
        hp, hq_sup = ctx.intro(), ctx.intro()
        hqz = ctx.have(Eq(q0, pz))
        with ctx.focus():
            k0 = _funext_poly(ctx, A, q0, pz)
            hz_le = ctx.have(NO.le(N.zero, k0))
            with ctx.focus():
                ctx.exists(k0)
                ctx.exact(_spec(ctx, N.zero_add, k0))
            ctx.exact(ctx.mp(ctx.spec(hq_sup, k0), hz_le))
        ctx.exists(p0)
        ctx.exists(po)
        ctx.exists(pz)
        ctx.split()
        with ctx.focus():  # is_poly_gcd(p0, q0, p0)
            ctx.split()
            with ctx.focus():
                ctx.exact(hp)
            with ctx.focus():
                ctx.split()
                with ctx.focus():
                    ctx.split()
                    with ctx.focus():  # p0 | p0
                        ctx.exists(po)
                        ctx.split()
                        with ctx.focus():
                            ctx.exact(hpo_poly)
                        with ctx.focus():
                            ctx.exact(
                                ctx.symm(
                                    ctx.trans(
                                        s.use(ctx, P.poly_mul_comm, hr, p0, po),
                                        s.use(ctx, P.poly_one_mul, hr, p0),
                                    )
                                )
                            )
                    with ctx.focus():  # p0 | q0 = 0
                        ctx.exists(pz)
                        ctx.split()
                        with ctx.focus():
                            ctx.exact(hpz_poly)
                        with ctx.focus():
                            ctx.rewrite(hqz)
                            ctx.exact(ctx.symm(_mul_zero_right(p0)))
                with ctx.focus():  # c | p0 ∧ c | q0 → c | p0
                    ctx.intro()
                    ctx.intro()
                    hcp = ctx.intro()
                    ctx.intro()
                    ctx.exact(hcp)
        with ctx.focus():
            ctx.split()
            with ctx.focus():
                ctx.exact(ctx.and_intro(hpo_poly, hpz_poly))
            with ctx.focus():
                k0 = _funext_poly(
                    ctx,
                    A,
                    p0,
                    P.poly_add(
                        fl.add,
                        P.poly_mul(fl.add, fl.mul, fl.zero, po, p0),
                        P.poly_mul(fl.add, fl.mul, fl.zero, pz, q0),
                    ),
                )
                ctx.rewrite(
                    ctx.congr(
                        s.use(ctx, P.poly_one_mul, hr, p0),
                        (Var("_f", PA), _app(Var("_f", PA), k0)),
                    )
                )
                ctx.rewrite(
                    ctx.congr(
                        ctx.trans(
                            s.use(ctx, P.poly_mul_comm, hr, pz, q0),
                            _mul_zero_right(q0),
                        ),
                        (Var("_f", PA), _app(Var("_f", PA), k0)),
                    )
                )
                ctx.ring(using=hr)
    with ctx.focus():  # n = S(n0)
        n0, ih = ctx.intro(), ctx.intro()
        p0, q0 = ctx.intro(), ctx.intro()
        hp, hq_sup = ctx.intro(), ctx.intro()
        heq0, hne0 = ctx.cases(ctx.thm(em, {EM_P: Eq(_app(q0, n0), fl.zero)}))
        with ctx.focus():  # q0(n0) = 0 → has_support(q0, n0) → IH
            hq_n0 = ctx.have(P.has_support(fl.zero, q0, n0))
            with ctx.focus():
                k0 = ctx.intro()
                hle = ctx.intro()
                hlt, hkeq = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, n0, k0), hle))
                with ctx.focus():
                    ctx.exact(ctx.mp(ctx.spec(hq_sup, k0), hlt))
                with ctx.focus():
                    ctx.rewrite(hkeq, reverse=True)
                    ctx.exact(heq0)
            ctx.exact(ctx.mp(ctx.mp(ctx.spec(ih, p0, q0), hp), hq_n0))
        with (
            ctx.focus()
        ):  # has_deg(q0, n0): divide p0 by q0 → p0 = q0 · quot + r0 with has_support(r0, n0)
            hq_deg = ctx.and_intro(hne0, hq_sup)
            hq_poly = ctx.have(P.is_poly(fl.zero, q0))
            with ctx.focus():
                ctx.exists(N.succ(n0))
                ctx.exact(hq_sup)
            np, hnp = ctx.obtain(hp)
            quot, hq_ex = ctx.obtain(
                ctx.mp(
                    ctx.spec(ctx.mp(fl.use(ctx, poly_div_mod_bounded, hf, q0, n0), hq_deg), np, p0),
                    hnp,
                )
            )
            r0, hr_pair = ctx.obtain(hq_ex)
            hqr, hdiv_eq = ctx.and_left(hr_pair), ctx.and_right(hr_pair)
            hquot_poly, hr_sup = ctx.and_left(hqr), ctx.and_right(hqr)
            # Apply IH to (q0, r0)
            d0, hd_ex1 = ctx.obtain(ctx.mp(ctx.mp(ctx.spec(ih, q0, r0), hq_poly), hr_sup))
            u1, hd_ex2 = ctx.obtain(hd_ex1)
            v1, hd_pair = ctx.obtain(hd_ex2)
            hgcd_qr, hbez_pair = ctx.and_left(hd_pair), ctx.and_right(hd_pair)
            huv1_poly, hbez_eq = ctx.and_left(hbez_pair), ctx.and_right(hbez_pair)
            hu1_poly, hv1_poly = ctx.and_left(huv1_poly), ctx.and_right(huv1_poly)
            hd_poly = ctx.and_left(hgcd_qr)
            hd_dvds, hd_max = (
                ctx.and_left(ctx.and_right(hgcd_qr)),
                ctx.and_right(ctx.and_right(hgcd_qr)),
            )
            hd_q, hd_r = ctx.and_left(hd_dvds), ctx.and_right(hd_dvds)

            # New Bézout coefficients: u = v1, v = u1 - v1 · quot
            v_new = poly_sub(fl.add, fl.neg, u1, P.poly_mul(fl.add, fl.mul, fl.zero, v1, quot))
            hv_new_poly = ctx.have(P.is_poly(fl.zero, v_new))
            with ctx.focus():
                nu1, hnu1 = ctx.obtain(hu1_poly)
                nv1, hnv1 = ctx.obtain(hv1_poly)
                nq, hnq = ctx.obtain(hquot_poly)
                hm = ctx.mp(ctx.mp(s.use(ctx, P.has_support_mul, hr, v1, quot, nv1, nq), hnv1), hnq)
                hnm = ctx.mp(
                    s.use(
                        ctx,
                        P.has_support_neg,
                        hr,
                        P.poly_mul(fl.add, fl.mul, fl.zero, v1, quot),
                        N.add(nv1, nq),
                    ),
                    hm,
                )
                ctx.exists(N.add(nu1, N.add(nv1, nq)))
                ctx.exact(
                    ctx.mp(
                        ctx.mp(
                            s.use(
                                ctx,
                                P.has_support_add,
                                hr,
                                u1,
                                P.poly_neg(fl.neg, P.poly_mul(fl.add, fl.mul, fl.zero, v1, quot)),
                                nu1,
                                N.add(nv1, nq),
                            ),
                            hnu1,
                        ),
                        hnm,
                    )
                )

            ctx.exists(d0)
            ctx.exists(v1)
            ctx.exists(v_new)
            ctx.split()
            with ctx.focus():  # is_poly_gcd(p0, q0, d0)
                ctx.split()
                with ctx.focus():
                    ctx.exact(hd_poly)
                with ctx.focus():
                    ctx.split()
                    with ctx.focus():
                        ctx.split()
                        with ctx.focus():  # d0 | p0 = q0·quot + r0
                            kq, hkq = ctx.obtain(hd_q)
                            kr, hkr = ctx.obtain(hd_r)
                            kq_poly, hkq_eq = ctx.and_left(hkq), ctx.and_right(hkq)
                            kr_poly, hkr_eq = ctx.and_left(hkr), ctx.and_right(hkr)
                            kp = P.poly_add(
                                fl.add, P.poly_mul(fl.add, fl.mul, fl.zero, kq, quot), kr
                            )
                            ctx.exists(kp)
                            ctx.split()
                            with ctx.focus():
                                nkq, hnkq = ctx.obtain(kq_poly)
                                nqt, hnqt = ctx.obtain(hquot_poly)
                                nkr, hnkr = ctx.obtain(kr_poly)
                                ctx.exists(N.add(N.add(nkq, nqt), nkr))
                                ctx.exact(
                                    ctx.mp(
                                        ctx.mp(
                                            s.use(
                                                ctx,
                                                P.has_support_add,
                                                hr,
                                                P.poly_mul(fl.add, fl.mul, fl.zero, kq, quot),
                                                kr,
                                                N.add(nkq, nqt),
                                                nkr,
                                            ),
                                            ctx.mp(
                                                ctx.mp(
                                                    s.use(
                                                        ctx,
                                                        P.has_support_mul,
                                                        hr,
                                                        kq,
                                                        quot,
                                                        nkq,
                                                        nqt,
                                                    ),
                                                    hnkq,
                                                ),
                                                hnqt,
                                            ),
                                        ),
                                        hnkr,
                                    )
                                )
                            with ctx.focus():
                                ctx.rewrite(hdiv_eq)
                                ctx.rewrite(hkq_eq)
                                ctx.rewrite(hkr_eq)
                                ctx.rewrite(
                                    s.use(
                                        ctx,
                                        P.poly_mul_add,
                                        hr,
                                        d0,
                                        P.poly_mul(fl.add, fl.mul, fl.zero, kq, quot),
                                        kr,
                                    )
                                )
                                k0 = _funext_poly(
                                    ctx,
                                    A,
                                    P.poly_add(
                                        fl.add,
                                        P.poly_mul(
                                            fl.add,
                                            fl.mul,
                                            fl.zero,
                                            P.poly_mul(fl.add, fl.mul, fl.zero, d0, kq),
                                            quot,
                                        ),
                                        P.poly_mul(fl.add, fl.mul, fl.zero, d0, kr),
                                    ),
                                    P.poly_add(
                                        fl.add,
                                        P.poly_mul(
                                            fl.add,
                                            fl.mul,
                                            fl.zero,
                                            d0,
                                            P.poly_mul(fl.add, fl.mul, fl.zero, kq, quot),
                                        ),
                                        P.poly_mul(fl.add, fl.mul, fl.zero, d0, kr),
                                    ),
                                )
                                ctx.rewrite(
                                    ctx.congr(
                                        s.use(ctx, P.poly_mul_assoc, hr, d0, kq, quot),
                                        (Var("_f", PA), _app(Var("_f", PA), k0)),
                                    )
                                )
                                ctx.rfl()
                        with ctx.focus():  # d0 | q0
                            ctx.exact(hd_q)
                    with ctx.focus():  # c | p0 ∧ c | q0 → c | r0 → c | d0
                        c0 = ctx.intro()
                        hc_poly, hcp, hcq = ctx.intro(), ctx.intro(), ctx.intro()
                        hcr = ctx.have(poly_dvd(fl.add, fl.mul, fl.zero, c0, r0))
                        with ctx.focus():
                            kp, hkp = ctx.obtain(hcp)
                            kq, hkq = ctx.obtain(hcq)
                            kp_poly, hkp_eq = ctx.and_left(hkp), ctx.and_right(hkp)
                            kq_poly, hkq_eq = ctx.and_left(hkq), ctx.and_right(hkq)
                            kr = poly_sub(
                                fl.add, fl.neg, kp, P.poly_mul(fl.add, fl.mul, fl.zero, kq, quot)
                            )
                            ctx.exists(kr)
                            ctx.split()
                            with ctx.focus():
                                nkp, hnkp = ctx.obtain(kp_poly)
                                nkq, hnkq = ctx.obtain(kq_poly)
                                nqt, hnqt = ctx.obtain(hquot_poly)
                                hm = ctx.mp(
                                    ctx.mp(
                                        s.use(ctx, P.has_support_mul, hr, kq, quot, nkq, nqt), hnkq
                                    ),
                                    hnqt,
                                )
                                hnm = ctx.mp(
                                    s.use(
                                        ctx,
                                        P.has_support_neg,
                                        hr,
                                        P.poly_mul(fl.add, fl.mul, fl.zero, kq, quot),
                                        N.add(nkq, nqt),
                                    ),
                                    hm,
                                )
                                ctx.exists(N.add(nkp, N.add(nkq, nqt)))
                                ctx.exact(
                                    ctx.mp(
                                        ctx.mp(
                                            s.use(
                                                ctx,
                                                P.has_support_add,
                                                hr,
                                                kp,
                                                P.poly_neg(
                                                    fl.neg,
                                                    P.poly_mul(fl.add, fl.mul, fl.zero, kq, quot),
                                                ),
                                                nkp,
                                                N.add(nkq, nqt),
                                            ),
                                            hnkp,
                                        ),
                                        hnm,
                                    )
                                )
                            with ctx.focus():
                                # r0 = p0 - q0·quot = c0·kp - (c0·kq)·quot = c0·(kp - kq·quot)
                                kq_q = P.poly_mul(fl.add, fl.mul, fl.zero, kq, quot)
                                hneg_c = _poly_mul_neg(ctx, fl, hr, c0, kq_q)
                                ctx.rewrite(
                                    s.use(ctx, P.poly_mul_add, hr, c0, kp, P.poly_neg(fl.neg, kq_q))
                                )
                                k0 = _funext_poly(
                                    ctx,
                                    A,
                                    r0,
                                    P.poly_add(
                                        fl.add,
                                        P.poly_mul(fl.add, fl.mul, fl.zero, c0, kp),
                                        P.poly_mul(
                                            fl.add, fl.mul, fl.zero, c0, P.poly_neg(fl.neg, kq_q)
                                        ),
                                    ),
                                )
                                ctx.rewrite(
                                    ctx.congr(hneg_c, (Var("_f", PA), _app(Var("_f", PA), k0)))
                                )
                                ctx.rewrite(
                                    ctx.congr(
                                        ctx.symm(s.use(ctx, P.poly_mul_assoc, hr, c0, kq, quot)),
                                        (Var("_f", PA), _app(Var("_f", PA), k0)),
                                    )
                                )
                                ctx.rewrite(
                                    ctx.congr(
                                        ctx.symm(hkp_eq), (Var("_f", PA), _app(Var("_f", PA), k0))
                                    )
                                )
                                ctx.rewrite(
                                    ctx.congr(
                                        ctx.symm(hkq_eq),
                                        (
                                            Var("_f", PA),
                                            _app(
                                                P.poly_mul(
                                                    fl.add, fl.mul, fl.zero, Var("_f", PA), quot
                                                ),
                                                k0,
                                            ),
                                        ),
                                    )
                                )
                                ctx.rewrite(
                                    ctx.congr(hdiv_eq, (Var("_f", PA), _app(Var("_f", PA), k0)))
                                )
                                ctx.ring(using=hr)
                        ctx.exact(ctx.mp(ctx.mp(ctx.mp(ctx.spec(hd_max, c0), hc_poly), hcq), hcr))
            with ctx.focus():  # Bézout identity: d0 = v1 · p0 + (u1 - v1 · quot) · q0
                ctx.split()
                with ctx.focus():
                    ctx.exact(ctx.and_intro(hv1_poly, hv_new_poly))
                with ctx.focus():
                    v1q = P.poly_mul(fl.add, fl.mul, fl.zero, v1, quot)
                    h1 = _poly_mul_neg(ctx, fl, hr, q0, v1q)
                    h2 = chain(
                        ctx,
                        ctx.symm(s.use(ctx, P.poly_mul_assoc, hr, q0, v1, quot)),
                        ctx.congr(
                            s.use(ctx, P.poly_mul_comm, hr, q0, v1),
                            (
                                Var("_p", PA),
                                P.poly_mul(fl.add, fl.mul, fl.zero, Var("_p", PA), quot),
                            ),
                        ),
                        s.use(ctx, P.poly_mul_assoc, hr, v1, q0, quot),
                    )
                    hneg_q = ctx.trans(
                        h1,
                        ctx.congr(h2, (Var("_p", PA), P.poly_neg(fl.neg, Var("_p", PA)))),
                    )
                    ctx.rewrite(hbez_eq)
                    ctx.rewrite(hdiv_eq)
                    k0 = _funext_poly(
                        ctx,
                        A,
                        P.poly_add(
                            fl.add,
                            P.poly_mul(fl.add, fl.mul, fl.zero, u1, q0),
                            P.poly_mul(fl.add, fl.mul, fl.zero, v1, r0),
                        ),
                        P.poly_add(
                            fl.add,
                            P.poly_mul(
                                fl.add,
                                fl.mul,
                                fl.zero,
                                v1,
                                P.poly_add(
                                    fl.add, P.poly_mul(fl.add, fl.mul, fl.zero, q0, quot), r0
                                ),
                            ),
                            P.poly_mul(fl.add, fl.mul, fl.zero, v_new, q0),
                        ),
                    )
                    ctx.rewrite(
                        ctx.congr(
                            s.use(
                                ctx,
                                P.poly_mul_add,
                                hr,
                                v1,
                                P.poly_mul(fl.add, fl.mul, fl.zero, q0, quot),
                                r0,
                            ),
                            (Var("_f", PA), _app(Var("_f", PA), k0)),
                        )
                    )
                    ctx.rewrite(
                        ctx.congr(
                            ctx.trans(
                                s.use(ctx, P.poly_mul_comm, hr, v_new, q0),
                                s.use(ctx, P.poly_mul_add, hr, q0, u1, P.poly_neg(fl.neg, v1q)),
                            ),
                            (Var("_f", PA), _app(Var("_f", PA), k0)),
                        )
                    )
                    ctx.rewrite(
                        ctx.congr(
                            s.use(ctx, P.poly_mul_comm, hr, q0, u1),
                            (Var("_f", PA), _app(Var("_f", PA), k0)),
                        )
                    )
                    ctx.rewrite(ctx.congr(hneg_q, (Var("_f", PA), _app(Var("_f", PA), k0))))
                    ctx.ring(using=hr)


@poly_field.theorem
def poly_gcd_bezout() -> Prop:
    """Bézout GCD theorem for any two polynomials `p, q` over a field."""
    return F.forall(
        ForAll(
            [p, q],
            P.is_poly(F.zero, p)
            >> (
                P.is_poly(F.zero, q)
                >> Exists(
                    d_p,
                    Exists(
                        u_p,
                        Exists(
                            v_p,
                            And(
                                is_poly_gcd(F.add, F.mul, F.zero, p, q, d_p),
                                And(
                                    And(P.is_poly(F.zero, u_p), P.is_poly(F.zero, v_p)),
                                    Eq(
                                        d_p,
                                        P.poly_add(
                                            F.add,
                                            P.poly_mul(F.add, F.mul, F.zero, u_p, p),
                                            P.poly_mul(F.add, F.mul, F.zero, v_p, q),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                )
            ),
        )
    )


@poly_field.proof(poly_gcd_bezout)
def _prove_poly_gcd_bezout(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    p0, q0 = ctx.intro(), ctx.intro()
    hp, hq = ctx.intro(), ctx.intro()
    nq, hnq = ctx.obtain(hq)
    ctx.exact(ctx.mp(ctx.mp(fl.use(ctx, poly_gcd_bezout_bounded, hf, nq, p0, q0), hp), hnq))


# --- root count upper bound ------------------------------------------------------------


@poly_field.theorem
def roots_card_le_deg() -> Prop:
    """A non-zero polynomial of degree `d` over a field has at most `d` distinct roots:
    `nodup(L) ∧ (∀r ∈ L. is_root(p, r)) → length(L) ≤ d`."""
    return F.forall(
        ForAll(
            xs_a,
            ForAll(
                [p, d],
                P.has_deg(F.zero, p, d)
                >> (
                    nodup[A](xs_a)
                    >> (
                        ForAll(
                            r_el,
                            mem[A](r_el, xs_a) >> P.is_root(F.add, F.mul, F.zero, F.one, p, r_el),
                        )
                        >> NO.le(length[A](xs_a), d)
                    )
                ),
            ),
        )
    )


@poly_field.proof(roots_card_le_deg)
def _prove_roots_card_le_deg(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    hr = ctx.and_left(hf)
    s = _comm_ring_of(fl)
    ctx.induction()
    with ctx.focus():  # L = nil
        _p, d0 = ctx.intro(), ctx.intro()
        ctx.intro()
        ctx.intro()
        ctx.intro()
        ctx.rewrite(_spec(ctx, length_nil, sorts={"A": A}))
        ctx.exists(d0)
        ctx.exact(_spec(ctx, N.zero_add, d0))
    with ctx.focus():  # L = cons(a0, rest)
        a0, rest, ih = ctx.intro(), ctx.intro(), ctx.intro()
        p0, d0 = ctx.intro(), ctx.intro()
        hdeg, hnd, hroots = ctx.intro(), ctx.intro(), ctx.intro()
        hnd_pair = ctx.mp(ctx.and_left(_nodup_cons_iff(ctx, a0, rest, sort=A)), hnd)
        ha_not_in, hnd_rest = ctx.and_left(hnd_pair), ctx.and_right(hnd_pair)
        # a0 is a root of p0
        ha_mem = ctx.mp(
            ctx.and_right(_mem_cons_iff(ctx, a0, a0, rest, sort=A)),
            ctx.or_inl(ctx.refl(a0), mem[A](a0, rest)),
        )
        ha_root = ctx.mp(ctx.spec(hroots, a0), ha_mem)
        # p0 is a polynomial
        hp_poly = ctx.have(P.is_poly(fl.zero, p0))
        with ctx.focus():
            ctx.exists(N.succ(d0))
            ctx.exact(ctx.and_right(hdeg))
        # By factor_theorem, p0 = (X - C(a0)) · q0
        lin = poly_lin(fl.add, fl.neg, fl.zero, fl.one, a0)
        hdvd = ctx.mp(
            ctx.and_left(ctx.mp(fl.use(ctx, factor_theorem, hf, p0, a0), hp_poly)), ha_root
        )
        q0, hq_pair = ctx.obtain(hdvd)
        hq_poly, hp_eq = ctx.and_left(hq_pair), ctx.and_right(hq_pair)
        # q0 ≠ 0, so has_deg(q0, dq)
        dq, hdq_u = ctx.obtain(
            ctx.mp(
                _spec(ctx, P.is_poly_nat_deg_exists_unique, fl.zero, q0, sorts={"A": A}), hq_poly
            )
        )
        hqz, hdeg_q = ctx.cases(ctx.and_left(hdq_u))
        with ctx.focus():  # q0 = 0 → p0 = 0, contradicts has_deg(p0, d0)
            hp_at = ctx.have(Eq(_app(p0, d0), fl.zero))
            with ctx.focus():
                ctx.rewrite(hp_eq)
                ctx.rewrite(ctx.and_left(hqz))
                hmon = ctx.and_left(P._add_cm(ctx, hr))
                P._bigop_zero_step(
                    ctx,
                    fl.add,
                    fl.zero,
                    hmon,
                    Lam(i, fl.mul(_app(lin, i), fl.zero)),
                    range_list(N.succ(d0)),
                )
                ctx.intro()
                ctx.intro()
                ctx.ring(using=hr)
            ctx.exact(
                ctx.absurd(
                    ctx.mp(ctx.and_left(hdeg), hp_at), NO.le(length[A](cons[A](a0, rest)), d0)
                )
            )
        with ctx.focus():  # has_deg(q0, dq) → d0 = 1 + dq = S(dq)
            hdeg_lin = fl.use(ctx, has_deg_X_sub_C, hf, a0)
            hdeg_prod = ctx.mp(
                ctx.mp(fl.use(ctx, has_deg_mul, hf, lin, q0, one_n, dq), hdeg_lin), hdeg_q
            )
            hdeg_p_s = ctx.subst(
                ctx.symm(hp_eq),
                hdeg_prod,
                (Var("_p", PA), P.has_deg(fl.zero, Var("_p", PA), N.add(one_n, dq))),
            )
            hd_eq = ctx.trans(
                ctx.mp(
                    ctx.mp(
                        _spec(
                            ctx, P.has_deg_unique, fl.zero, p0, d0, N.add(one_n, dq), sorts={"A": A}
                        ),
                        hdeg,
                    ),
                    hdeg_p_s,
                ),
                ctx.trans(
                    _spec(ctx, N.succ_add, N.zero, dq),
                    ctx.congr(_spec(ctx, N.zero_add, dq), (Var("_x", Nat), N.succ(Var("_x", Nat)))),
                ),
            )
            # Every r ∈ rest is a root of q0
            hroots_q = ctx.have(
                ForAll(
                    r_el, mem[A](r_el, rest) >> P.is_root(fl.add, fl.mul, fl.zero, fl.one, q0, r_el)
                )
            )
            with ctx.focus():
                r0 = ctx.intro()
                hr_mem = ctx.intro()
                hr_ne_a = ctx.have(_ne(r0, a0))
                with ctx.focus():
                    heq_ra = ctx.intro()
                    ctx.exact(
                        ctx.mp(
                            ha_not_in,
                            ctx.subst(heq_ra, hr_mem, (Var("_x", A), mem[A](Var("_x", A), rest))),
                        )
                    )
                hr_mem_c = ctx.mp(
                    ctx.and_right(_mem_cons_iff(ctx, r0, a0, rest, sort=A)),
                    ctx.or_inr(Eq(r0, a0), hr_mem),
                )
                hr_root_p = ctx.mp(ctx.spec(hroots, r0), hr_mem_c)
                np_r, hnp_pair = ctx.obtain(hr_root_p)
                hp_sup_r, hp_ev_r = ctx.and_left(hnp_pair), ctx.and_right(hnp_pair)
                nq, hnq = ctx.obtain(hq_poly)
                hlin_sup = ctx.have(P.has_support(fl.zero, lin, N.succ(one_n)))
                with ctx.focus():
                    k0 = ctx.intro()
                    hle = ctx.intro()
                    ctx.exact(ctx.mp(ctx.spec(ctx.and_right(hdeg_lin), k0), hle))
                hmul_sup = ctx.mp(
                    ctx.mp(s.use(ctx, P.has_support_mul, hr, lin, q0, N.succ(one_n), nq), hlin_sup),
                    hnq,
                )
                hp_sup_m = ctx.subst(
                    ctx.symm(hp_eq),
                    hmul_sup,
                    (
                        Var("_p", PA),
                        P.has_support(fl.zero, Var("_p", PA), N.add(N.succ(one_n), nq)),
                    ),
                )
                # eval_upto(p0, r0, 2 + nq) = 0
                hp_ev_m = ctx.have(
                    Eq(
                        P.poly_eval_upto(
                            fl.add, fl.mul, fl.zero, fl.one, p0, r0, N.add(N.succ(one_n), nq)
                        ),
                        fl.zero,
                    )
                )
                with ctx.focus():
                    h1, h2 = ctx.cases(_spec(ctx, NO.le_total, np_r, N.add(N.succ(one_n), nq)))
                    with ctx.focus():
                        ctx.exact(
                            ctx.trans(
                                ctx.mp(
                                    ctx.mp(
                                        s.use(
                                            ctx,
                                            P.eval_upto_stable,
                                            hr,
                                            p0,
                                            r0,
                                            np_r,
                                            N.add(N.succ(one_n), nq),
                                        ),
                                        hp_sup_r,
                                    ),
                                    h1,
                                ),
                                ctx.symm(hp_ev_r),
                            )
                        )
                    with ctx.focus():
                        ctx.exact(
                            ctx.trans(
                                ctx.symm(
                                    ctx.mp(
                                        ctx.mp(
                                            s.use(
                                                ctx,
                                                P.eval_upto_stable,
                                                hr,
                                                p0,
                                                r0,
                                                N.add(N.succ(one_n), nq),
                                                np_r,
                                            ),
                                            hp_sup_m,
                                        ),
                                        h2,
                                    )
                                ),
                                ctx.symm(hp_ev_r),
                            )
                        )
                # (r0 - a0) · eval_upto(q0, r0, nq) = 0
                hprod_z = chain(
                    ctx,
                    ctx.symm(
                        ctx.congr(
                            fl.use(ctx, eval_lin_at, hf, a0, r0),
                            (
                                Var("_v", A),
                                fl.mul(
                                    Var("_v", A),
                                    P.poly_eval_upto(fl.add, fl.mul, fl.zero, fl.one, q0, r0, nq),
                                ),
                            ),
                        )
                    ),
                    ctx.symm(
                        ctx.mp(
                            ctx.mp(
                                s.use(ctx, P.eval_upto_mul, hr, N.succ(one_n), nq, lin, q0, r0),
                                hlin_sup,
                            ),
                            hnq,
                        )
                    ),
                    ctx.congr(
                        ctx.symm(hp_eq),
                        (
                            Var("_p", PA),
                            P.poly_eval_upto(
                                fl.add,
                                fl.mul,
                                fl.zero,
                                fl.one,
                                Var("_p", PA),
                                r0,
                                N.add(N.succ(one_n), nq),
                            ),
                        ),
                    ),
                    hp_ev_m,
                )
                ctx.exists(nq)
                ctx.split()
                with ctx.focus():
                    ctx.exact(hnq)
                with ctx.focus():
                    hd1, hd2 = ctx.cases(
                        ctx.mp(
                            fl.use(
                                ctx,
                                FL.mul_eq_zero,
                                hf,
                                fl.add(r0, fl.neg(a0)),
                                P.poly_eval_upto(fl.add, fl.mul, fl.zero, fl.one, q0, r0, nq),
                            ),
                            hprod_z,
                        )
                    )
                    with ctx.focus():  # r0 - a0 = 0 → r0 = a0, contradiction
                        hra = chain(
                            ctx,
                            ctx.ring_eq(r0, fl.add(fl.add(r0, fl.neg(a0)), a0), using=hr),
                            ctx.congr(hd1, (Var("_v", A), fl.add(Var("_v", A), a0))),
                            ctx.ring_eq(fl.add(fl.zero, a0), a0, using=hr),
                        )
                        ctx.exact(
                            ctx.absurd(
                                ctx.mp(hr_ne_a, hra),
                                Eq(
                                    fl.zero,
                                    P.poly_eval_upto(fl.add, fl.mul, fl.zero, fl.one, q0, r0, nq),
                                ),
                            )
                        )
                    with ctx.focus():
                        ctx.exact(ctx.symm(hd2))

            hlen_rest = ctx.mp(ctx.mp(ctx.mp(ctx.spec(ih, q0, dq), hdeg_q), hnd_rest), hroots_q)
            ctx.rewrite(_spec(ctx, length_cons, a0, rest, sorts={"A": A}))
            ctx.rewrite(hd_eq)
            ctx.exact(ctx.mp(_spec(ctx, NO.succ_le_succ, length[A](rest), dq), hlen_rest))
