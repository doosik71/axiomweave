"""Exponential addition law and trigonometric identities (`num.exp_laws`).

Proves `exp(z + w) = exp(z) * exp(w)` directly from the independent power-series
definition of `num.elementary.exp` via the finite triangle identity
`S_N(z + w) = Σ_{i < N} a_i(z) * S_{N - i}(w)` and the majorant bound
`‖S_N(z) S_N(w) - S_N(z + w)‖ ≤ M_{2N}(‖z‖ + ‖w‖) - M_N(‖z‖ + ‖w‖) → 0`.
Then derives `cos(0) = 1`, `sin(0) = 0`, `cos(-x) = cos(x)`, `sin(-x) = -sin(x)`,
`cos(x)^2 + sin(x)^2 = 1`, `cos(x + y)`, `sin(x + y)`, and double-angle formulas.
"""

from collections.abc import Callable

from axiomweave import Eq, Falsehood, ForAll, Fun, Lam, Prop, Term, Theory, Var
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.language.theory import Theorem
from axiomweave.lib.arithmetic import modular as M
from axiomweave.lib.arithmetic import order as NO
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers import complex as C
from axiomweave.lib.numbers import complex_analysis as CA
from axiomweave.lib.numbers import complex_power as CP
from axiomweave.lib.numbers import elementary as E
from axiomweave.lib.numbers import power as P
from axiomweave.lib.numbers import real as R
from axiomweave.lib.numbers import series as S
from axiomweave.lib.numbers import subseries as SS
from axiomweave.lib.numbers import taylor as T
from axiomweave.lib.numbers.quotient import chain
from axiomweave.lib.numbers.series import _law, _use

exp_laws = Theory("num.exp_laws", imports=[E.elementary, M.mod_theory])

x, y, r, s, eps = (Var(name, R.Real) for name in ("x", "y", "r", "s", "eps"))
z, w, u_v, v_v = (Var(name, C.Complex) for name in ("z", "w", "u_v", "v_v"))
a_c, b_c = Var("a_c", Fun(N.Nat, C.Complex)), Var("b_c", Fun(N.Nat, C.Complex))
a_r, b_r = Var("a_r", Fun(N.Nat, R.Real)), Var("b_r", Fun(N.Nat, R.Real))
i_n, j_n, k, m, n = (Var(name, N.Nat) for name in ("i_n", "j_n", "k", "m", "n"))

one_n = N.succ(N.zero)


def _app(f: Term, x_: Term) -> Term:
    res = f(x_)
    assert isinstance(res, Term)
    return res


@exp_laws.theorem
def c_re_add() -> Prop:
    return ForAll([z, w], Eq(C.re(C.add(z, w)), R.add(C.re(z), C.re(w))))


@exp_laws.proof(c_re_add)
def _prove_c_re_add(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.exact(C.real_ring_eq(ctx, *ctx.goals[0].target.sides))


@exp_laws.theorem
def c_im_add() -> Prop:
    return ForAll([z, w], Eq(C.im(C.add(z, w)), R.add(C.im(z), C.im(w))))


@exp_laws.proof(c_im_add)
def _prove_c_im_add(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.exact(C.real_ring_eq(ctx, *ctx.goals[0].target.sides))


@exp_laws.theorem
def c_re_mul() -> Prop:
    return ForAll(
        [z, w], Eq(C.re(C.mul(z, w)), R.sub(R.mul(C.re(z), C.re(w)), R.mul(C.im(z), C.im(w))))
    )


@exp_laws.proof(c_re_mul)
def _prove_c_re_mul(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.exact(C.real_ring_eq(ctx, *ctx.goals[0].target.sides))


@exp_laws.theorem
def c_add_rearrange() -> Prop:
    return ForAll(
        [z, w, u_v, v_v],
        Eq(C.add(C.add(z, w), C.add(u_v, v_v)), C.add(u_v, C.add(C.add(z, v_v), w))),
    )


@exp_laws.proof(c_add_rearrange)
def _prove_c_add_rearrange(ctx: ProofContext) -> None:
    for _ in range(4):
        ctx.intro()
    ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))


@exp_laws.theorem
def c_add_mul_distrib() -> Prop:
    return ForAll([z, w, u_v], Eq(C.mul(C.add(z, w), u_v), C.add(C.mul(z, u_v), C.mul(w, u_v))))


@exp_laws.proof(c_add_mul_distrib)
def _prove_c_add_mul_distrib(ctx: ProofContext) -> None:
    for _ in range(3):
        ctx.intro()
    ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))


@exp_laws.theorem
def c_of_real_add() -> Prop:
    return ForAll([r, s], Eq(C.add(C.of_real(r), C.of_real(s)), C.of_real(R.add(r, s))))


@exp_laws.proof(c_of_real_add)
def _prove_c_of_real_add(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))


@exp_laws.theorem
def c_of_real_mul() -> Prop:
    return ForAll([r, s], Eq(C.mul(C.of_real(r), C.of_real(s)), C.of_real(R.mul(r, s))))


@exp_laws.proof(c_of_real_mul)
def _prove_c_of_real_mul(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))


@exp_laws.theorem
def c_cancel_pos_real() -> Prop:
    return ForAll(
        [r, z, w],
        R.lt(R.zero, r) >> (Eq(C.mul(C.of_real(r), z), C.mul(C.of_real(r), w)) >> Eq(z, w)),
    )


@exp_laws.proof(c_cancel_pos_real)
def _prove_c_cancel_pos_real(ctx: ProofContext) -> None:
    r0, z0, w0 = ctx.intro(), ctx.intro(), ctx.intro()
    hr, heq = ctx.intro(), ctx.intro()
    inv_eq = _use(ctx, R.mul_inv, (r0,), AN.ne_of_pos(ctx, r0, hr))
    inv_c = C.of_real(R.inv(r0))
    rc = C.of_real(r0)
    u_r = AN._var("_u", R.Real, r0)
    u_c = AN._var("_u", C.Complex, z0, w0)
    # inv_c * rc = of_real(r0 * inv(r0)) = 1
    prod_one = ctx.trans(
        ctx.trans(
            _law(ctx, c_of_real_mul, R.inv(r0), r0),
            ctx.congr(_law(ctx, R.mul_comm, R.inv(r0), r0), (u_r, C.of_real(u_r))),
        ),
        ctx.congr(inv_eq, (u_r, C.of_real(u_r))),
    )
    ctx.exact(
        chain(
            ctx,
            ctx.symm(_law(ctx, C.one_mul, z0)),
            ctx.congr(ctx.symm(prod_one), (u_c, C.mul(u_c, z0))),
            _law(ctx, C.mul_assoc, inv_c, rc, z0),
            ctx.congr(heq, (u_c, C.mul(inv_c, u_c))),
            ctx.symm(_law(ctx, C.mul_assoc, inv_c, rc, w0)),
            ctx.congr(prod_one, (u_c, C.mul(u_c, w0))),
            _law(ctx, C.one_mul, w0),
        )
    )


@exp_laws.theorem
def c_sub_of_add() -> Prop:
    return ForAll([z, w, u_v], Eq(C.add(z, w), u_v) >> Eq(C.sub(u_v, w), z))


@exp_laws.proof(c_sub_of_add)
def _prove_c_sub_of_add(ctx: ProofContext) -> None:
    for _ in range(3):
        ctx.intro()
    h = ctx.intro()
    ctx.rewrite(h, reverse=True)
    ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))


@exp_laws.theorem
def c_add_assoc_sub() -> Prop:
    return ForAll([z, w], Eq(C.sub(C.add(z, w), z), w))


@exp_laws.proof(c_add_assoc_sub)
def _prove_c_add_assoc_sub(ctx: ProofContext) -> None:
    for _ in range(2):
        ctx.intro()
    ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))


@exp_laws.theorem
def c_mul_sub_add() -> Prop:
    return ForAll([z, w, u_v], Eq(C.add(C.mul(z, C.sub(w, u_v)), C.mul(z, u_v)), C.mul(z, w)))


@exp_laws.proof(c_mul_sub_add)
def _prove_c_mul_sub_add(ctx: ProofContext) -> None:
    for _ in range(3):
        ctx.intro()
    ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))


@exp_laws.theorem
def c_mul_left_comm() -> Prop:
    return ForAll([z, w, u_v], Eq(C.mul(z, C.mul(w, u_v)), C.mul(w, C.mul(z, u_v))))


@exp_laws.proof(c_mul_left_comm)
def _prove_c_mul_left_comm(ctx: ProofContext) -> None:
    for _ in range(3):
        ctx.intro()
    ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))


@exp_laws.theorem
def c_mul_of_real_add() -> Prop:
    return ForAll(
        [r, s, z, w],
        Eq(
            C.add(C.mul(C.mul(C.of_real(r), z), w), C.mul(z, C.mul(C.of_real(s), w))),
            C.mul(C.of_real(R.add(r, s)), C.mul(z, w)),
        ),
    )


@exp_laws.proof(c_mul_of_real_add)
def _prove_c_mul_of_real_add(ctx: ProofContext) -> None:
    r0, s0, z0, w0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    rc, sc = C.of_real(r0), C.of_real(s0)
    ctx.rewrite(_law(ctx, C.mul_assoc, rc, z0, w0))
    ctx.rewrite(_law(ctx, c_mul_left_comm, z0, sc, w0))
    ctx.rewrite(_law(ctx, c_add_mul_distrib, rc, sc, C.mul(z0, w0)), reverse=True)
    ctx.rewrite(_law(ctx, c_of_real_add, r0, s0))
    ctx.rfl()


@exp_laws.theorem
def c_mul_of_real_step() -> Prop:
    return ForAll(
        [r, s, z, w],
        Eq(
            C.mul(C.of_real(r), C.mul(C.mul(z, w), C.of_real(s))),
            C.mul(C.mul(w, z), C.of_real(R.mul(r, s))),
        ),
    )


@exp_laws.proof(c_mul_of_real_step)
def _prove_c_mul_of_real_step(ctx: ProofContext) -> None:
    r0, s0, z0, w0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    rc, sc = C.of_real(r0), C.of_real(s0)
    ctx.rewrite(_law(ctx, c_mul_left_comm, rc, C.mul(z0, w0), sc))
    ctx.rewrite(_law(ctx, C.mul_comm, z0, w0))
    ctx.rewrite(_law(ctx, c_of_real_mul, r0, s0))
    ctx.rfl()


@exp_laws.theorem
def c_mul_of_real_step2() -> Prop:
    return ForAll([r, z, w], Eq(C.mul(C.mul(w, z), C.of_real(r)), C.mul(w, C.mul(z, C.of_real(r)))))


@exp_laws.proof(c_mul_of_real_step2)
def _prove_c_mul_of_real_step2(ctx: ProofContext) -> None:
    r0, z0, w0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.exact(_law(ctx, C.mul_assoc, w0, z0, C.of_real(r0)))


def majorant(r_: Term) -> Term:
    k_ = AN._var("k", N.Nat, r_)
    return Lam(k_, T.term(r_, k_))


def _inv_one(ctx: ProofContext) -> Fact:
    """R.inv(R.one) = R.one."""
    one_ne_zero = ctx.have(Eq(R.one, R.zero) >> Falsehood)
    with ctx.focus():
        h = ctx.intro()
        ctx.exact(ctx.mp(ctx.thm(R.zero_ne_one), ctx.symm(h)))
    mul_eq = _use(ctx, R.mul_inv, (R.one,), one_ne_zero)
    return ctx.trans(ctx.symm(_law(ctx, R.one_mul, R.inv(R.one))), mul_eq)


def _of_nat_succ_inv(ctx: ProofContext, k0: Term) -> Fact:
    """P.of_nat(S(k0)) * R.inv(P.of_nat(S(k0))) = R.one."""
    val = P.of_nat(N.succ(k0))
    pos = _law(ctx, P.of_nat_succ_pos, k0)
    return _use(ctx, R.mul_inv, (val,), AN.ne_of_pos(ctx, val, pos))


def _mul_inv_cancel_left(ctx: ProofContext, a_t: Term, b_t: Term, a_pos: Fact, b_pos: Fact) -> Fact:
    """a * inv(a * b) = inv(b) for a > 0, b > 0."""
    ab = R.mul(a_t, b_t)
    ab_pos = _use(ctx, R.mul_pos, (a_t, b_t), a_pos, b_pos)
    ab_inv = _use(ctx, R.mul_inv, (ab,), AN.ne_of_pos(ctx, ab, ab_pos))
    b_inv = _use(ctx, R.mul_inv, (b_t,), AN.ne_of_pos(ctx, b_t, b_pos))
    u = AN._var("_u", R.Real, a_t, b_t)
    # a * inv(a*b) = (a * inv(a*b)) * (b * inv(b)) = ((a*b) * inv(a*b)) * inv(b) = 1 * inv(b) = inv(b)
    lhs = R.mul(a_t, R.inv(ab))
    rhs = R.inv(b_t)
    s1 = R.ring_eq(ctx, lhs, R.mul(lhs, R.one))
    s2 = ctx.congr(ctx.symm(b_inv), (u, R.mul(lhs, u)))
    s3 = R.ring_eq(ctx, R.mul(lhs, R.mul(b_t, rhs)), R.mul(R.mul(ab, R.inv(ab)), rhs))
    s4 = ctx.congr(ab_inv, (u, R.mul(u, rhs)))
    s5 = R.ring_eq(ctx, R.mul(R.one, rhs), rhs)
    return chain(ctx, s1, s2, s3, s4, s5)


# --- basic values & symmetries ----------------------------------------------------------


@exp_laws.theorem
def exp_zero() -> Prop:
    return Eq(E.exp(C.zero), C.one)


@exp_laws.proof(exp_zero)
def _prove_exp_zero(ctx: ProofContext) -> None:
    seq = E.exp_terms(C.zero)
    inv1 = _inv_one(ctx)
    ps_one = ctx.have(ForAll(n, Eq(CA.partial_sum(seq, N.succ(n)), C.one)))
    with ctx.focus():
        ctx.induction()
        with ctx.focus():
            ctx.rewrite(_law(ctx, CA.partial_sum_succ, seq, N.zero))
            ctx.rewrite(_law(ctx, CA.partial_sum_zero, seq))
            ctx.rewrite(_law(ctx, CP.pow_zero, C.zero))
            ctx.rewrite(_law(ctx, P.factorial_zero))
            ctx.rewrite(inv1)
            ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))
        with ctx.focus():
            k0, ih = ctx.intro(), ctx.intro()
            ctx.rewrite(_law(ctx, CA.partial_sum_succ, seq, N.succ(k0)))
            ctx.rewrite(ih)
            ctx.rewrite(_law(ctx, CP.pow_succ, C.zero, k0))
            ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))
    # partial_sum(seq, S(n)) tends to exp(0) and equals const(1), so exp(0) = 1
    conv_exp = _law(ctx, E.exp, C.zero)
    grows = ctx.have(ForAll(n, NO.le(n, N.succ(n))))
    with ctx.focus():
        ctx.exact(_law(ctx, NO.le_succ, ctx.intro()))
    shifted_re = _use(
        ctx,
        S.tends_subsequence,
        (CA.real_parts(CA.partials(seq)), C.re(E.exp(C.zero)), Lam(n, N.succ(n))),
        grows,
        ctx.and_left(conv_exp),
    )
    shifted_im = _use(
        ctx,
        S.tends_subsequence,
        (CA.imag_parts(CA.partials(seq)), C.im(E.exp(C.zero)), Lam(n, N.succ(n))),
        grows,
        ctx.and_right(conv_exp),
    )
    re_const = ctx.have(ForAll(n, Eq(C.re(CA.partial_sum(seq, N.succ(n))), R.one)))
    with ctx.focus():
        k0 = ctx.intro()
        ctx.rewrite(ctx.spec(ps_one, k0))
        ctx.exact(_law(ctx, C.re_mk, R.one, R.zero))
    im_const = ctx.have(ForAll(n, Eq(C.im(CA.partial_sum(seq, N.succ(n))), R.zero)))
    with ctx.focus():
        k0 = ctx.intro()
        ctx.rewrite(ctx.spec(ps_one, k0))
        ctx.exact(_law(ctx, C.im_mk, R.one, R.zero))
    re_eq = _use(
        ctx,
        AN.tends_unique,
        (Lam(n, R.one), C.re(E.exp(C.zero)), R.one),
        _use(
            ctx,
            S.tends_congr,
            (Lam(n, C.re(CA.partial_sum(seq, N.succ(n)))), Lam(n, R.one), C.re(E.exp(C.zero))),
            re_const,
            shifted_re,
        ),
        _law(ctx, AN.tends_const, R.one),
    )
    im_eq = _use(
        ctx,
        AN.tends_unique,
        (Lam(n, R.zero), C.im(E.exp(C.zero)), R.zero),
        _use(
            ctx,
            S.tends_congr,
            (Lam(n, C.im(CA.partial_sum(seq, N.succ(n)))), Lam(n, R.zero), C.im(E.exp(C.zero))),
            im_const,
            shifted_im,
        ),
        _law(ctx, AN.tends_const, R.zero),
    )
    ctx.exact(
        _use(
            ctx,
            C.ext,
            (E.exp(C.zero), C.one),
            ctx.trans(re_eq, ctx.symm(_law(ctx, C.re_mk, R.one, R.zero))),
            ctx.trans(im_eq, ctx.symm(_law(ctx, C.im_mk, R.one, R.zero))),
        )
    )


@exp_laws.theorem
def cos_zero() -> Prop:
    return Eq(E.cos(R.zero), R.one)


@exp_laws.proof(cos_zero)
def _prove_cos_zero(ctx: ProofContext) -> None:
    e0 = _law(ctx, E.euler, R.zero)
    # exp(i * 0) = exp(0) = 1
    iz0 = C.ring_eq(ctx, E.imaginary(R.zero), C.zero)
    lhs_eq = ctx.trans(ctx.congr(iz0, (z, E.exp(z))), ctx.thm(exp_zero))
    comb = ctx.trans(ctx.symm(lhs_eq), e0)  # 1 = of_real(cos 0) + i * of_real(sin 0)
    re_eq = ctx.congr(comb, (z, C.re(z)))
    rhs = C.add(C.of_real(E.cos(R.zero)), C.mul(C.i, C.of_real(E.sin(R.zero))))
    _, _, re_rhs, _ = C._parts(ctx, rhs)
    ctx.exact(
        chain(
            ctx,
            R.ring_eq(
                ctx,
                E.cos(R.zero),
                R.add(E.cos(R.zero), R.sub(R.mul(R.zero, E.sin(R.zero)), R.mul(R.one, R.zero))),
            ),
            ctx.symm(re_rhs),
            ctx.symm(re_eq),
            _law(ctx, C.re_mk, R.one, R.zero),
        )
    )


@exp_laws.theorem
def sin_zero() -> Prop:
    return Eq(E.sin(R.zero), R.zero)


@exp_laws.proof(sin_zero)
def _prove_sin_zero(ctx: ProofContext) -> None:
    e0 = _law(ctx, E.euler, R.zero)
    iz0 = C.ring_eq(ctx, E.imaginary(R.zero), C.zero)
    lhs_eq = ctx.trans(ctx.congr(iz0, (z, E.exp(z))), ctx.thm(exp_zero))
    comb = ctx.trans(ctx.symm(lhs_eq), e0)
    im_eq = ctx.congr(comb, (z, C.im(z)))
    rhs = C.add(C.of_real(E.cos(R.zero)), C.mul(C.i, C.of_real(E.sin(R.zero))))
    _, _, _, im_rhs = C._parts(ctx, rhs)
    ctx.exact(
        chain(
            ctx,
            R.ring_eq(
                ctx,
                E.sin(R.zero),
                R.add(R.zero, R.add(R.mul(R.zero, R.zero), R.mul(R.one, E.sin(R.zero)))),
            ),
            ctx.symm(im_rhs),
            ctx.symm(im_eq),
            _law(ctx, C.im_mk, R.one, R.zero),
        )
    )


@exp_laws.theorem
def pow_neg_even() -> Prop:
    return ForAll([x, n], Eq(P.pow(R.neg(x), SS.even(n)), P.pow(x, SS.even(n))))


@exp_laws.proof(pow_neg_even)
def _prove_pow_neg_even(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(_law(ctx, N.add_zero, N.zero))
        ctx.rewrite(_law(ctx, P.pow_zero, R.neg(x0)))
        ctx.rewrite(_law(ctx, P.pow_zero, x0))
        ctx.rfl()
    with ctx.focus():
        k0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, SS.even_succ, k0))
        for idx in (N.succ(SS.even(k0)), SS.even(k0)):
            ctx.rewrite(_law(ctx, P.pow_succ, R.neg(x0), idx))
            ctx.rewrite(_law(ctx, P.pow_succ, x0, idx))
        ctx.rewrite(ih)
        ctx.ring()


@exp_laws.theorem
def pow_neg_odd() -> Prop:
    return ForAll([x, n], Eq(P.pow(R.neg(x), SS.odd(n)), R.neg(P.pow(x, SS.odd(n)))))


@exp_laws.proof(pow_neg_odd)
def _prove_pow_neg_odd(ctx: ProofContext) -> None:
    x0, n0 = ctx.intro(), ctx.intro()
    ctx.rewrite(_law(ctx, P.pow_succ, R.neg(x0), SS.even(n0)))
    ctx.rewrite(_law(ctx, P.pow_succ, x0, SS.even(n0)))
    ctx.rewrite(_law(ctx, pow_neg_even, x0, n0))
    ctx.ring()


@exp_laws.theorem
def cos_neg() -> Prop:
    return ForAll(x, Eq(E.cos(R.neg(x)), E.cos(x)))


@exp_laws.proof(cos_neg)
def _prove_cos_neg(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    s1, s2 = E.cos_terms(R.neg(x0)), E.cos_terms(x0)
    same = ctx.have(ForAll(n, Eq(s1(n), s2(n))))
    with ctx.focus():
        k0 = ctx.intro()
        ctx.rewrite(_law(ctx, pow_neg_even, x0, k0))
        ctx.rfl()
    ps_same = _use(ctx, S.partial_sum_congr, (s1, s2), same)
    c1 = _law(ctx, E.cos, R.neg(x0))
    c2 = _law(ctx, E.cos, x0)
    moved = _use(
        ctx, S.tends_congr, (S.partials(s1), S.partials(s2), E.cos(R.neg(x0))), ps_same, c1
    )
    ctx.exact(_use(ctx, AN.tends_unique, (S.partials(s2), E.cos(R.neg(x0)), E.cos(x0)), moved, c2))


@exp_laws.theorem
def sin_neg() -> Prop:
    return ForAll(x, Eq(E.sin(R.neg(x)), R.neg(E.sin(x))))


@exp_laws.proof(sin_neg)
def _prove_sin_neg(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    s1, s2 = E.sin_terms(R.neg(x0)), E.sin_terms(x0)
    neg_s2 = Lam(n, R.neg(s2(n)))
    same = ctx.have(ForAll(n, Eq(s1(n), neg_s2(n))))
    with ctx.focus():
        k0 = ctx.intro()
        ctx.rewrite(_law(ctx, pow_neg_odd, x0, k0))
        ctx.ring()
    ps_same = _use(ctx, S.partial_sum_congr, (s1, neg_s2), same)
    c1 = _law(ctx, E.sin, R.neg(x0))
    neg_ps = ctx.have(ForAll(n, Eq(R.neg(S.partial_sum(s2, n)), S.partial_sum(neg_s2, n))))
    with ctx.focus():
        k0 = ctx.intro()
        ctx.exact(ctx.symm(_law(ctx, S.partial_sum_neg, s2, k0)))
    c2_neg = _use(
        ctx,
        S.tends_congr,
        (Lam(n, R.neg(S.partial_sum(s2, n))), S.partials(neg_s2), R.neg(E.sin(x0))),
        neg_ps,
        _use(ctx, AN.tends_neg, (S.partials(s2), E.sin(x0)), _law(ctx, E.sin, x0)),
    )
    moved = _use(
        ctx, S.tends_congr, (S.partials(s1), S.partials(neg_s2), E.sin(R.neg(x0))), ps_same, c1
    )
    ctx.exact(
        _use(
            ctx,
            AN.tends_unique,
            (S.partials(neg_s2), E.sin(R.neg(x0)), R.neg(E.sin(x0))),
            moved,
            c2_neg,
        )
    )


# --- Cauchy product & exp addition law --------------------------------------------------


@exp_laws.theorem
def succ_sub() -> Prop:
    return ForAll([k, n], NO.le(k, n) >> Eq(M.sub(N.succ(n), k), N.succ(M.sub(n, k))))


@exp_laws.proof(succ_sub)
def _prove_succ_sub(ctx: ProofContext) -> None:
    k0, _n0 = ctx.intro(), ctx.intro()
    d0, hd = ctx.obtain(ctx.intro())  # k0 + d0 = n0
    ctx.rewrite(hd, reverse=True)
    ctx.rewrite(_law(ctx, N.add_succ, k0, d0), reverse=True)
    ctx.rewrite(_law(ctx, M.add_sub_cancel_left, N.succ(d0), k0))
    ctx.rewrite(_law(ctx, M.add_sub_cancel_left, d0, k0))
    ctx.rfl()


@exp_laws.theorem
def c_partial_sum_congr_lt() -> Prop:
    return ForAll(
        [a_c, b_c, n],
        ForAll(k, NO.lt(k, n) >> Eq(a_c(k), b_c(k)))
        >> Eq(CA.partial_sum(a_c, n), CA.partial_sum(b_c, n)),
    )


@exp_laws.proof(c_partial_sum_congr_lt)
def _prove_c_partial_sum_congr_lt(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():
        _ = ctx.intro()
        ctx.rewrite(_law(ctx, CA.partial_sum_zero, a0))
        ctx.rewrite(_law(ctx, CA.partial_sum_zero, b0))
        ctx.rfl()
    with ctx.focus():
        m0, ih = ctx.intro(), ctx.intro()
        h_eq = ctx.intro()
        ctx.rewrite(_law(ctx, CA.partial_sum_succ, a0, m0))
        ctx.rewrite(_law(ctx, CA.partial_sum_succ, b0, m0))
        h_tail = ctx.have(ForAll(k, NO.lt(k, m0) >> Eq(a0(k), b0(k))))
        with ctx.focus():
            k0 = ctx.intro()
            hk = ctx.intro()
            k_lt_sm = _use(ctx, NO.lt_trans, (k0, m0, N.succ(m0)), hk, _law(ctx, NO.lt_succ, m0))
            ctx.exact(ctx.mp(ctx.spec(h_eq, k0), k_lt_sm))
        ctx.rewrite(ctx.mp(ih, h_tail))
        ctx.rewrite(ctx.mp(ctx.spec(h_eq, m0), _law(ctx, NO.lt_succ, m0)))
        ctx.rfl()


@exp_laws.theorem
def c_partial_sum_shift() -> Prop:
    return ForAll(
        [a_c, n],
        Eq(
            CA.partial_sum(a_c, N.succ(n)),
            C.add(a_c(N.zero), CA.partial_sum(Lam(k, a_c(N.succ(k))), n)),
        ),
    )


@exp_laws.proof(c_partial_sum_shift)
def _prove_c_partial_sum_shift(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    shifted = Lam(k, a0(N.succ(k)))
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(_law(ctx, CA.partial_sum_succ, a0, N.zero))
        ctx.rewrite(_law(ctx, CA.partial_sum_zero, a0))
        ctx.rewrite(_law(ctx, CA.partial_sum_zero, shifted))
        ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))
    with ctx.focus():
        m0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, CA.partial_sum_succ, a0, N.succ(m0)))
        ctx.rewrite(_law(ctx, CA.partial_sum_succ, shifted, m0))
        ctx.rewrite(ih)
        ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))


@exp_laws.theorem
def exp_term_succ() -> Prop:
    return ForAll(
        [z, k],
        Eq(
            C.mul(C.of_real(P.of_nat(N.succ(k))), E.exp_term(z, N.succ(k))),
            C.mul(z, E.exp_term(z, k)),
        ),
    )


@exp_laws.proof(exp_term_succ)
def _prove_exp_term_succ(ctx: ProofContext) -> None:
    z0, k0 = ctx.intro(), ctx.intro()
    sk_r = P.of_nat(N.succ(k0))
    fk = P.factorial(k0)
    inv_cancel = _mul_inv_cancel_left(
        ctx, sk_r, fk, _law(ctx, P.of_nat_succ_pos, k0), _law(ctx, P.factorial_pos, k0)
    )
    ctx.rewrite(_law(ctx, CP.pow_succ, z0, k0))
    ctx.rewrite(_law(ctx, P.factorial_succ, k0))
    ctx.rewrite(_law(ctx, c_mul_of_real_step, sk_r, R.inv(R.mul(sk_r, fk)), CP.pow(z0, k0), z0))
    ctx.rewrite(inv_cancel)
    ctx.exact(_law(ctx, c_mul_of_real_step2, R.inv(fk), CP.pow(z0, k0), z0))


@exp_laws.theorem
def exp_term_add() -> Prop:
    return ForAll(
        [z, w, n],
        Eq(
            E.exp_term(C.add(z, w), n),
            CA.partial_sum(Lam(k, C.mul(E.exp_term(z, k), E.exp_term(w, M.sub(n, k)))), N.succ(n)),
        ),
    )


@exp_laws.proof(exp_term_add)
def _prove_exp_term_add(ctx: ProofContext) -> None:
    z0, w0 = ctx.intro(), ctx.intro()
    inv1 = _inv_one(ctx)
    ctx.induction()
    with ctx.focus():
        diag0 = Lam(k, C.mul(E.exp_term(z0, k), E.exp_term(w0, M.sub(N.zero, k))))
        ctx.rewrite(_law(ctx, CA.partial_sum_succ, diag0, N.zero))
        ctx.rewrite(_law(ctx, CA.partial_sum_zero, diag0))
        ctx.rewrite(_law(ctx, M.sub_self, N.zero))
        for base in (C.add(z0, w0), z0, w0):
            ctx.rewrite(_law(ctx, CP.pow_zero, base))
        ctx.rewrite(_law(ctx, P.factorial_zero))
        ctx.rewrite(inv1)
        ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))
    with ctx.focus():
        m0, ih = ctx.intro(), ctx.intro()
        sm_r = P.of_nat(N.succ(m0))
        sm_c = C.of_real(sm_r)
        diag_m = Lam(k, C.mul(E.exp_term(z0, k), E.exp_term(w0, M.sub(m0, k))))
        diag_sm = Lam(k, C.mul(E.exp_term(z0, k), E.exp_term(w0, M.sub(N.succ(m0), k))))

        # Prove sm_c * exp_term(z0 + w0, S(m0)) = sm_c * partial_sum(diag_sm, S(S(m0)))
        scaled_eq = ctx.have(
            Eq(
                C.mul(sm_c, E.exp_term(C.add(z0, w0), N.succ(m0))),
                C.mul(sm_c, CA.partial_sum(diag_sm, N.succ(N.succ(m0)))),
            )
        )
        with ctx.focus():
            # LHS = (z0 + w0) * partial_sum(diag_m, S(m0))
            #     = partial_sum(z0 * diag_m, S(m0)) + partial_sum(w0 * diag_m, S(m0))
            z_seq = Lam(k, C.mul(z0, diag_m(k)))
            w_seq = Lam(k, C.mul(w0, diag_m(k)))
            u_c = AN._var("_u", C.Complex, z0, w0)
            lhs1 = chain(
                ctx,
                _law(ctx, exp_term_succ, C.add(z0, w0), m0),
                ctx.congr(ih, (u_c, C.mul(C.add(z0, w0), u_c))),
                _law(ctx, c_add_mul_distrib, z0, w0, CA.partial_sum(diag_m, N.succ(m0))),
            )
            # Rewrite z_seq(k) = (S(k) * a(S(k))) * b(m0 - k)
            z_seq2 = Lam(
                k,
                C.mul(
                    C.mul(C.of_real(P.of_nat(N.succ(k))), E.exp_term(z0, N.succ(k))),
                    E.exp_term(w0, M.sub(m0, k)),
                ),
            )
            z_congr = ctx.have(ForAll(k, NO.lt(k, N.succ(m0)) >> Eq(z_seq(k), z_seq2(k))))
            with ctx.focus():
                k0 = ctx.intro()
                _ = ctx.intro()
                s_eq = ctx.symm(_law(ctx, exp_term_succ, z0, k0))
                ctx.exact(
                    chain(
                        ctx,
                        ctx.symm(
                            _law(
                                ctx,
                                C.mul_assoc,
                                z0,
                                E.exp_term(z0, k0),
                                E.exp_term(w0, M.sub(m0, k0)),
                            )
                        ),
                        ctx.congr(s_eq, (u_c, C.mul(u_c, E.exp_term(w0, M.sub(m0, k0))))),
                    )
                )
            # Rewrite w_seq(k) = a(k) * (S(m0 - k) * b(S(m0 - k)))
            w_seq2 = Lam(
                k,
                C.mul(
                    E.exp_term(z0, k),
                    C.mul(
                        C.of_real(P.of_nat(N.succ(M.sub(m0, k)))),
                        E.exp_term(w0, N.succ(M.sub(m0, k))),
                    ),
                ),
            )
            w_congr = ctx.have(ForAll(k, NO.lt(k, N.succ(m0)) >> Eq(w_seq(k), w_seq2(k))))
            with ctx.focus():
                k0 = ctx.intro()
                _ = ctx.intro()
                s_eq = ctx.symm(_law(ctx, exp_term_succ, w0, M.sub(m0, k0)))
                ctx.exact(
                    chain(
                        ctx,
                        _law(
                            ctx,
                            c_mul_left_comm,
                            w0,
                            E.exp_term(z0, k0),
                            E.exp_term(w0, M.sub(m0, k0)),
                        ),
                        ctx.congr(s_eq, (u_c, C.mul(E.exp_term(z0, k0), u_c))),
                    )
                )
            z_part = chain(
                ctx,
                ctx.symm(_law(ctx, CA.partial_sum_scale, z0, diag_m, N.succ(m0))),
                _use(ctx, c_partial_sum_congr_lt, (z_seq, z_seq2, N.succ(m0)), z_congr),
                _law(ctx, CA.partial_sum_succ, z_seq2, m0),
            )
            w_part = chain(
                ctx,
                ctx.symm(_law(ctx, CA.partial_sum_scale, w0, diag_m, N.succ(m0))),
                _use(ctx, c_partial_sum_congr_lt, (w_seq, w_seq2, N.succ(m0)), w_congr),
                _law(ctx, c_partial_sum_shift, w_seq2, m0),
            )
            # Combine middle sums of length m0: z_seq2(k) + w_seq2(S(k)) = sm_c * diag_sm(S(k)) for k < m0
            w_seq2_shift = Lam(k, w_seq2(N.succ(k)))
            mid_sum = Lam(k, C.add(z_seq2(k), w_seq2_shift(k)))
            rhs_mid = Lam(k, C.mul(sm_c, diag_sm(N.succ(k))))
            mid_congr = ctx.have(ForAll(k, NO.lt(k, m0) >> Eq(mid_sum(k), rhs_mid(k))))
            with ctx.focus():
                k0 = ctx.intro()
                hk = ctx.intro()  # S(k0) <= m0
                # S(m0 - S(k0)) = S(m0) - S(k0) = m0 - k0
                eq_idx = ctx.trans(
                    ctx.symm(_use(ctx, succ_sub, (N.succ(k0), m0), hk)),
                    _law(ctx, M.succ_sub_succ, m0, k0),
                )
                # S(k0) + (m0 - k0) = S(m0)
                k0_le_m0 = _use(ctx, NO.le_of_lt, (k0, m0), hk)
                sum_idx = chain(
                    ctx,
                    _law(ctx, N.succ_add, k0, M.sub(m0, k0)),
                    ctx.congr(
                        ctx.trans(
                            _law(ctx, N.add_comm, k0, M.sub(m0, k0)),
                            _use(ctx, M.sub_add_cancel, (k0, m0), k0_le_m0),
                        ),
                        (j_n, N.succ(j_n)),
                    ),
                )
                of_nat_sum = ctx.trans(
                    ctx.symm(_law(ctx, P.of_nat_add, N.succ(k0), M.sub(m0, k0))),
                    ctx.congr(sum_idx, (j_n, P.of_nat(j_n))),
                )
                ctx.rewrite(eq_idx)
                ctx.rewrite(_law(ctx, M.succ_sub_succ, m0, k0))
                ctx.rewrite(of_nat_sum, reverse=True)
                ctx.exact(
                    _law(
                        ctx,
                        c_mul_of_real_add,
                        P.of_nat(N.succ(k0)),
                        P.of_nat(M.sub(m0, k0)),
                        E.exp_term(z0, N.succ(k0)),
                        E.exp_term(w0, M.sub(m0, k0)),
                    )
                )

            # Simplify boundary terms: w_seq2(0) = sm_c * diag_sm(0), z_seq2(m0) = sm_c * diag_sm(S(m0))
            b0_eq = ctx.have(Eq(w_seq2(N.zero), C.mul(sm_c, diag_sm(N.zero))))
            with ctx.focus():
                ctx.rewrite(_law(ctx, M.sub_zero, m0))
                ctx.rewrite(_law(ctx, M.sub_zero, N.succ(m0)))
                ctx.exact(
                    _law(
                        ctx,
                        c_mul_left_comm,
                        E.exp_term(z0, N.zero),
                        sm_c,
                        E.exp_term(w0, N.succ(m0)),
                    )
                )
            bm_eq = ctx.have(Eq(z_seq2(m0), C.mul(sm_c, diag_sm(N.succ(m0)))))
            with ctx.focus():
                ctx.rewrite(_law(ctx, M.sub_self, m0))
                ctx.rewrite(_law(ctx, M.sub_self, N.succ(m0)))
                ctx.exact(
                    _law(ctx, C.mul_assoc, sm_c, E.exp_term(z0, N.succ(m0)), E.exp_term(w0, N.zero))
                )

            # Assemble RHS = sm_c * (diag_sm(0) + partial_sum(diag_sm(S(k)), m0) + diag_sm(S(m0)))
            rhs_expanded = chain(
                ctx,
                ctx.symm(_law(ctx, CA.partial_sum_scale, sm_c, diag_sm, N.succ(N.succ(m0)))),
                _law(ctx, c_partial_sum_shift, Lam(k, C.mul(sm_c, diag_sm(k))), N.succ(m0)),
                ctx.congr(
                    _law(ctx, CA.partial_sum_succ, rhs_mid, m0),
                    (u_c, C.add(C.mul(sm_c, diag_sm(N.zero)), u_c)),
                ),
            )
            mid_eq = ctx.trans(
                ctx.symm(_law(ctx, CA.partial_sum_add, z_seq2, w_seq2_shift, m0)),
                _use(ctx, c_partial_sum_congr_lt, (mid_sum, rhs_mid, m0), mid_congr),
            )
            ctx.rewrite(lhs1)
            ctx.rewrite(z_part)
            ctx.rewrite(w_part)
            ctx.rewrite(rhs_expanded)
            ctx.rewrite(b0_eq)
            ctx.rewrite(bm_eq)
            ctx.rewrite(mid_eq, reverse=True)
            ctx.exact(
                _law(
                    ctx,
                    c_add_rearrange,
                    CA.partial_sum(z_seq2, m0),
                    C.mul(sm_c, diag_sm(N.succ(m0))),
                    C.mul(sm_c, diag_sm(N.zero)),
                    CA.partial_sum(w_seq2_shift, m0),
                )
            )

        # Cancel sm_c using c_cancel_pos_real
        ctx.exact(
            _use(
                ctx,
                c_cancel_pos_real,
                (
                    sm_r,
                    E.exp_term(C.add(z0, w0), N.succ(m0)),
                    CA.partial_sum(diag_sm, N.succ(N.succ(m0))),
                ),
                _law(ctx, P.of_nat_succ_pos, m0),
                scaled_eq,
            )
        )


@exp_laws.theorem
def exp_partial_sum_triangle() -> Prop:
    return ForAll(
        [z, w, n],
        Eq(
            CA.partial_sum(E.exp_terms(C.add(z, w)), n),
            CA.partial_sum(
                Lam(i_n, C.mul(E.exp_term(z, i_n), CA.partial_sum(E.exp_terms(w), M.sub(n, i_n)))),
                n,
            ),
        ),
    )


@exp_laws.proof(exp_partial_sum_triangle)
def _prove_exp_partial_sum_triangle(ctx: ProofContext) -> None:
    z0, w0 = ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():
        tri0 = Lam(
            i_n, C.mul(E.exp_term(z0, i_n), CA.partial_sum(E.exp_terms(w0), M.sub(N.zero, i_n)))
        )
        ctx.rewrite(_law(ctx, CA.partial_sum_zero, E.exp_terms(C.add(z0, w0))))
        ctx.rewrite(_law(ctx, CA.partial_sum_zero, tri0))
        ctx.rfl()
    with ctx.focus():
        m0, ih = ctx.intro(), ctx.intro()
        tri_m = Lam(
            i_n, C.mul(E.exp_term(z0, i_n), CA.partial_sum(E.exp_terms(w0), M.sub(m0, i_n)))
        )
        tri_sm = Lam(
            i_n,
            C.mul(E.exp_term(z0, i_n), CA.partial_sum(E.exp_terms(w0), M.sub(N.succ(m0), i_n))),
        )
        diag_m = Lam(i_n, C.mul(E.exp_term(z0, i_n), E.exp_term(w0, M.sub(m0, i_n))))
        split_seq = Lam(i_n, C.add(tri_m(i_n), diag_m(i_n)))

        h_split = ctx.have(ForAll(i_n, NO.lt(i_n, m0) >> Eq(tri_sm(i_n), split_seq(i_n))))
        with ctx.focus():
            i0 = ctx.intro()
            hi = ctx.intro()
            ctx.rewrite(_use(ctx, succ_sub, (i0, m0), _use(ctx, NO.le_of_lt, (i0, m0), hi)))
            ctx.rewrite(_law(ctx, CA.partial_sum_succ, E.exp_terms(w0), M.sub(m0, i0)))
            ctx.exact(
                _law(
                    ctx,
                    C.mul_add,
                    E.exp_term(z0, i0),
                    CA.partial_sum(E.exp_terms(w0), M.sub(m0, i0)),
                    E.exp_term(w0, M.sub(m0, i0)),
                )
            )

        # Last term tri_sm(m0) = a(m0) * S_1(w0) = a(m0) * b(0) = diag_m(m0)
        last_eq = ctx.have(Eq(tri_sm(m0), diag_m(m0)))
        with ctx.focus():
            ctx.rewrite(_use(ctx, succ_sub, (m0, m0), _law(ctx, NO.le_refl, m0)))
            ctx.rewrite(_law(ctx, M.sub_self, m0))
            ctx.rewrite(_law(ctx, CA.partial_sum_succ, E.exp_terms(w0), N.zero))
            ctx.rewrite(_law(ctx, CA.partial_sum_zero, E.exp_terms(w0)))
            ctx.rewrite(_law(ctx, C.zero_add, E.exp_term(w0, N.zero)))
            ctx.rfl()

        ctx.rewrite(_law(ctx, CA.partial_sum_succ, E.exp_terms(C.add(z0, w0)), m0))
        ctx.rewrite(_law(ctx, exp_term_add, z0, w0, m0))
        ctx.rewrite(_law(ctx, CA.partial_sum_succ, diag_m, m0))
        ctx.rewrite(_law(ctx, CA.partial_sum_succ, tri_sm, m0))
        ctx.rewrite(_use(ctx, c_partial_sum_congr_lt, (tri_sm, split_seq, m0), h_split))
        ctx.rewrite(_law(ctx, CA.partial_sum_add, tri_m, diag_m, m0))
        ctx.rewrite(ih)
        ctx.rewrite(last_eq)
        ctx.exact(
            ctx.symm(
                _law(
                    ctx,
                    C.add_assoc,
                    CA.partial_sum(tri_m, m0),
                    CA.partial_sum(diag_m, m0),
                    _app(diag_m, m0),
                )
            )
        )


@exp_laws.theorem
def c_norm_partial_sum_le() -> Prop:
    return ForAll(
        [a_c, n],
        R.le(C.norm(CA.partial_sum(a_c, n)), S.partial_sum(Lam(k, C.norm(a_c(k))), n)),
    )


@exp_laws.proof(c_norm_partial_sum_le)
def _prove_c_norm_partial_sum_le(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    norms = Lam(k, C.norm(a0(k)))
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(_law(ctx, CA.partial_sum_zero, a0))
        ctx.rewrite(_law(ctx, S.partial_sum_zero, norms))
        ctx.rewrite(_law(ctx, C.norm_zero))
        ctx.exact(_law(ctx, R.le_refl, R.zero))
    with ctx.focus():
        m0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, CA.partial_sum_succ, a0, m0))
        ctx.rewrite(_law(ctx, S.partial_sum_succ, norms, m0))
        tri = _law(ctx, C.norm_add_le, CA.partial_sum(a0, m0), a0(m0))
        step = _use(
            ctx,
            AN.add_le_add,
            (
                C.norm(CA.partial_sum(a0, m0)),
                S.partial_sum(norms, m0),
                C.norm(a0(m0)),
                C.norm(a0(m0)),
            ),
            ih,
            _law(ctx, R.le_refl, C.norm(a0(m0))),
        )
        ctx.exact(
            _use(
                ctx,
                R.le_trans,
                (
                    C.norm(C.add(CA.partial_sum(a0, m0), a0(m0))),
                    R.add(C.norm(CA.partial_sum(a0, m0)), C.norm(a0(m0))),
                    R.add(S.partial_sum(norms, m0), C.norm(a0(m0))),
                ),
                tri,
                step,
            )
        )


@exp_laws.theorem
def exp_term_of_real() -> Prop:
    return ForAll([r, n], Eq(E.exp_term(C.of_real(r), n), C.of_real(T.term(r, n))))


@exp_laws.proof(exp_term_of_real)
def _prove_exp_term_of_real(ctx: ProofContext) -> None:
    r0 = ctx.intro()
    pow_eq = ctx.have(ForAll(n, Eq(CP.pow(C.of_real(r0), n), C.of_real(P.pow(r0, n)))))
    with ctx.focus():
        ctx.induction()
        with ctx.focus():
            ctx.rewrite(_law(ctx, CP.pow_zero, C.of_real(r0)))
            ctx.rewrite(_law(ctx, P.pow_zero, r0))
            ctx.rfl()
        with ctx.focus():
            k0, ih = ctx.intro(), ctx.intro()
            ctx.rewrite(_law(ctx, CP.pow_succ, C.of_real(r0), k0))
            ctx.rewrite(_law(ctx, P.pow_succ, r0, k0))
            ctx.rewrite(ih)
            ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))
    n0 = ctx.intro()
    ctx.rewrite(ctx.spec(pow_eq, n0))
    ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))


@exp_laws.theorem
def majorant_partial_sum_triangle() -> Prop:
    return ForAll(
        [r, s, n],
        Eq(
            S.partial_sum(majorant(R.add(r, s)), n),
            S.partial_sum(
                Lam(i_n, R.mul(T.term(r, i_n), S.partial_sum(majorant(s), M.sub(n, i_n)))),
                n,
            ),
        ),
    )


@exp_laws.proof(majorant_partial_sum_triangle)
def _prove_majorant_partial_sum_triangle(ctx: ProofContext) -> None:
    r0, s0, n0 = ctx.intro(), ctx.intro(), ctx.intro()

    def _re_exp_ps(val: Term, count: Term) -> Fact:
        """C.re(CA.partial_sum(exp_terms(of_real(val)), count)) = S.partial_sum(majorant(val), count)."""
        eq_all = ctx.have(
            ForAll(
                k,
                Eq(
                    C.re(CA.partial_sum(E.exp_terms(C.of_real(val)), k)),
                    S.partial_sum(majorant(val), k),
                ),
            )
        )
        with ctx.focus():
            ctx.induction()
            with ctx.focus():
                ctx.rewrite(_law(ctx, CA.partial_sum_zero, E.exp_terms(C.of_real(val))))
                ctx.rewrite(_law(ctx, S.partial_sum_zero, majorant(val)))
                ctx.exact(_law(ctx, C.re_mk, R.zero, R.zero))
            with ctx.focus():
                j0, ih = ctx.intro(), ctx.intro()
                ctx.rewrite(_law(ctx, CA.partial_sum_succ, E.exp_terms(C.of_real(val)), j0))
                ctx.rewrite(_law(ctx, S.partial_sum_succ, majorant(val), j0))
                ctx.rewrite(_law(ctx, exp_term_of_real, val, j0))
                ctx.rewrite(
                    _law(
                        ctx,
                        c_re_add,
                        CA.partial_sum(E.exp_terms(C.of_real(val)), j0),
                        C.of_real(T.term(val, j0)),
                    )
                )
                ctx.rewrite(_law(ctx, C.re_mk, T.term(val, j0), R.zero))
                ctx.rewrite(ih)
                ctx.rfl()
        return ctx.spec(eq_all, count)

    def _im_exp_ps(val: Term, count: Term) -> Fact:
        eq_all = ctx.have(
            ForAll(k, Eq(C.im(CA.partial_sum(E.exp_terms(C.of_real(val)), k)), R.zero))
        )
        with ctx.focus():
            ctx.induction()
            with ctx.focus():
                ctx.rewrite(_law(ctx, CA.partial_sum_zero, E.exp_terms(C.of_real(val))))
                ctx.exact(_law(ctx, C.im_mk, R.zero, R.zero))
            with ctx.focus():
                j0, ih = ctx.intro(), ctx.intro()
                ctx.rewrite(_law(ctx, CA.partial_sum_succ, E.exp_terms(C.of_real(val)), j0))
                ctx.rewrite(_law(ctx, exp_term_of_real, val, j0))
                ctx.rewrite(
                    _law(
                        ctx,
                        c_im_add,
                        CA.partial_sum(E.exp_terms(C.of_real(val)), j0),
                        C.of_real(T.term(val, j0)),
                    )
                )
                ctx.rewrite(_law(ctx, C.im_mk, T.term(val, j0), R.zero))
                ctx.rewrite(ih)
                ctx.ring()
        return ctx.spec(eq_all, count)

    tri_c = _law(ctx, exp_partial_sum_triangle, C.of_real(r0), C.of_real(s0), n0)
    add_of = C.ring_eq(ctx, C.add(C.of_real(r0), C.of_real(s0)), C.of_real(R.add(r0, s0)))
    lhs_re = ctx.trans(
        ctx.symm(_re_exp_ps(R.add(r0, s0), n0)),
        ctx.congr(
            ctx.trans(
                ctx.congr(ctx.symm(add_of), (z, CA.partial_sum(E.exp_terms(z), n0))),
                tri_c,
            ),
            (z, C.re(z)),
        ),
    )
    # Re of RHS of tri_c equals S.partial_sum(Lam(i, T.term(r0, i) * S.partial_sum(maj(s0), n0 - i)), n0)
    c_rhs_seq = Lam(
        i_n,
        C.mul(
            E.exp_term(C.of_real(r0), i_n),
            CA.partial_sum(E.exp_terms(C.of_real(s0)), M.sub(n0, i_n)),
        ),
    )
    r_rhs_seq = Lam(i_n, R.mul(T.term(r0, i_n), S.partial_sum(majorant(s0), M.sub(n0, i_n))))
    rhs_re = ctx.have(
        ForAll(k, Eq(C.re(CA.partial_sum(c_rhs_seq, k)), S.partial_sum(r_rhs_seq, k)))
    )
    with ctx.focus():
        ctx.induction()
        with ctx.focus():
            ctx.rewrite(_law(ctx, CA.partial_sum_zero, c_rhs_seq))
            ctx.rewrite(_law(ctx, S.partial_sum_zero, r_rhs_seq))
            ctx.exact(_law(ctx, C.re_mk, R.zero, R.zero))
        with ctx.focus():
            j0, ih = ctx.intro(), ctx.intro()
            ctx.rewrite(_law(ctx, CA.partial_sum_succ, c_rhs_seq, j0))
            ctx.rewrite(_law(ctx, S.partial_sum_succ, r_rhs_seq, j0))
            ctx.rewrite(_law(ctx, c_re_add, CA.partial_sum(c_rhs_seq, j0), _app(c_rhs_seq, j0)))
            ctx.rewrite(ih)
            ctx.rewrite(_law(ctx, exp_term_of_real, r0, j0))
            ctx.rewrite(
                _law(
                    ctx,
                    c_re_mul,
                    C.of_real(T.term(r0, j0)),
                    CA.partial_sum(E.exp_terms(C.of_real(s0)), M.sub(n0, j0)),
                )
            )
            ctx.rewrite(_law(ctx, C.re_mk, T.term(r0, j0), R.zero))
            ctx.rewrite(_law(ctx, C.im_mk, T.term(r0, j0), R.zero))
            ctx.rewrite(_re_exp_ps(s0, M.sub(n0, j0)))
            ctx.rewrite(_im_exp_ps(s0, M.sub(n0, j0)))
            ctx.ring()
    ctx.exact(ctx.trans(lhs_re, ctx.spec(rhs_re, n0)))


@exp_laws.theorem
def partial_sum_mono_nonneg() -> Prop:
    return ForAll(
        [a_r, m, n],
        ForAll(k, R.le(R.zero, a_r(k)))
        >> (NO.le(m, n) >> R.le(S.partial_sum(a_r, m), S.partial_sum(a_r, n))),
    )


@exp_laws.proof(partial_sum_mono_nonneg)
def _prove_partial_sum_mono_nonneg(ctx: ProofContext) -> None:
    a0, m0, _n0 = ctx.intro(), ctx.intro(), ctx.intro()
    h_nn = ctx.intro()
    d0, hd = ctx.obtain(ctx.intro())  # m0 + d0 = n0
    ctx.rewrite(hd, reverse=True)
    ctx.rewrite(_law(ctx, S.partial_sum_split, a0, m0, d0))
    tail_nn = ctx.have(R.le(R.zero, S.partial_sum(Lam(k, a0(N.add(m0, k))), d0)))
    with ctx.focus():
        h_shift = ctx.have(ForAll(k, R.le(R.zero, a0(N.add(m0, k)))))
        with ctx.focus():
            k0 = ctx.intro()
            ctx.exact(ctx.spec(h_nn, N.add(m0, k0)))
        ctx.exact(
            ctx.spec(_use(ctx, S.partial_sum_nonneg, (Lam(k, a0(N.add(m0, k))),), h_shift), d0)
        )
    step = _use(
        ctx,
        AN.add_le_add,
        (
            S.partial_sum(a0, m0),
            S.partial_sum(a0, m0),
            R.zero,
            S.partial_sum(Lam(k, a0(N.add(m0, k))), d0),
        ),
        _law(ctx, R.le_refl, S.partial_sum(a0, m0)),
        tail_nn,
    )
    u_r = AN._var("_u", R.Real, S.partial_sum(a0, m0))
    ctx.exact(
        ctx.subst(
            _law(ctx, R.add_zero, S.partial_sum(a0, m0)),
            step,
            (
                u_r,
                R.le(
                    u_r, R.add(S.partial_sum(a0, m0), S.partial_sum(Lam(k, a0(N.add(m0, k))), d0))
                ),
            ),
        )
    )


@exp_laws.theorem
def majorant_square_le_double() -> Prop:
    return ForAll(
        [r, s, n],
        R.le(R.zero, r)
        >> (
            R.le(R.zero, s)
            >> R.le(
                R.mul(S.partial_sum(majorant(r), n), S.partial_sum(majorant(s), n)),
                S.partial_sum(majorant(R.add(r, s)), N.add(n, n)),
            )
        ),
    )


@exp_laws.proof(majorant_square_le_double)
def _prove_majorant_square_le_double(ctx: ProofContext) -> None:
    r0, s0, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    hr, hs = ctx.intro(), ctx.intro()
    nn_r = _use(ctx, T.term_nonneg, (r0,), hr)
    nn_s = _use(ctx, T.term_nonneg, (s0,), hs)

    tri_2n = _law(ctx, majorant_partial_sum_triangle, r0, s0, N.add(n0, n0))
    ctx.rewrite(tri_2n)
    f_2n = Lam(i_n, R.mul(T.term(r0, i_n), S.partial_sum(majorant(s0), M.sub(N.add(n0, n0), i_n))))
    f_sq = Lam(i_n, R.mul(T.term(r0, i_n), S.partial_sum(majorant(s0), n0)))

    # 1) M_n(r) * M_n(s) = Σ_{i < n} T.term(r, i) * M_n(s)
    sq_eq = ctx.have(
        Eq(
            R.mul(S.partial_sum(majorant(r0), n0), S.partial_sum(majorant(s0), n0)),
            S.partial_sum(f_sq, n0),
        )
    )
    with ctx.focus():
        ctx.rewrite(
            _law(ctx, R.mul_comm, S.partial_sum(majorant(r0), n0), S.partial_sum(majorant(s0), n0))
        )
        ctx.rewrite(
            _law(ctx, S.partial_sum_scale, S.partial_sum(majorant(s0), n0), majorant(r0), n0),
            reverse=True,
        )
        h_comm = ctx.have(
            ForAll(
                i_n,
                Eq(
                    R.mul(S.partial_sum(majorant(s0), n0), T.term(r0, i_n)),
                    f_sq(i_n),
                ),
            )
        )
        with ctx.focus():
            i0 = ctx.intro()
            ctx.exact(_law(ctx, R.mul_comm, S.partial_sum(majorant(s0), n0), T.term(r0, i0)))
        ctx.exact(
            ctx.spec(
                _use(
                    ctx,
                    S.partial_sum_congr,
                    (Lam(i_n, R.mul(S.partial_sum(majorant(s0), n0), T.term(r0, i_n))), f_sq),
                    h_comm,
                ),
                n0,
            )
        )

    # 2) For all i: if i <= n0 then n0 <= (n0 + n0) - i, wait: partial_sum_le needs ∀k (all k),
    # so use a bounded lemma or prove Σ_{i < n0} f_sq(i) <= Σ_{i < n0} f_2n(i) by induction on m <= n0!
    # Even simpler: prove for all m, le(m, n0) -> S.partial_sum(f_sq, m) <= S.partial_sum(f_2n, m)!
    le_first_half = ctx.have(
        ForAll(m, NO.le(m, n0) >> R.le(S.partial_sum(f_sq, m), S.partial_sum(f_2n, m)))
    )
    with ctx.focus():
        ctx.induction()
        with ctx.focus():
            _ = ctx.intro()
            ctx.rewrite(_law(ctx, S.partial_sum_zero, f_sq))
            ctx.rewrite(_law(ctx, S.partial_sum_zero, f_2n))
            ctx.exact(_law(ctx, R.le_refl, R.zero))
        with ctx.focus():
            m0, ih = ctx.intro(), ctx.intro()
            hm = ctx.intro()  # S(m0) <= n0
            m0_le_n0 = _use(ctx, NO.le_of_lt, (m0, n0), hm)
            ih_m = ctx.mp(ih, m0_le_n0)
            # n0 <= (n0 + n0) - m0: since m0 <= n0, n0 = m0 + d, so (n0+n0) - m0 = n0 + d >= n0!
            d0, hd = ctx.obtain(m0_le_n0)  # m0 + d0 = n0
            n0_le_sub = ctx.have(NO.le(n0, M.sub(N.add(n0, n0), m0)))
            with ctx.focus():
                ctx.exists(d0)
                sub_val = chain(
                    ctx,
                    ctx.congr(ctx.symm(hd), (j_n, M.sub(N.add(j_n, n0), m0))),
                    ctx.congr(_law(ctx, N.add_assoc, m0, d0, n0), (j_n, M.sub(j_n, m0))),
                    _law(ctx, M.add_sub_cancel_left, N.add(d0, n0), m0),
                    _law(ctx, N.add_comm, d0, n0),
                )
                ctx.exact(ctx.symm(sub_val))
            ms_le = _use(
                ctx,
                partial_sum_mono_nonneg,
                (majorant(s0), n0, M.sub(N.add(n0, n0), m0)),
                nn_s,
                n0_le_sub,
            )
            term_le = _use(
                ctx,
                AN.mul_le_mul,
                (
                    T.term(r0, m0),
                    T.term(r0, m0),
                    S.partial_sum(majorant(s0), n0),
                    S.partial_sum(majorant(s0), M.sub(N.add(n0, n0), m0)),
                ),
                ctx.spec(nn_r, m0),
                _law(ctx, R.le_refl, T.term(r0, m0)),
                ctx.spec(_use(ctx, S.partial_sum_nonneg, (majorant(s0),), nn_s), n0),
                ms_le,
            )
            ctx.rewrite(_law(ctx, S.partial_sum_succ, f_sq, m0))
            ctx.rewrite(_law(ctx, S.partial_sum_succ, f_2n, m0))
            ctx.exact(
                _use(
                    ctx,
                    AN.add_le_add,
                    (
                        S.partial_sum(f_sq, m0),
                        S.partial_sum(f_2n, m0),
                        _app(f_sq, m0),
                        _app(f_2n, m0),
                    ),
                    ih_m,
                    term_le,
                )
            )

    # 3) Σ_{i < n0} f_2n(i) <= Σ_{i < n0 + n0} f_2n(i) since f_2n(i) >= 0
    f_2n_nn = ctx.have(ForAll(i_n, R.le(R.zero, _app(f_2n, i_n))))
    with ctx.focus():
        i0 = ctx.intro()
        ctx.exact(
            _use(
                ctx,
                R.mul_nonneg,
                (T.term(r0, i0), S.partial_sum(majorant(s0), M.sub(N.add(n0, n0), i0))),
                ctx.spec(nn_r, i0),
                ctx.spec(
                    _use(ctx, S.partial_sum_nonneg, (majorant(s0),), nn_s), M.sub(N.add(n0, n0), i0)
                ),
            )
        )
    step2 = _use(
        ctx,
        partial_sum_mono_nonneg,
        (f_2n, n0, N.add(n0, n0)),
        f_2n_nn,
        _law(ctx, NO.le_add, n0, n0),
    )
    ctx.rewrite(sq_eq)
    ctx.exact(
        _use(
            ctx,
            R.le_trans,
            (S.partial_sum(f_sq, n0), S.partial_sum(f_2n, n0), S.partial_sum(f_2n, N.add(n0, n0))),
            ctx.mp(ctx.spec(le_first_half, n0), _law(ctx, NO.le_refl, n0)),
            step2,
        )
    )


@exp_laws.theorem
def exp_mul_diff_bound() -> Prop:
    return ForAll(
        [z, w, n],
        R.le(
            C.norm(
                C.sub(
                    C.mul(CA.partial_sum(E.exp_terms(z), n), CA.partial_sum(E.exp_terms(w), n)),
                    CA.partial_sum(E.exp_terms(C.add(z, w)), n),
                )
            ),
            R.sub(
                S.partial_sum(majorant(R.add(C.norm(z), C.norm(w))), N.add(n, n)),
                S.partial_sum(majorant(R.add(C.norm(z), C.norm(w))), n),
            ),
        ),
    )


@exp_laws.proof(exp_mul_diff_bound)
def _prove_exp_mul_diff_bound(ctx: ProofContext) -> None:
    z0, w0, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    nz, nw = C.norm(z0), C.norm(w0)
    nz_nn, nw_nn = _law(ctx, C.norm_nonneg, z0), _law(ctx, C.norm_nonneg, w0)
    sz = CA.partial_sum(E.exp_terms(z0), n0)
    sw = CA.partial_sum(E.exp_terms(w0), n0)
    # Write sz * sw - S_n(z+w) = Σ_{i < n} a_i(z) * (sw - S_{n - i}(w))
    diff_seq = Lam(
        i_n,
        C.mul(
            E.exp_term(z0, i_n),
            C.sub(sw, CA.partial_sum(E.exp_terms(w0), M.sub(n0, i_n))),
        ),
    )
    tri_seq = Lam(
        i_n,
        C.mul(E.exp_term(z0, i_n), CA.partial_sum(E.exp_terms(w0), M.sub(n0, i_n))),
    )
    sq_seq = Lam(i_n, C.mul(E.exp_term(z0, i_n), sw))
    sum_eq = ctx.have(
        Eq(
            C.sub(C.mul(sz, sw), CA.partial_sum(E.exp_terms(C.add(z0, w0)), n0)),
            CA.partial_sum(diff_seq, n0),
        )
    )
    with ctx.focus():
        ctx.rewrite(_law(ctx, exp_partial_sum_triangle, z0, w0, n0))
        # sz * sw = Σ_{i < n} a_i(z) * sw
        sz_sw_eq = ctx.have(Eq(C.mul(sz, sw), CA.partial_sum(sq_seq, n0)))
        with ctx.focus():
            ctx.rewrite(_law(ctx, C.mul_comm, sz, sw))
            ctx.rewrite(_law(ctx, CA.partial_sum_scale, sw, E.exp_terms(z0), n0), reverse=True)
            h_cm = ctx.have(
                ForAll(i_n, NO.lt(i_n, n0) >> Eq(C.mul(sw, E.exp_term(z0, i_n)), sq_seq(i_n)))
            )
            with ctx.focus():
                i0 = ctx.intro()
                _ = ctx.intro()
                ctx.exact(_law(ctx, C.mul_comm, sw, E.exp_term(z0, i0)))
            ctx.exact(
                _use(
                    ctx,
                    c_partial_sum_congr_lt,
                    (Lam(i_n, C.mul(sw, E.exp_term(z0, i_n))), sq_seq, n0),
                    h_cm,
                )
            )
        # Σ_{i < n} diff_seq(i) + Σ_{i < n} tri_seq(i) = Σ_{i < n} sq_seq(i)
        add_back = ctx.have(
            Eq(
                C.add(CA.partial_sum(diff_seq, n0), CA.partial_sum(tri_seq, n0)),
                CA.partial_sum(sq_seq, n0),
            )
        )
        with ctx.focus():
            ctx.rewrite(_law(ctx, CA.partial_sum_add, diff_seq, tri_seq, n0), reverse=True)
            h_pt = ctx.have(
                ForAll(i_n, NO.lt(i_n, n0) >> Eq(C.add(diff_seq(i_n), tri_seq(i_n)), sq_seq(i_n)))
            )
            with ctx.focus():
                i0 = ctx.intro()
                _ = ctx.intro()
                ctx.exact(
                    _law(
                        ctx,
                        c_mul_sub_add,
                        E.exp_term(z0, i0),
                        sw,
                        CA.partial_sum(E.exp_terms(w0), M.sub(n0, i0)),
                    )
                )
            ctx.exact(
                _use(
                    ctx,
                    c_partial_sum_congr_lt,
                    (Lam(i_n, C.add(diff_seq(i_n), tri_seq(i_n))), sq_seq, n0),
                    h_pt,
                )
            )
        ctx.rewrite(sz_sw_eq)
        ctx.exact(
            _use(
                ctx,
                c_sub_of_add,
                (
                    CA.partial_sum(diff_seq, n0),
                    CA.partial_sum(tri_seq, n0),
                    CA.partial_sum(sq_seq, n0),
                ),
                add_back,
            )
        )

    # Bound norm(CA.partial_sum(diff_seq, n0)) <= M_n(nz) * M_n(nw) - M_n(nz + nw)
    r_diff_seq = Lam(
        i_n,
        R.mul(
            T.term(nz, i_n),
            R.sub(S.partial_sum(majorant(nw), n0), S.partial_sum(majorant(nw), M.sub(n0, i_n))),
        ),
    )
    # Termwise bound: for i < n0, norm(diff_seq(i)) <= r_diff_seq(i)
    # Note: for i <= n0, sw - S_{n0 - i}(w) = Σ_{j < i} b((n0 - i) + j), whose norm <= M_n(nw) - M_{n-i}(nw)
    term_bound = ctx.have(
        ForAll(
            m,
            NO.le(m, n0)
            >> R.le(
                S.partial_sum(Lam(i_n, C.norm(_app(diff_seq, i_n))), m),
                S.partial_sum(r_diff_seq, m),
            ),
        )
    )
    with ctx.focus():
        ctx.induction()
        with ctx.focus():
            _ = ctx.intro()
            ctx.rewrite(_law(ctx, S.partial_sum_zero, Lam(i_n, C.norm(_app(diff_seq, i_n)))))
            ctx.rewrite(_law(ctx, S.partial_sum_zero, r_diff_seq))
            ctx.exact(_law(ctx, R.le_refl, R.zero))
        with ctx.focus():
            m0, ih = ctx.intro(), ctx.intro()
            hm = ctx.intro()  # S(m0) <= n0
            m0_le_n0 = _use(ctx, NO.le_of_lt, (m0, n0), hm)
            ih_m = ctx.mp(ih, m0_le_n0)
            # Show norm(sw - S_{n0 - m0}(w)) <= M_{n0}(nw) - M_{n0 - m0}(nw)
            k_rem = M.sub(n0, m0)
            split_n = _use(ctx, M.sub_add_cancel, (m0, n0), m0_le_n0)  # k_rem + m0 = n0
            # By induction on j, CA.partial_sum(seq, k_rem + j) - CA.partial_sum(seq, k_rem) = CA.partial_sum(λt. seq(k_rem + t), j)
            w_shift = Lam(j_n, E.exp_term(w0, N.add(k_rem, j_n)))
            c_tail_eq = ctx.have(
                ForAll(
                    j_n,
                    Eq(
                        CA.partial_sum(E.exp_terms(w0), N.add(k_rem, j_n)),
                        C.add(CA.partial_sum(E.exp_terms(w0), k_rem), CA.partial_sum(w_shift, j_n)),
                    ),
                )
            )
            with ctx.focus():
                ctx.induction()
                with ctx.focus():
                    ctx.rewrite(_law(ctx, N.add_zero, k_rem))
                    ctx.rewrite(_law(ctx, CA.partial_sum_zero, w_shift))
                    ctx.exact(
                        ctx.symm(_law(ctx, C.add_zero, CA.partial_sum(E.exp_terms(w0), k_rem)))
                    )
                with ctx.focus():
                    j0, ihj = ctx.intro(), ctx.intro()
                    ctx.rewrite(_law(ctx, N.add_succ, k_rem, j0))
                    ctx.rewrite(_law(ctx, CA.partial_sum_succ, E.exp_terms(w0), N.add(k_rem, j0)))
                    ctx.rewrite(_law(ctx, CA.partial_sum_succ, w_shift, j0))
                    ctx.rewrite(ihj)
                    ctx.exact(
                        _law(
                            ctx,
                            C.add_assoc,
                            CA.partial_sum(E.exp_terms(w0), k_rem),
                            CA.partial_sum(w_shift, j0),
                            _app(w_shift, j0),
                        )
                    )
            diff_w_eq = chain(
                ctx,
                ctx.congr(
                    ctx.symm(split_n),
                    (
                        j_n,
                        C.sub(
                            CA.partial_sum(E.exp_terms(w0), j_n),
                            CA.partial_sum(E.exp_terms(w0), k_rem),
                        ),
                    ),
                ),
                ctx.congr(
                    ctx.spec(c_tail_eq, m0),
                    (z, C.sub(z, CA.partial_sum(E.exp_terms(w0), k_rem))),
                ),
                _law(
                    ctx,
                    c_add_assoc_sub,
                    CA.partial_sum(E.exp_terms(w0), k_rem),
                    CA.partial_sum(w_shift, m0),
                ),
            )
            # norm(CA.partial_sum(w_shift, m0)) <= S.partial_sum(λj. T.term(nw, k_rem + j), m0)
            #                                    = S.partial_sum(majorant(nw), n0) - S.partial_sum(majorant(nw), k_rem)
            norm_w_eq = ctx.have(
                ForAll(j_n, Eq(C.norm(_app(w_shift, j_n)), T.term(nw, N.add(k_rem, j_n))))
            )
            with ctx.focus():
                j0 = ctx.intro()
                ctx.exact(_law(ctx, E.norm_exp_term, w0, N.add(k_rem, j0)))
            r_tail_eq = chain(
                ctx,
                ctx.spec(
                    _use(
                        ctx,
                        S.partial_sum_congr,
                        (
                            Lam(j_n, C.norm(_app(w_shift, j_n))),
                            Lam(j_n, T.term(nw, N.add(k_rem, j_n))),
                        ),
                        norm_w_eq,
                    ),
                    m0,
                ),
                R.ring_eq(
                    ctx,
                    S.partial_sum(Lam(j_n, T.term(nw, N.add(k_rem, j_n))), m0),
                    R.sub(
                        R.add(
                            S.partial_sum(majorant(nw), k_rem),
                            S.partial_sum(Lam(j_n, T.term(nw, N.add(k_rem, j_n))), m0),
                        ),
                        S.partial_sum(majorant(nw), k_rem),
                    ),
                ),
                ctx.congr(
                    ctx.symm(_law(ctx, S.partial_sum_split, majorant(nw), k_rem, m0)),
                    (r, R.sub(r, S.partial_sum(majorant(nw), k_rem))),
                ),
                ctx.congr(
                    split_n,
                    (
                        j_n,
                        R.sub(S.partial_sum(majorant(nw), j_n), S.partial_sum(majorant(nw), k_rem)),
                    ),
                ),
            )
            w_bound = ctx.subst(
                r_tail_eq,
                ctx.subst(
                    ctx.symm(diff_w_eq),
                    _law(ctx, c_norm_partial_sum_le, w_shift, m0),
                    (z, R.le(C.norm(z), S.partial_sum(Lam(j_n, C.norm(_app(w_shift, j_n))), m0))),
                ),
                (r, R.le(C.norm(C.sub(sw, CA.partial_sum(E.exp_terms(w0), k_rem))), r)),
            )
            # Multiply by norm(exp_term(z0, m0)) = T.term(nz, m0) >= 0
            term_le = ctx.have(R.le(C.norm(_app(diff_seq, m0)), _app(r_diff_seq, m0)))
            with ctx.focus():
                ctx.rewrite(
                    _law(
                        ctx,
                        C.norm_mul,
                        E.exp_term(z0, m0),
                        C.sub(sw, CA.partial_sum(E.exp_terms(w0), k_rem)),
                    )
                )
                ctx.rewrite(_law(ctx, E.norm_exp_term, z0, m0))
                ctx.exact(
                    _use(
                        ctx,
                        AN.mul_le_mul,
                        (
                            T.term(nz, m0),
                            T.term(nz, m0),
                            C.norm(C.sub(sw, CA.partial_sum(E.exp_terms(w0), k_rem))),
                            R.sub(
                                S.partial_sum(majorant(nw), n0), S.partial_sum(majorant(nw), k_rem)
                            ),
                        ),
                        ctx.spec(_use(ctx, T.term_nonneg, (nz,), nz_nn), m0),
                        _law(ctx, R.le_refl, T.term(nz, m0)),
                        _law(ctx, C.norm_nonneg, C.sub(sw, CA.partial_sum(E.exp_terms(w0), k_rem))),
                        w_bound,
                    )
                )
            ctx.rewrite(_law(ctx, S.partial_sum_succ, Lam(i_n, C.norm(_app(diff_seq, i_n))), m0))
            ctx.rewrite(_law(ctx, S.partial_sum_succ, r_diff_seq, m0))
            ctx.exact(
                _use(
                    ctx,
                    AN.add_le_add,
                    (
                        S.partial_sum(Lam(i_n, C.norm(_app(diff_seq, i_n))), m0),
                        S.partial_sum(r_diff_seq, m0),
                        C.norm(_app(diff_seq, m0)),
                        _app(r_diff_seq, m0),
                    ),
                    ih_m,
                    term_le,
                )
            )

    # S.partial_sum(r_diff_seq, n0) = M_n(nz) * M_n(nw) - M_n(nz + nw)
    r_diff_eq = ctx.have(
        Eq(
            S.partial_sum(r_diff_seq, n0),
            R.sub(
                R.mul(S.partial_sum(majorant(nz), n0), S.partial_sum(majorant(nw), n0)),
                S.partial_sum(majorant(R.add(nz, nw)), n0),
            ),
        )
    )
    with ctx.focus():
        r_sq = Lam(i_n, R.mul(T.term(nz, i_n), S.partial_sum(majorant(nw), n0)))
        r_tri = Lam(i_n, R.mul(T.term(nz, i_n), S.partial_sum(majorant(nw), M.sub(n0, i_n))))
        ctx.rewrite(_law(ctx, majorant_partial_sum_triangle, nz, nw, n0))
        h_add = ctx.have(ForAll(i_n, Eq(R.add(r_diff_seq(i_n), r_tri(i_n)), r_sq(i_n))))
        with ctx.focus():
            _ = ctx.intro()
            ctx.ring()
        back = ctx.trans(
            ctx.symm(_law(ctx, S.partial_sum_add, r_diff_seq, r_tri, n0)),
            ctx.spec(
                _use(
                    ctx,
                    S.partial_sum_congr,
                    (Lam(i_n, R.add(r_diff_seq(i_n), r_tri(i_n))), r_sq),
                    h_add,
                ),
                n0,
            ),
        )
        sq_id = ctx.have(
            Eq(
                S.partial_sum(r_sq, n0),
                R.mul(S.partial_sum(majorant(nz), n0), S.partial_sum(majorant(nw), n0)),
            )
        )
        with ctx.focus():
            h_cm = ctx.have(
                ForAll(i_n, Eq(r_sq(i_n), R.mul(S.partial_sum(majorant(nw), n0), T.term(nz, i_n))))
            )
            with ctx.focus():
                i0 = ctx.intro()
                ctx.exact(_law(ctx, R.mul_comm, T.term(nz, i0), S.partial_sum(majorant(nw), n0)))
            ctx.rewrite(
                ctx.spec(
                    _use(
                        ctx,
                        S.partial_sum_congr,
                        (r_sq, Lam(i_n, R.mul(S.partial_sum(majorant(nw), n0), T.term(nz, i_n)))),
                        h_cm,
                    ),
                    n0,
                )
            )
            ctx.rewrite(
                _law(ctx, S.partial_sum_scale, S.partial_sum(majorant(nw), n0), majorant(nz), n0)
            )
            ctx.exact(
                _law(
                    ctx,
                    R.mul_comm,
                    S.partial_sum(majorant(nw), n0),
                    S.partial_sum(majorant(nz), n0),
                )
            )
        ctx.rewrite(sq_id, reverse=True)
        ctx.rewrite(back, reverse=True)
        ctx.ring()

    # Chain: norm(diff) <= Σ norm(diff_seq) <= M_n(nz)*M_n(nw) - M_n(nz+nw) <= M_{2n}(nz+nw) - M_n(nz+nw)
    u_c = AN._var("_u", C.Complex, z0, w0)
    step1 = ctx.subst(
        ctx.symm(sum_eq),
        _law(ctx, c_norm_partial_sum_le, diff_seq, n0),
        (u_c, R.le(C.norm(u_c), S.partial_sum(Lam(i_n, C.norm(_app(diff_seq, i_n))), n0))),
    )
    step2 = ctx.subst(
        r_diff_eq,
        ctx.mp(ctx.spec(term_bound, n0), _law(ctx, NO.le_refl, n0)),
        (r, R.le(S.partial_sum(Lam(i_n, C.norm(_app(diff_seq, i_n))), n0), r)),
    )
    sq_le = _use(ctx, majorant_square_le_double, (nz, nw, n0), nz_nn, nw_nn)
    neg_mn = R.neg(S.partial_sum(majorant(R.add(nz, nw)), n0))
    step3 = _use(
        ctx,
        AN.add_le_add,
        (
            R.mul(S.partial_sum(majorant(nz), n0), S.partial_sum(majorant(nw), n0)),
            S.partial_sum(majorant(R.add(nz, nw)), N.add(n0, n0)),
            neg_mn,
            neg_mn,
        ),
        sq_le,
        _law(ctx, R.le_refl, neg_mn),
    )
    ctx.exact(
        _use(
            ctx,
            R.le_trans,
            (
                C.norm(C.sub(C.mul(sz, sw), CA.partial_sum(E.exp_terms(C.add(z0, w0)), n0))),
                R.sub(
                    R.mul(S.partial_sum(majorant(nz), n0), S.partial_sum(majorant(nw), n0)),
                    S.partial_sum(majorant(R.add(nz, nw)), n0),
                ),
                R.sub(
                    S.partial_sum(majorant(R.add(nz, nw)), N.add(n0, n0)),
                    S.partial_sum(majorant(R.add(nz, nw)), n0),
                ),
            ),
            _use(
                ctx,
                R.le_trans,
                (
                    C.norm(C.sub(C.mul(sz, sw), CA.partial_sum(E.exp_terms(C.add(z0, w0)), n0))),
                    S.partial_sum(Lam(i_n, C.norm(_app(diff_seq, i_n))), n0),
                    R.sub(
                        R.mul(S.partial_sum(majorant(nz), n0), S.partial_sum(majorant(nw), n0)),
                        S.partial_sum(majorant(R.add(nz, nw)), n0),
                    ),
                ),
                step1,
                step2,
            ),
            step3,
        )
    )


@exp_laws.theorem
def exp_add() -> Prop:
    return ForAll([z, w], Eq(E.exp(C.add(z, w)), C.mul(E.exp(z), E.exp(w))))


@exp_laws.proof(exp_add)
def _prove_exp_add(ctx: ProofContext) -> None:
    z0, w0 = ctx.intro(), ctx.intro()
    nz, nw = C.norm(z0), C.norm(w0)
    rs = R.add(nz, nw)
    rs_nn = _use(
        ctx,
        AN.add_le_add,
        (R.zero, nz, R.zero, nw),
        _law(ctx, C.norm_nonneg, z0),
        _law(ctx, C.norm_nonneg, w0),
    )
    rs_nn = ctx.subst(_law(ctx, R.add_zero, R.zero), rs_nn, (r, R.le(r, rs)))
    # Majorant sum converges to L, so M_{2n} - M_n -> 0
    l0, hl = ctx.obtain(_use(ctx, T.exponential_majorant_summable, (rs,), rs_nn))
    grows = ctx.have(ForAll(n, NO.le(n, N.add(n, n))))
    with ctx.focus():
        k0 = ctx.intro()
        ctx.exact(_law(ctx, NO.le_add, k0, k0))
    hl2 = _use(
        ctx,
        S.tends_subsequence,
        (S.partials(majorant(rs)), l0, Lam(n, N.add(n, n))),
        grows,
        hl,
    )
    bound_seq = Lam(
        n, R.sub(S.partial_sum(majorant(rs), N.add(n, n)), S.partial_sum(majorant(rs), n))
    )
    bound_zero = ctx.subst(
        R.ring_eq(ctx, R.sub(l0, l0), R.zero),
        _use(
            ctx,
            AN.tends_sub,
            (Lam(n, S.partial_sum(majorant(rs), N.add(n, n))), S.partials(majorant(rs)), l0, l0),
            hl2,
            hl,
        ),
        (r, AN.tends(bound_seq, r)),
    )

    # diff(n) = S_n(z)*S_n(w) - S_n(z+w) tends to 0 (both real & imag parts bounded by norm <= bound_seq(n))
    diff_c = Lam(
        n,
        C.sub(
            C.mul(CA.partial_sum(E.exp_terms(z0), n), CA.partial_sum(E.exp_terms(w0), n)),
            CA.partial_sum(E.exp_terms(C.add(z0, w0)), n),
        ),
    )

    def _part_tends_zero(proj: Callable[[Term], Term], le_norm_law: Theorem) -> Fact:
        part_seq = Lam(n, proj(_app(diff_c, n)))
        h_tends = ctx.have(AN.tends(part_seq, R.zero))
        with ctx.focus():
            eps0 = ctx.intro()
            heps = ctx.intro()
            big, hbig = ctx.obtain(ctx.mp(ctx.spec(bound_zero, eps0), heps))
            ctx.exists(big)
            k0 = ctx.intro()
            hk = ctx.intro()
            b_lt = ctx.mp(ctx.spec(hbig, k0), hk)
            # |bound_seq(k0) - 0| < eps0, and bound_seq(k0) >= norm(diff_c(k0)) >= 0
            dc_k0 = _app(diff_c, k0)
            bs_k0 = _app(bound_seq, k0)
            n_le_b = _law(ctx, exp_mul_diff_bound, z0, w0, k0)
            b_nn = _use(
                ctx,
                R.le_trans,
                (R.zero, C.norm(dc_k0), bs_k0),
                _law(ctx, C.norm_nonneg, dc_k0),
                n_le_b,
            )
            b_abs_eq = chain(
                ctx,
                ctx.congr(R.ring_eq(ctx, R.sub(bs_k0, R.zero), bs_k0), (r, AN.abs_(r))),
                _use(ctx, AN.abs_of_nonneg, (bs_k0,), b_nn),
            )
            b_lt_eps = ctx.subst(b_abs_eq, b_lt, (r, R.lt(r, eps0)))
            p_le_n = _law(ctx, le_norm_law, dc_k0)
            p_le_b = _use(
                ctx,
                R.le_trans,
                (AN.abs_(proj(dc_k0)), C.norm(dc_k0), bs_k0),
                p_le_n,
                n_le_b,
            )
            p_lt_eps = _use(
                ctx,
                AN.lt_of_le_of_lt,
                (AN.abs_(proj(dc_k0)), bs_k0, eps0),
                p_le_b,
                b_lt_eps,
            )
            ctx.exact(
                ctx.subst(
                    ctx.congr(
                        R.ring_eq(ctx, proj(dc_k0), R.sub(proj(dc_k0), R.zero)),
                        (r, AN.abs_(r)),
                    ),
                    p_lt_eps,
                    (r, R.lt(r, eps0)),
                )
            )
        return h_tends

    diff_tends_zero = ctx.and_intro(
        _part_tends_zero(C.re, C.abs_re_le_norm),
        _part_tends_zero(C.im, C.abs_im_le_norm),
    )

    # Also diff_c(n) tends to exp(z)*exp(w) - exp(z+w)
    prod_tends = _use(
        ctx,
        CA.tends_mul,
        (CA.partials(E.exp_terms(z0)), CA.partials(E.exp_terms(w0)), E.exp(z0), E.exp(w0)),
        _law(ctx, E.exp, z0),
        _law(ctx, E.exp, w0),
    )
    sum_tends = _law(ctx, E.exp, C.add(z0, w0))
    # Componentwise tends_sub:
    re_diff_tends = _use(
        ctx,
        AN.tends_sub,
        (
            CA.real_parts(
                Lam(
                    n, C.mul(CA.partial_sum(E.exp_terms(z0), n), CA.partial_sum(E.exp_terms(w0), n))
                )
            ),
            CA.real_parts(CA.partials(E.exp_terms(C.add(z0, w0)))),
            C.re(C.mul(E.exp(z0), E.exp(w0))),
            C.re(E.exp(C.add(z0, w0))),
        ),
        ctx.and_left(prod_tends),
        ctx.and_left(sum_tends),
    )
    im_diff_tends = _use(
        ctx,
        AN.tends_sub,
        (
            CA.imag_parts(
                Lam(
                    n, C.mul(CA.partial_sum(E.exp_terms(z0), n), CA.partial_sum(E.exp_terms(w0), n))
                )
            ),
            CA.imag_parts(CA.partials(E.exp_terms(C.add(z0, w0)))),
            C.im(C.mul(E.exp(z0), E.exp(w0))),
            C.im(E.exp(C.add(z0, w0))),
        ),
        ctx.and_right(prod_tends),
        ctx.and_right(sum_tends),
    )
    re_sub_eq = ctx.have(
        ForAll(
            n,
            Eq(
                R.sub(
                    C.re(
                        C.mul(
                            CA.partial_sum(E.exp_terms(z0), n), CA.partial_sum(E.exp_terms(w0), n)
                        )
                    ),
                    C.re(CA.partial_sum(E.exp_terms(C.add(z0, w0)), n)),
                ),
                C.re(diff_c(n)),
            ),
        )
    )
    with ctx.focus():
        k0 = ctx.intro()
        ctx.exact(
            ctx.symm(
                C.real_ring_eq(
                    ctx,
                    C.re(diff_c(k0)),
                    R.sub(
                        C.re(
                            C.mul(
                                CA.partial_sum(E.exp_terms(z0), k0),
                                CA.partial_sum(E.exp_terms(w0), k0),
                            )
                        ),
                        C.re(CA.partial_sum(E.exp_terms(C.add(z0, w0)), k0)),
                    ),
                )
            )
        )
    im_sub_eq = ctx.have(
        ForAll(
            n,
            Eq(
                R.sub(
                    C.im(
                        C.mul(
                            CA.partial_sum(E.exp_terms(z0), n), CA.partial_sum(E.exp_terms(w0), n)
                        )
                    ),
                    C.im(CA.partial_sum(E.exp_terms(C.add(z0, w0)), n)),
                ),
                C.im(diff_c(n)),
            ),
        )
    )
    with ctx.focus():
        k0 = ctx.intro()
        ctx.exact(
            ctx.symm(
                C.real_ring_eq(
                    ctx,
                    C.im(diff_c(k0)),
                    R.sub(
                        C.im(
                            C.mul(
                                CA.partial_sum(E.exp_terms(z0), k0),
                                CA.partial_sum(E.exp_terms(w0), k0),
                            )
                        ),
                        C.im(CA.partial_sum(E.exp_terms(C.add(z0, w0)), k0)),
                    ),
                )
            )
        )
    re_lim_eq = _use(
        ctx,
        AN.tends_unique,
        (
            CA.real_parts(diff_c),
            R.sub(C.re(C.mul(E.exp(z0), E.exp(w0))), C.re(E.exp(C.add(z0, w0)))),
            R.zero,
        ),
        _use(
            ctx,
            S.tends_congr,
            (
                Lam(
                    n,
                    R.sub(
                        C.re(
                            C.mul(
                                CA.partial_sum(E.exp_terms(z0), n),
                                CA.partial_sum(E.exp_terms(w0), n),
                            )
                        ),
                        C.re(CA.partial_sum(E.exp_terms(C.add(z0, w0)), n)),
                    ),
                ),
                CA.real_parts(diff_c),
                R.sub(C.re(C.mul(E.exp(z0), E.exp(w0))), C.re(E.exp(C.add(z0, w0)))),
            ),
            re_sub_eq,
            re_diff_tends,
        ),
        ctx.and_left(diff_tends_zero),
    )
    im_lim_eq = _use(
        ctx,
        AN.tends_unique,
        (
            CA.imag_parts(diff_c),
            R.sub(C.im(C.mul(E.exp(z0), E.exp(w0))), C.im(E.exp(C.add(z0, w0)))),
            R.zero,
        ),
        _use(
            ctx,
            S.tends_congr,
            (
                Lam(
                    n,
                    R.sub(
                        C.im(
                            C.mul(
                                CA.partial_sum(E.exp_terms(z0), n),
                                CA.partial_sum(E.exp_terms(w0), n),
                            )
                        ),
                        C.im(CA.partial_sum(E.exp_terms(C.add(z0, w0)), n)),
                    ),
                ),
                CA.imag_parts(diff_c),
                R.sub(C.im(C.mul(E.exp(z0), E.exp(w0))), C.im(E.exp(C.add(z0, w0)))),
            ),
            im_sub_eq,
            im_diff_tends,
        ),
        ctx.and_right(diff_tends_zero),
    )
    re_eq = R.linear(
        ctx,
        C.re(E.exp(C.add(z0, w0))),
        C.re(C.mul(E.exp(z0), E.exp(w0))),
        [(ctx.symm(re_lim_eq), R.one)],
    )
    im_eq = R.linear(
        ctx,
        C.im(E.exp(C.add(z0, w0))),
        C.im(C.mul(E.exp(z0), E.exp(w0))),
        [(ctx.symm(im_lim_eq), R.one)],
    )
    ctx.exact(_use(ctx, C.ext, (E.exp(C.add(z0, w0)), C.mul(E.exp(z0), E.exp(w0))), re_eq, im_eq))


# --- trigonometric identities from exp_add + euler --------------------------------------


@exp_laws.theorem
def cos_add() -> Prop:
    return ForAll(
        [x, y],
        Eq(E.cos(R.add(x, y)), R.sub(R.mul(E.cos(x), E.cos(y)), R.mul(E.sin(x), E.sin(y)))),
    )


@exp_laws.proof(cos_add)
def _prove_cos_add(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    i_sum = C.ring_eq(ctx, E.imaginary(R.add(x0, y0)), C.add(E.imaginary(x0), E.imaginary(y0)))
    eq_exp = chain(
        ctx,
        ctx.symm(_law(ctx, E.euler, R.add(x0, y0))),
        ctx.congr(i_sum, (z, E.exp(z))),
        _law(ctx, exp_add, E.imaginary(x0), E.imaginary(y0)),
        ctx.congr(_law(ctx, E.euler, x0), (z, C.mul(z, E.exp(E.imaginary(y0))))),
        ctx.congr(
            _law(ctx, E.euler, y0),
            (z, C.mul(C.add(C.of_real(E.cos(x0)), C.mul(C.i, C.of_real(E.sin(x0)))), z)),
        ),
    )
    re_eq = ctx.congr(eq_exp, (z, C.re(z)))
    lhs_c = C.add(C.of_real(E.cos(R.add(x0, y0))), C.mul(C.i, C.of_real(E.sin(R.add(x0, y0)))))
    rhs_c = C.mul(
        C.add(C.of_real(E.cos(x0)), C.mul(C.i, C.of_real(E.sin(x0)))),
        C.add(C.of_real(E.cos(y0)), C.mul(C.i, C.of_real(E.sin(y0)))),
    )
    ctx.exact(
        chain(
            ctx,
            C.real_ring_eq(ctx, E.cos(R.add(x0, y0)), C.re(lhs_c)),
            re_eq,
            C.real_ring_eq(
                ctx, C.re(rhs_c), R.sub(R.mul(E.cos(x0), E.cos(y0)), R.mul(E.sin(x0), E.sin(y0)))
            ),
        )
    )


@exp_laws.theorem
def sin_add() -> Prop:
    return ForAll(
        [x, y],
        Eq(E.sin(R.add(x, y)), R.add(R.mul(E.sin(x), E.cos(y)), R.mul(E.cos(x), E.sin(y)))),
    )


@exp_laws.proof(sin_add)
def _prove_sin_add(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    i_sum = C.ring_eq(ctx, E.imaginary(R.add(x0, y0)), C.add(E.imaginary(x0), E.imaginary(y0)))
    eq_exp = chain(
        ctx,
        ctx.symm(_law(ctx, E.euler, R.add(x0, y0))),
        ctx.congr(i_sum, (z, E.exp(z))),
        _law(ctx, exp_add, E.imaginary(x0), E.imaginary(y0)),
        ctx.congr(_law(ctx, E.euler, x0), (z, C.mul(z, E.exp(E.imaginary(y0))))),
        ctx.congr(
            _law(ctx, E.euler, y0),
            (z, C.mul(C.add(C.of_real(E.cos(x0)), C.mul(C.i, C.of_real(E.sin(x0)))), z)),
        ),
    )
    im_eq = ctx.congr(eq_exp, (z, C.im(z)))
    lhs_c = C.add(C.of_real(E.cos(R.add(x0, y0))), C.mul(C.i, C.of_real(E.sin(R.add(x0, y0)))))
    rhs_c = C.mul(
        C.add(C.of_real(E.cos(x0)), C.mul(C.i, C.of_real(E.sin(x0)))),
        C.add(C.of_real(E.cos(y0)), C.mul(C.i, C.of_real(E.sin(y0)))),
    )
    ctx.exact(
        chain(
            ctx,
            C.real_ring_eq(ctx, E.sin(R.add(x0, y0)), C.im(lhs_c)),
            im_eq,
            C.real_ring_eq(
                ctx, C.im(rhs_c), R.add(R.mul(E.sin(x0), E.cos(y0)), R.mul(E.cos(x0), E.sin(y0)))
            ),
        )
    )


@exp_laws.theorem
def cos_sq_add_sin_sq() -> Prop:
    return ForAll(x, Eq(R.add(R.mul(E.cos(x), E.cos(x)), R.mul(E.sin(x), E.sin(x))), R.one))


@exp_laws.proof(cos_sq_add_sin_sq)
def _prove_cos_sq_add_sin_sq(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ca = _law(ctx, cos_add, x0, R.neg(x0))
    # cos(x + (-x)) = cos(0) = 1
    lhs = chain(
        ctx,
        ctx.congr(_law(ctx, R.add_neg, x0), (r, E.cos(r))),
        ctx.thm(cos_zero),
    )
    eq1 = ctx.trans(ctx.symm(lhs), ca)
    eq2 = ctx.subst(
        _law(ctx, sin_neg, x0),
        ctx.subst(
            _law(ctx, cos_neg, x0),
            eq1,
            (r, Eq(R.one, R.sub(R.mul(E.cos(x0), r), R.mul(E.sin(x0), E.sin(R.neg(x0)))))),
        ),
        (r, Eq(R.one, R.sub(R.mul(E.cos(x0), E.cos(x0)), R.mul(E.sin(x0), r)))),
    )
    # eq2 : 1 = cos(x)^2 - sin(x)*(-sin(x))
    ctx.exact(
        chain(
            ctx,
            R.ring_eq(
                ctx,
                R.add(R.mul(E.cos(x0), E.cos(x0)), R.mul(E.sin(x0), E.sin(x0))),
                R.sub(R.mul(E.cos(x0), E.cos(x0)), R.mul(E.sin(x0), R.neg(E.sin(x0)))),
            ),
            ctx.symm(eq2),
        )
    )


@exp_laws.theorem
def cos_two_mul() -> Prop:
    return ForAll(
        x,
        Eq(E.cos(R.add(x, x)), R.sub(R.mul(E.cos(x), E.cos(x)), R.mul(E.sin(x), E.sin(x)))),
    )


@exp_laws.proof(cos_two_mul)
def _prove_cos_two_mul(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.exact(_law(ctx, cos_add, x0, x0))


@exp_laws.theorem
def sin_two_mul() -> Prop:
    return ForAll(
        x,
        Eq(E.sin(R.add(x, x)), R.mul(R.Real(2), R.mul(E.sin(x), E.cos(x)))),
    )


@exp_laws.proof(sin_two_mul)
def _prove_sin_two_mul(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.rewrite(_law(ctx, sin_add, x0, x0))
    ctx.ring()
