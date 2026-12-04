"""Construction of π and unconditional proof of Euler's identity `exp(i·π) + 1 = 0` (`num.pi`).

Builds purely on `num.exp_laws`, `num.elementary` and `num.analysis` without adding any
new axioms or modifying any existing theory:
1. `cos` is 4-Lipschitz continuous on ℝ (from `cos_add` and `‖exp(ih) - 1‖ ≤ 2|h|` for `|h| ≤ 1`).
2. Alternating-series tail bounds give `cos(2) ≤ -1/3 < 0` and `sin(x) ≥ x/3 > 0` on `(0, 2]`.
3. `num.analysis.intermediate_value` produces `c ∈ (0, 2]` with `cos(c) = 0` and `sin(c) = 1`.
4. `half_pi` and `pi` are introduced by constant specification (`L4T`), yielding
   `cos(π) = -1`, `sin(π) = 0`, and `exp(i·π) + 1 = 0`.
"""

from axiomweave import And, Eq, Exists, ForAll, Fun, Lam, Prop, Term, Theory, Var
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.arithmetic import order as NO
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers import complex as C
from axiomweave.lib.numbers import complex_analysis as CA
from axiomweave.lib.numbers import complex_power as CP
from axiomweave.lib.numbers import elementary as E
from axiomweave.lib.numbers import exp_laws as EL
from axiomweave.lib.numbers import power as P
from axiomweave.lib.numbers import real as R
from axiomweave.lib.numbers import series as S
from axiomweave.lib.numbers import subseries as SS
from axiomweave.lib.numbers import taylor as T
from axiomweave.lib.numbers.quotient import chain
from axiomweave.lib.numbers.series import _law, _use

pi_thy = Theory("num.pi", imports=[EL.exp_laws])

x, y, h, b_r, l_r, r, eps = (
    Var(name, R.Real) for name in ("x", "y", "h", "b_r", "l_r", "r", "eps")
)
seq = Var("seq", Fun(N.Nat, R.Real))
k, m, n = (Var(name, N.Nat) for name in ("k", "m", "n"))
z = Var("z", C.Complex)

two_r = R.Real(2)
three_r = R.Real(3)
four_r = R.Real(4)
six_r = R.Real(6)


def _neg_le_neg(ctx: ProofContext, a_t: Term, b_t: Term, h_le: Fact) -> Fact:
    """From a <= b derive -b <= -a."""
    sh = R.add(R.neg(a_t), R.neg(b_t))
    added = _use(ctx, AN.add_le_add, (a_t, b_t, sh, sh), h_le, _law(ctx, R.le_refl, sh))
    u = AN._var("_u", R.Real, a_t, b_t)
    s1 = ctx.subst(R.ring_eq(ctx, R.add(a_t, sh), R.neg(b_t)), added, (u, R.le(u, R.add(b_t, sh))))
    return ctx.subst(R.ring_eq(ctx, R.add(b_t, sh), R.neg(a_t)), s1, (u, R.le(R.neg(b_t), u)))


def _pos_real(ctx: ProofContext, num: int) -> Fact:
    """0 < R.Real(num) for small positive integers."""
    one_pos = _law(ctx, R.zero_lt_one)
    if num == 1:
        return one_pos
    acc = one_pos
    cur = R.one
    for _ in range(num - 1):
        acc = _use(ctx, AN.add_pos, (cur, R.one), acc, one_pos)
        cur = R.add(cur, R.one)
    return ctx.subst(R.ring_eq(ctx, cur, R.Real(num)), acc, (r, R.lt(R.zero, r)))


def _le_of_mul_le(
    ctx: ProofContext, a_t: Term, b_t: Term, c_t: Term, c_pos: Fact, h_mul: Fact
) -> Fact:
    """From c > 0 and c * a <= c * b derive a <= b."""
    inv_pos = _use(ctx, R.le_of_lt, (R.zero, R.inv(c_t)), _use(ctx, AN.inv_pos, (c_t,), c_pos))
    c_inv = _use(ctx, R.mul_inv, (c_t,), AN.ne_of_pos(ctx, c_t, c_pos))
    scaled = _use(
        ctx,
        AN.mul_le_mul_right,
        (R.mul(c_t, a_t), R.mul(c_t, b_t), R.inv(c_t)),
        h_mul,
        inv_pos,
    )
    u = AN._var("_u", R.Real, a_t, b_t, c_t)

    def _simp(t: Term) -> Fact:
        return chain(
            ctx,
            _law(ctx, R.mul_assoc, c_t, t, R.inv(c_t)),
            ctx.congr(_law(ctx, R.mul_comm, t, R.inv(c_t)), (u, R.mul(c_t, u))),
            ctx.symm(_law(ctx, R.mul_assoc, c_t, R.inv(c_t), t)),
            ctx.congr(c_inv, (u, R.mul(u, t))),
            _law(ctx, R.one_mul, t),
        )

    s1 = ctx.subst(_simp(a_t), scaled, (u, R.le(u, R.mul(R.mul(c_t, b_t), R.inv(c_t)))))
    return ctx.subst(_simp(b_t), s1, (u, R.le(a_t, u)))


def _inv_le_of_le(ctx: ProofContext, a_t: Term, b_t: Term, a_pos: Fact, a_le_b: Fact) -> Fact:
    """From 0 < a <= b derive inv(b) <= inv(a)."""
    b_pos = _use(ctx, AN.lt_of_lt_of_le, (R.zero, a_t, b_t), a_pos, a_le_b)
    ab_pos = _use(ctx, R.mul_pos, (a_t, b_t), a_pos, b_pos)
    a_inv = _use(ctx, R.mul_inv, (a_t,), AN.ne_of_pos(ctx, a_t, a_pos))
    b_inv = _use(ctx, R.mul_inv, (b_t,), AN.ne_of_pos(ctx, b_t, b_pos))
    u = AN._var("_u", R.Real, a_t, b_t)
    lhs_eq = chain(
        ctx,
        _law(ctx, R.mul_assoc, a_t, b_t, R.inv(b_t)),
        ctx.congr(b_inv, (u, R.mul(a_t, u))),
        _law(ctx, R.mul_one, a_t),
    )
    rhs_eq = chain(
        ctx,
        ctx.congr(_law(ctx, R.mul_comm, a_t, b_t), (u, R.mul(u, R.inv(a_t)))),
        _law(ctx, R.mul_assoc, b_t, a_t, R.inv(a_t)),
        ctx.congr(a_inv, (u, R.mul(b_t, u))),
        _law(ctx, R.mul_one, b_t),
    )
    mul_le = ctx.subst(
        ctx.symm(rhs_eq),
        ctx.subst(ctx.symm(lhs_eq), a_le_b, (u, R.le(u, b_t))),
        (u, R.le(R.mul(R.mul(a_t, b_t), R.inv(b_t)), u)),
    )
    return _le_of_mul_le(ctx, R.inv(b_t), R.inv(a_t), R.mul(a_t, b_t), ab_pos, mul_le)


# --- limit order preservation -----------------------------------------------------------


@pi_thy.theorem
def tends_le() -> Prop:
    return ForAll(
        [seq, l_r, b_r],
        AN.tends(seq, l_r) >> (ForAll(n, R.le(seq(n), b_r)) >> R.le(l_r, b_r)),
    )


@pi_thy.proof(tends_le)
def _prove_tends_le(ctx: ProofContext) -> None:
    s0, l0, b0 = ctx.intro(), ctx.intro(), ctx.intro()
    ht, hle = ctx.intro(), ctx.intro()
    h_lt, h_ge = ctx.cases(_law(ctx, AN.lt_or_le, b0, l0))
    with ctx.focus():  # b0 < l0 → contradiction
        gap = R.sub(l0, b0)
        gap_pos = _use(ctx, AN.sub_pos, (b0, l0), h_lt)
        n0, hn0 = ctx.obtain(ctx.mp(ctx.spec(ht, gap), gap_pos))
        close = ctx.mp(ctx.spec(hn0, n0), _law(ctx, NO.le_refl, n0))  # |s0(n0) - l0| < l0 - b0
        # l0 - s0(n0) <= |s0(n0) - l0| < l0 - b0
        diff_le = ctx.subst(
            R.ring_eq(ctx, R.neg(R.sub(s0(n0), l0)), R.sub(l0, s0(n0))),
            _law(ctx, AN.neg_le_abs, R.sub(s0(n0), l0)),
            (r, R.le(r, AN.abs_(R.sub(s0(n0), l0)))),
        )
        lt_gap = _use(
            ctx,
            AN.lt_of_le_of_lt,
            (R.sub(l0, s0(n0)), AN.abs_(R.sub(s0(n0), l0)), gap),
            diff_le,
            close,
        )
        # s0(n0) <= b0 → l0 - b0 <= l0 - s0(n0)
        rev_le = _use(
            ctx,
            AN.add_le_add,
            (l0, l0, R.neg(b0), R.neg(s0(n0))),
            _law(ctx, R.le_refl, l0),
            _neg_le_neg(ctx, s0(n0), b0, ctx.spec(hle, n0)),
        )
        bot = ctx.mp(
            _law(ctx, R.lt_irrefl, gap),
            _use(ctx, AN.lt_of_le_of_lt, (gap, R.sub(l0, s0(n0)), gap), rev_le, lt_gap),
        )
        ctx.exact(ctx.absurd(bot, R.le(l0, b0)))
    with ctx.focus():
        ctx.exact(h_ge)


@pi_thy.theorem
def tends_ge() -> Prop:
    return ForAll(
        [seq, l_r, b_r],
        AN.tends(seq, l_r) >> (ForAll(n, R.le(b_r, seq(n))) >> R.le(b_r, l_r)),
    )


@pi_thy.proof(tends_ge)
def _prove_tends_ge(ctx: ProofContext) -> None:
    s0, l0, b0 = ctx.intro(), ctx.intro(), ctx.intro()
    ht, hge = ctx.intro(), ctx.intro()
    neg_s = Lam(n, R.neg(s0(n)))
    neg_t = _use(ctx, AN.tends_neg, (s0, l0), ht)
    neg_le = ctx.have(ForAll(n, R.le(EL._app(neg_s, n), R.neg(b0))))
    with ctx.focus():
        k0 = ctx.intro()
        ctx.exact(_neg_le_neg(ctx, b0, s0(k0), ctx.spec(hge, k0)))
    lim_le = _use(ctx, tends_le, (neg_s, R.neg(l0), R.neg(b0)), neg_t, neg_le)
    back = _neg_le_neg(ctx, R.neg(l0), R.neg(b0), lim_le)
    u = AN._var("_u", R.Real, b0, l0)
    s1 = ctx.subst(_law(ctx, R.neg_neg, b0), back, (u, R.le(u, R.neg(R.neg(l0)))))
    ctx.exact(ctx.subst(_law(ctx, R.neg_neg, l0), s1, (u, R.le(b0, u))))


# --- bounds on cos, sin and continuity of cos -------------------------------------------


@pi_thy.theorem
def abs_le_one_of_sq_le_one() -> Prop:
    return ForAll(x, R.le(R.mul(x, x), R.one) >> R.le(AN.abs_(x), R.one))


@pi_thy.proof(abs_le_one_of_sq_le_one)
def _prove_abs_le_one_of_sq_le_one(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    hsq = ctx.intro()
    h_lt, h_le = ctx.cases(_law(ctx, AN.lt_or_le, R.one, AN.abs_(x0)))
    with ctx.focus():  # 1 < |x0| → 1 < |x0|^2 = x0^2
        one_nn = _use(ctx, R.le_of_lt, (R.zero, R.one), _law(ctx, R.zero_lt_one))
        sq_gt = _use(
            ctx,
            AN.mul_lt_mul,
            (R.one, AN.abs_(x0), R.one, AN.abs_(x0)),
            one_nn,
            h_lt,
            one_nn,
            h_lt,
        )
        u = AN._var("_u", R.Real, x0)
        sq_eq = ctx.trans(
            ctx.symm(_law(ctx, AN.abs_mul, x0, x0)),
            _use(ctx, AN.abs_of_nonneg, (R.mul(x0, x0),), _law(ctx, AN.sq_nonneg, x0)),
        )
        gt1 = ctx.subst(
            sq_eq,
            ctx.subst(
                R.ring_eq(ctx, R.mul(R.one, R.one), R.one),
                sq_gt,
                (u, R.lt(u, R.mul(AN.abs_(x0), AN.abs_(x0)))),
            ),
            (u, R.lt(R.one, u)),
        )
        bot = ctx.mp(
            _law(ctx, R.lt_irrefl, R.one),
            _use(ctx, AN.lt_of_lt_of_le, (R.one, R.mul(x0, x0), R.one), gt1, hsq),
        )
        ctx.exact(ctx.absurd(bot, R.le(AN.abs_(x0), R.one)))
    with ctx.focus():
        ctx.exact(h_le)


@pi_thy.theorem
def abs_cos_le_one() -> Prop:
    return ForAll(x, R.le(AN.abs_(E.cos(x)), R.one))


@pi_thy.proof(abs_cos_le_one)
def _prove_abs_cos_le_one(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    c2, s2 = R.mul(E.cos(x0), E.cos(x0)), R.mul(E.sin(x0), E.sin(x0))
    le1 = ctx.subst(
        _law(ctx, EL.cos_sq_add_sin_sq, x0),
        ctx.subst(
            _law(ctx, R.add_zero, c2),
            _use(
                ctx,
                AN.add_le_add,
                (c2, c2, R.zero, s2),
                _law(ctx, R.le_refl, c2),
                _law(ctx, AN.sq_nonneg, E.sin(x0)),
            ),
            (r, R.le(r, R.add(c2, s2))),
        ),
        (r, R.le(c2, r)),
    )
    ctx.exact(_use(ctx, abs_le_one_of_sq_le_one, (E.cos(x0),), le1))


@pi_thy.theorem
def abs_sin_le_one() -> Prop:
    return ForAll(x, R.le(AN.abs_(E.sin(x)), R.one))


@pi_thy.proof(abs_sin_le_one)
def _prove_abs_sin_le_one(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    c2, s2 = R.mul(E.cos(x0), E.cos(x0)), R.mul(E.sin(x0), E.sin(x0))
    le1 = ctx.subst(
        _law(ctx, EL.cos_sq_add_sin_sq, x0),
        ctx.subst(
            _law(ctx, R.zero_add, s2),
            _use(
                ctx,
                AN.add_le_add,
                (R.zero, c2, s2, s2),
                _law(ctx, AN.sq_nonneg, E.cos(x0)),
                _law(ctx, R.le_refl, s2),
            ),
            (r, R.le(r, R.add(c2, s2))),
        ),
        (r, R.le(s2, r)),
    )
    ctx.exact(_use(ctx, abs_le_one_of_sq_le_one, (E.sin(x0),), le1))


@pi_thy.theorem
def two_pow_le_fact_succ() -> Prop:
    return ForAll(k, R.le(P.pow(two_r, k), P.factorial(N.succ(k))))


@pi_thy.proof(two_pow_le_fact_succ)
def _prove_two_pow_le_fact_succ(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(_law(ctx, P.pow_zero, two_r))
        ctx.rewrite(_law(ctx, P.factorial_succ, N.zero))
        ctx.rewrite(_law(ctx, P.factorial_zero))
        ctx.rewrite(_law(ctx, P.of_nat_one))
        ctx.rewrite(_law(ctx, R.one_mul, R.one))
        ctx.exact(_law(ctx, R.le_refl, R.one))
    with ctx.focus():
        k0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, P.pow_succ, two_r, k0))
        ctx.rewrite(_law(ctx, P.factorial_succ, N.succ(k0)))
        # 2 <= of_nat(S(S(k0)))
        two_le_ssk = ctx.have(R.le(two_r, P.of_nat(N.succ(N.succ(k0)))))
        with ctx.focus():
            ctx.rewrite(_law(ctx, P.of_nat_succ, N.succ(k0)))
            ctx.rewrite(_law(ctx, P.of_nat_succ, k0))
            step = _use(
                ctx,
                AN.add_le_add,
                (R.zero, P.of_nat(k0), two_r, two_r),
                _law(ctx, P.of_nat_nonneg, k0),
                _law(ctx, R.le_refl, two_r),
            )
            ctx.exact(
                ctx.subst(
                    R.ring_eq(
                        ctx, R.add(P.of_nat(k0), two_r), R.add(R.add(P.of_nat(k0), R.one), R.one)
                    ),
                    ctx.subst(
                        R.ring_eq(ctx, R.add(R.zero, two_r), two_r),
                        step,
                        (r, R.le(r, R.add(P.of_nat(k0), two_r))),
                    ),
                    (r, R.le(two_r, r)),
                )
            )
        two_nn = _use(ctx, R.le_of_lt, (R.zero, two_r), _pos_real(ctx, 2))
        pow_nn = ctx.spec(_use(ctx, P.pow_nonneg, (two_r,), two_nn), k0)
        res = _use(
            ctx,
            AN.mul_le_mul,
            (two_r, P.of_nat(N.succ(N.succ(k0))), P.pow(two_r, k0), P.factorial(N.succ(k0))),
            two_nn,
            two_le_ssk,
            pow_nn,
            ih,
        )
        ctx.exact(
            ctx.subst(
                _law(ctx, R.mul_comm, two_r, P.pow(two_r, k0)),
                res,
                (r, R.le(r, R.mul(P.of_nat(N.succ(N.succ(k0))), P.factorial(N.succ(k0))))),
            )
        )


@pi_thy.theorem
def pow_succ_le_self() -> Prop:
    return ForAll([h, k], R.le(R.zero, h) >> (R.le(h, R.one) >> R.le(P.pow(h, N.succ(k)), h)))


@pi_thy.proof(pow_succ_le_self)
def _prove_pow_succ_le_self(ctx: ProofContext) -> None:
    h0 = ctx.intro()
    ctx.induction()
    with ctx.focus():
        _, _ = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, P.pow_one, h0))
        ctx.exact(_law(ctx, R.le_refl, h0))
    with ctx.focus():
        k0, ih = ctx.intro(), ctx.intro()
        h_nn, h_le1 = ctx.intro(), ctx.intro()
        ih_k = ctx.mp(ctx.mp(ih, h_nn), h_le1)
        ctx.rewrite(_law(ctx, P.pow_succ, h0, N.succ(k0)))
        p_nn = ctx.spec(_use(ctx, P.pow_nonneg, (h0,), h_nn), N.succ(k0))
        res = _use(
            ctx,
            AN.mul_le_mul,
            (P.pow(h0, N.succ(k0)), h0, h0, R.one),
            p_nn,
            ih_k,
            h_nn,
            h_le1,
        )
        ctx.exact(
            ctx.subst(_law(ctx, R.mul_one, h0), res, (r, R.le(R.mul(P.pow(h0, N.succ(k0)), h0), r)))
        )


@pi_thy.theorem
def half_pow_sum_eq() -> Prop:
    return ForAll(
        n,
        Eq(
            S.partial_sum(Lam(k, P.pow(T.half, k)), n),
            R.sub(two_r, R.mul(two_r, P.pow(T.half, n))),
        ),
    )


@pi_thy.proof(half_pow_sum_eq)
def _prove_half_pow_sum_eq(ctx: ProofContext) -> None:
    h_seq = Lam(k, P.pow(T.half, k))
    two_half = ctx.trans(
        R.ring_eq(ctx, R.mul(two_r, T.half), R.add(T.half, T.half)),
        ctx.thm(T.half_add_half),
    )
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(_law(ctx, S.partial_sum_zero, h_seq))
        ctx.rewrite(_law(ctx, P.pow_zero, T.half))
        ctx.ring()
    with ctx.focus():
        k0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, S.partial_sum_succ, h_seq, k0))
        ctx.rewrite(ih)
        ctx.rewrite(_law(ctx, P.pow_succ, T.half, k0))
        # 2 - 2*h^k + h^k = 2 - (2*h)*h^k = 2 - 2*(h^k * h)
        u = AN._var("_u", R.Real, P.pow(T.half, k0))
        eq1 = ctx.congr(two_half, (u, R.sub(two_r, R.mul(u, P.pow(T.half, k0)))))
        ctx.exact(
            chain(
                ctx,
                R.ring_eq(
                    ctx,
                    R.add(R.sub(two_r, R.mul(two_r, P.pow(T.half, k0))), P.pow(T.half, k0)),
                    R.sub(two_r, R.mul(R.one, P.pow(T.half, k0))),
                ),
                ctx.symm(eq1),
                R.ring_eq(
                    ctx,
                    R.sub(two_r, R.mul(R.mul(two_r, T.half), P.pow(T.half, k0))),
                    R.sub(two_r, R.mul(two_r, R.mul(P.pow(T.half, k0), T.half))),
                ),
            )
        )


@pi_thy.theorem
def exp_imag_sub_one_bound() -> Prop:
    return ForAll(
        h,
        R.le(AN.abs_(h), R.one)
        >> And(
            R.le(AN.abs_(R.sub(E.cos(h), R.one)), R.mul(two_r, AN.abs_(h))),
            R.le(AN.abs_(E.sin(h)), R.mul(two_r, AN.abs_(h))),
        ),
    )


@pi_thy.proof(exp_imag_sub_one_bound)
def _prove_exp_imag_sub_one_bound(ctx: ProofContext) -> None:
    h0 = ctx.intro()
    h_le1 = ctx.intro()
    ah = AN.abs_(h0)
    ah_nn = _law(ctx, AN.abs_nonneg, h0)
    ih_c = E.imaginary(h0)
    seq_e = E.exp_terms(ih_c)
    shift_e = Lam(k, E.exp_term(ih_c, N.succ(k)))

    # norm(ih_c) = |h0|
    norm_i = ctx.have(Eq(C.norm(C.i), R.one))
    with ctx.focus():
        nsq = C.real_ring_eq(ctx, C.norm_sq(C.i), R.one)
        ctx.exact(
            ctx.symm(
                _use(
                    ctx,
                    R.sqrt_unique,
                    (C.norm_sq(C.i), R.one),
                    _use(ctx, R.le_of_lt, (R.zero, R.one), _law(ctx, R.zero_lt_one)),
                    ctx.trans(R.ring_eq(ctx, R.mul(R.one, R.one), R.one), ctx.symm(nsq)),
                )
            )
        )
    norm_ih = ctx.have(Eq(C.norm(ih_c), ah))
    with ctx.focus():
        ctx.rewrite(_law(ctx, C.norm_mul, C.i, C.of_real(h0)))
        ctx.rewrite(norm_i)
        ctx.rewrite(_law(ctx, C.norm_of_real, h0))
        ctx.ring()

    # For all k, norm(shift_e(k)) <= ah * half^k
    two_pos = _pos_real(ctx, 2)
    two_half = ctx.trans(
        R.ring_eq(ctx, R.mul(two_r, T.half), R.add(T.half, T.half)),
        ctx.thm(T.half_add_half),
    )
    half_pow_inv = ctx.have(ForAll(k, Eq(R.inv(P.pow(two_r, k)), P.pow(T.half, k))))
    with ctx.focus():
        ctx.induction()
        with ctx.focus():
            ctx.rewrite(_law(ctx, P.pow_zero, two_r))
            ctx.rewrite(_law(ctx, P.pow_zero, T.half))
            ctx.exact(EL._inv_one(ctx))
        with ctx.focus():
            k0, ihk = ctx.intro(), ctx.intro()
            ctx.rewrite(_law(ctx, P.pow_succ, two_r, k0))
            ctx.rewrite(_law(ctx, P.pow_succ, T.half, k0))
            p2_pos = ctx.spec(_use(ctx, P.pow_pos, (two_r,), two_pos), k0)
            p2s_pos = _use(ctx, R.mul_pos, (P.pow(two_r, k0), two_r), p2_pos, two_pos)
            # (2^k * 2) * (inv(2^k) * half) = (2^k * inv(2^k)) * (2 * half) = 1 * 1 = 1
            p2_inv = _use(
                ctx, R.mul_inv, (P.pow(two_r, k0),), AN.ne_of_pos(ctx, P.pow(two_r, k0), p2_pos)
            )
            p2s_inv = _use(
                ctx,
                R.mul_inv,
                (R.mul(P.pow(two_r, k0), two_r),),
                AN.ne_of_pos(ctx, R.mul(P.pow(two_r, k0), two_r), p2s_pos),
            )
            u = AN._var("_u", R.Real, P.pow(two_r, k0))
            prod1 = chain(
                ctx,
                R.ring_eq(
                    ctx,
                    R.mul(R.mul(P.pow(two_r, k0), two_r), R.mul(R.inv(P.pow(two_r, k0)), T.half)),
                    R.mul(R.mul(P.pow(two_r, k0), R.inv(P.pow(two_r, k0))), R.mul(two_r, T.half)),
                ),
                ctx.congr(p2_inv, (u, R.mul(u, R.mul(two_r, T.half)))),
                ctx.congr(two_half, (u, R.mul(R.one, u))),
                R.ring_eq(ctx, R.mul(R.one, R.one), R.one),
            )
            # inv(2^k * 2) = inv(2^k * 2) * 1 = inv(2^k * 2) * ((2^k * 2) * (inv(2^k) * half)) = inv(2^k) * half
            inv_eq = chain(
                ctx,
                R.ring_eq(
                    ctx,
                    R.inv(R.mul(P.pow(two_r, k0), two_r)),
                    R.mul(R.inv(R.mul(P.pow(two_r, k0), two_r)), R.one),
                ),
                ctx.congr(ctx.symm(prod1), (u, R.mul(R.inv(R.mul(P.pow(two_r, k0), two_r)), u))),
                R.ring_eq(
                    ctx,
                    R.mul(
                        R.inv(R.mul(P.pow(two_r, k0), two_r)),
                        R.mul(
                            R.mul(P.pow(two_r, k0), two_r), R.mul(R.inv(P.pow(two_r, k0)), T.half)
                        ),
                    ),
                    R.mul(
                        R.mul(
                            R.mul(P.pow(two_r, k0), two_r), R.inv(R.mul(P.pow(two_r, k0), two_r))
                        ),
                        R.mul(R.inv(P.pow(two_r, k0)), T.half),
                    ),
                ),
                ctx.congr(p2s_inv, (u, R.mul(u, R.mul(R.inv(P.pow(two_r, k0)), T.half)))),
                R.ring_eq(
                    ctx,
                    R.mul(R.one, R.mul(R.inv(P.pow(two_r, k0)), T.half)),
                    R.mul(R.inv(P.pow(two_r, k0)), T.half),
                ),
            )
            ctx.rewrite(inv_eq)
            ctx.rewrite(ihk)
            ctx.rfl()

    term_le = ctx.have(ForAll(k, R.le(C.norm(EL._app(shift_e, k)), R.mul(ah, P.pow(T.half, k)))))
    with ctx.focus():
        k0 = ctx.intro()
        ctx.rewrite(_law(ctx, E.norm_exp_term, ih_c, N.succ(k0)))
        ctx.rewrite(norm_ih)
        p2_pos = ctx.spec(_use(ctx, P.pow_pos, (two_r,), two_pos), k0)
        inv_le = ctx.subst(
            ctx.spec(half_pow_inv, k0),
            _inv_le_of_le(
                ctx,
                P.pow(two_r, k0),
                P.factorial(N.succ(k0)),
                p2_pos,
                _law(ctx, two_pow_le_fact_succ, k0),
            ),
            (r, R.le(R.inv(P.factorial(N.succ(k0))), r)),
        )
        pow_le = _use(ctx, pow_succ_le_self, (ah, k0), ah_nn, h_le1)
        ctx.exact(
            _use(
                ctx,
                AN.mul_le_mul,
                (P.pow(ah, N.succ(k0)), ah, R.inv(P.factorial(N.succ(k0))), P.pow(T.half, k0)),
                ctx.spec(_use(ctx, P.pow_nonneg, (ah,), ah_nn), N.succ(k0)),
                pow_le,
                _use(
                    ctx,
                    R.le_of_lt,
                    (R.zero, R.inv(P.factorial(N.succ(k0)))),
                    _use(
                        ctx,
                        AN.inv_pos,
                        (P.factorial(N.succ(k0)),),
                        _law(ctx, P.factorial_pos, N.succ(k0)),
                    ),
                ),
                inv_le,
            )
        )

    # For all n, norm(S_{n+1}(ih) - 1) <= 2 * ah
    ps_bound = ctx.have(
        ForAll(n, R.le(C.norm(C.sub(CA.partial_sum(seq_e, N.succ(n)), C.one)), R.mul(two_r, ah)))
    )
    with ctx.focus():
        n0 = ctx.intro()
        # S_{n0+1}(ih) = a_0 + Σ_{k < n0} a_{k+1} = 1 + Σ_{k < n0} shift_e(k)
        a0_eq = ctx.have(Eq(E.exp_term(ih_c, N.zero), C.one))
        with ctx.focus():
            ctx.rewrite(_law(ctx, CP.pow_zero, ih_c))
            ctx.rewrite(_law(ctx, P.factorial_zero))
            ctx.rewrite(EL._inv_one(ctx))
            ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))
        diff_eq = chain(
            ctx,
            ctx.congr(
                ctx.trans(
                    _law(ctx, EL.c_partial_sum_shift, seq_e, n0),
                    ctx.congr(a0_eq, (z, C.add(z, CA.partial_sum(shift_e, n0)))),
                ),
                (z, C.sub(z, C.one)),
            ),
            _law(ctx, EL.c_add_assoc_sub, C.one, CA.partial_sum(shift_e, n0)),
        )
        # norm(CA.partial_sum(shift_e, n0)) <= Σ norm(shift_e) <= ah * Σ half^k <= ah * 2 = 2 * ah
        s1 = ctx.subst(
            ctx.symm(diff_eq),
            _law(ctx, EL.c_norm_partial_sum_le, shift_e, n0),
            (z, R.le(C.norm(z), S.partial_sum(Lam(k, C.norm(EL._app(shift_e, k))), n0))),
        )
        s2 = ctx.spec(
            _use(
                ctx,
                S.partial_sum_le,
                (Lam(k, C.norm(EL._app(shift_e, k))), Lam(k, R.mul(ah, P.pow(T.half, k)))),
                term_le,
            ),
            n0,
        )
        half_nn = _use(ctx, R.le_of_lt, (R.zero, T.half), ctx.thm(T.half_pos))
        hp_nn = ctx.spec(_use(ctx, P.pow_nonneg, (T.half,), half_nn), n0)
        sub_le_two = ctx.have(R.le(S.partial_sum(Lam(k, P.pow(T.half, k)), n0), two_r))
        with ctx.focus():
            ctx.rewrite(_law(ctx, half_pow_sum_eq, n0))
            t2p_nn = _use(
                ctx,
                R.mul_nonneg,
                (two_r, P.pow(T.half, n0)),
                _use(ctx, R.le_of_lt, (R.zero, two_r), two_pos),
                hp_nn,
            )
            neg_le0 = ctx.subst(
                R.ring_eq(ctx, R.neg(R.zero), R.zero),
                _neg_le_neg(ctx, R.zero, R.mul(two_r, P.pow(T.half, n0)), t2p_nn),
                (r, R.le(R.neg(R.mul(two_r, P.pow(T.half, n0))), r)),
            )
            ctx.exact(
                ctx.subst(
                    _law(ctx, R.add_zero, two_r),
                    _use(
                        ctx,
                        AN.add_le_add,
                        (two_r, two_r, R.neg(R.mul(two_r, P.pow(T.half, n0))), R.zero),
                        _law(ctx, R.le_refl, two_r),
                        neg_le0,
                    ),
                    (r, R.le(R.sub(two_r, R.mul(two_r, P.pow(T.half, n0))), r)),
                )
            )
        s3 = ctx.subst(
            ctx.symm(_law(ctx, S.partial_sum_scale, ah, Lam(k, P.pow(T.half, k)), n0)),
            ctx.subst(
                _law(ctx, R.mul_comm, ah, two_r),
                _use(
                    ctx,
                    AN.mul_le_mul,
                    (ah, ah, S.partial_sum(Lam(k, P.pow(T.half, k)), n0), two_r),
                    ah_nn,
                    _law(ctx, R.le_refl, ah),
                    ctx.spec(
                        _use(
                            ctx,
                            S.partial_sum_nonneg,
                            (Lam(k, P.pow(T.half, k)),),
                            _use(ctx, P.pow_nonneg, (T.half,), half_nn),
                        ),
                        n0,
                    ),
                    sub_le_two,
                ),
                (r, R.le(R.mul(ah, S.partial_sum(Lam(k, P.pow(T.half, k)), n0)), r)),
            ),
            (r, R.le(r, R.mul(two_r, ah))),
        )
        ctx.exact(
            _use(
                ctx,
                R.le_trans,
                (
                    C.norm(C.sub(CA.partial_sum(seq_e, N.succ(n0)), C.one)),
                    S.partial_sum(Lam(k, R.mul(ah, P.pow(T.half, k))), n0),
                    R.mul(two_r, ah),
                ),
                _use(
                    ctx,
                    R.le_trans,
                    (
                        C.norm(C.sub(CA.partial_sum(seq_e, N.succ(n0)), C.one)),
                        S.partial_sum(Lam(k, C.norm(EL._app(shift_e, k))), n0),
                        S.partial_sum(Lam(k, R.mul(ah, P.pow(T.half, k))), n0),
                    ),
                    s1,
                    s2,
                ),
                s3,
            )
        )

    # Pass to limit: S_{n+1}(ih) -> exp(ih) = cos(h) + i*sin(h), so |cos(h) - 1| <= 2|h| and |sin(h)| <= 2|h|
    grows = ctx.have(ForAll(n, NO.le(n, N.succ(n))))
    with ctx.focus():
        ctx.exact(_law(ctx, NO.le_succ, ctx.intro()))
    conv_e = _law(ctx, E.exp, ih_c)
    eul = _law(ctx, E.euler, h0)
    re_lim_eq = ctx.trans(
        ctx.congr(eul, (z, C.re(z))),
        C.real_ring_eq(
            ctx, C.re(C.add(C.of_real(E.cos(h0)), C.mul(C.i, C.of_real(E.sin(h0))))), E.cos(h0)
        ),
    )
    im_lim_eq = ctx.trans(
        ctx.congr(eul, (z, C.im(z))),
        C.real_ring_eq(
            ctx, C.im(C.add(C.of_real(E.cos(h0)), C.mul(C.i, C.of_real(E.sin(h0))))), E.sin(h0)
        ),
    )
    re_t = ctx.subst(
        re_lim_eq,
        _use(
            ctx,
            S.tends_subsequence,
            (CA.real_parts(CA.partials(seq_e)), C.re(E.exp(ih_c)), Lam(n, N.succ(n))),
            grows,
            ctx.and_left(conv_e),
        ),
        (r, AN.tends(Lam(n, C.re(CA.partial_sum(seq_e, N.succ(n)))), r)),
    )
    im_t = ctx.subst(
        im_lim_eq,
        _use(
            ctx,
            S.tends_subsequence,
            (CA.imag_parts(CA.partials(seq_e)), C.im(E.exp(ih_c)), Lam(n, N.succ(n))),
            grows,
            ctx.and_right(conv_e),
        ),
        (r, AN.tends(Lam(n, C.im(CA.partial_sum(seq_e, N.succ(n)))), r)),
    )

    ctx.split()
    with ctx.focus():  # |cos(h) - 1| <= 2|h|
        sub_t = _use(
            ctx,
            AN.tends_sub,
            (Lam(n, C.re(CA.partial_sum(seq_e, N.succ(n)))), Lam(n, R.one), E.cos(h0), R.one),
            re_t,
            _law(ctx, AN.tends_const, R.one),
        )
        abs_t = _use(
            ctx,
            AN.tends_comp,
            (
                Lam(r, AN.abs_(r)),
                Lam(n, R.sub(C.re(CA.partial_sum(seq_e, N.succ(n))), R.one)),
                R.sub(E.cos(h0), R.one),
            ),
            _law(ctx, AN.continuous_abs, R.sub(E.cos(h0), R.one)),
            sub_t,
        )
        all_le = ctx.have(
            ForAll(
                n,
                R.le(
                    AN.abs_(R.sub(C.re(CA.partial_sum(seq_e, N.succ(n))), R.one)), R.mul(two_r, ah)
                ),
            )
        )
        with ctx.focus():
            n0 = ctx.intro()
            re_sub = C.real_ring_eq(
                ctx,
                R.sub(C.re(CA.partial_sum(seq_e, N.succ(n0))), R.one),
                C.re(C.sub(CA.partial_sum(seq_e, N.succ(n0)), C.one)),
            )
            ctx.rewrite(re_sub)
            ctx.exact(
                _use(
                    ctx,
                    R.le_trans,
                    (
                        AN.abs_(C.re(C.sub(CA.partial_sum(seq_e, N.succ(n0)), C.one))),
                        C.norm(C.sub(CA.partial_sum(seq_e, N.succ(n0)), C.one)),
                        R.mul(two_r, ah),
                    ),
                    _law(ctx, C.abs_re_le_norm, C.sub(CA.partial_sum(seq_e, N.succ(n0)), C.one)),
                    ctx.spec(ps_bound, n0),
                )
            )
        ctx.exact(
            _use(
                ctx,
                tends_le,
                (
                    Lam(n, AN.abs_(R.sub(C.re(CA.partial_sum(seq_e, N.succ(n))), R.one))),
                    AN.abs_(R.sub(E.cos(h0), R.one)),
                    R.mul(two_r, ah),
                ),
                abs_t,
                all_le,
            )
        )
    with ctx.focus():  # |sin(h)| <= 2|h|
        abs_t = _use(
            ctx,
            AN.tends_comp,
            (Lam(r, AN.abs_(r)), Lam(n, C.im(CA.partial_sum(seq_e, N.succ(n)))), E.sin(h0)),
            _law(ctx, AN.continuous_abs, E.sin(h0)),
            im_t,
        )
        all_le = ctx.have(
            ForAll(n, R.le(AN.abs_(C.im(CA.partial_sum(seq_e, N.succ(n)))), R.mul(two_r, ah)))
        )
        with ctx.focus():
            n0 = ctx.intro()
            im_sub = C.real_ring_eq(
                ctx,
                C.im(CA.partial_sum(seq_e, N.succ(n0))),
                C.im(C.sub(CA.partial_sum(seq_e, N.succ(n0)), C.one)),
            )
            ctx.rewrite(im_sub)
            ctx.exact(
                _use(
                    ctx,
                    R.le_trans,
                    (
                        AN.abs_(C.im(C.sub(CA.partial_sum(seq_e, N.succ(n0)), C.one))),
                        C.norm(C.sub(CA.partial_sum(seq_e, N.succ(n0)), C.one)),
                        R.mul(two_r, ah),
                    ),
                    _law(ctx, C.abs_im_le_norm, C.sub(CA.partial_sum(seq_e, N.succ(n0)), C.one)),
                    ctx.spec(ps_bound, n0),
                )
            )
        ctx.exact(
            _use(
                ctx,
                tends_le,
                (
                    Lam(n, AN.abs_(C.im(CA.partial_sum(seq_e, N.succ(n))))),
                    AN.abs_(E.sin(h0)),
                    R.mul(two_r, ah),
                ),
                abs_t,
                all_le,
            )
        )


@pi_thy.theorem
def cos_lipschitz() -> Prop:
    return ForAll(
        [x, y],
        R.le(AN.abs_(R.sub(y, x)), R.one)
        >> R.le(AN.abs_(R.sub(E.cos(y), E.cos(x))), R.mul(four_r, AN.abs_(R.sub(y, x)))),
    )


@pi_thy.proof(cos_lipschitz)
def _prove_cos_lipschitz(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    hd = ctx.intro()
    d = R.sub(y0, x0)
    ad = AN.abs_(d)
    b = _use(ctx, exp_imag_sub_one_bound, (d,), hd)
    bc, bs = ctx.and_left(b), ctx.and_right(b)
    # cos(y0) - cos(x0) = cos(x0)*(cos(d) - 1) - sin(x0)*sin(d)
    diff_id = chain(
        ctx,
        ctx.congr(R.ring_eq(ctx, y0, R.add(x0, d)), (r, R.sub(E.cos(r), E.cos(x0)))),
        ctx.congr(_law(ctx, EL.cos_add, x0, d), (r, R.sub(r, E.cos(x0)))),
        R.ring_eq(
            ctx,
            R.sub(R.sub(R.mul(E.cos(x0), E.cos(d)), R.mul(E.sin(x0), E.sin(d))), E.cos(x0)),
            R.add(R.mul(E.cos(x0), R.sub(E.cos(d), R.one)), R.neg(R.mul(E.sin(x0), E.sin(d)))),
        ),
    )
    t1 = R.mul(E.cos(x0), R.sub(E.cos(d), R.one))
    t2 = R.neg(R.mul(E.sin(x0), E.sin(d)))
    tri = _law(ctx, AN.abs_add, t1, t2)
    b1 = ctx.subst(
        R.ring_eq(ctx, R.mul(R.one, R.mul(two_r, ad)), R.mul(two_r, ad)),
        ctx.subst(
            ctx.symm(_law(ctx, AN.abs_mul, E.cos(x0), R.sub(E.cos(d), R.one))),
            _use(
                ctx,
                AN.mul_le_mul,
                (AN.abs_(E.cos(x0)), R.one, AN.abs_(R.sub(E.cos(d), R.one)), R.mul(two_r, ad)),
                _law(ctx, AN.abs_nonneg, E.cos(x0)),
                _law(ctx, abs_cos_le_one, x0),
                _law(ctx, AN.abs_nonneg, R.sub(E.cos(d), R.one)),
                bc,
            ),
            (r, R.le(r, R.mul(R.one, R.mul(two_r, ad)))),
        ),
        (r, R.le(AN.abs_(t1), r)),
    )
    b2 = ctx.subst(
        R.ring_eq(ctx, R.mul(R.one, R.mul(two_r, ad)), R.mul(two_r, ad)),
        ctx.subst(
            ctx.symm(
                ctx.trans(
                    _law(ctx, AN.abs_neg, R.mul(E.sin(x0), E.sin(d))),
                    _law(ctx, AN.abs_mul, E.sin(x0), E.sin(d)),
                )
            ),
            _use(
                ctx,
                AN.mul_le_mul,
                (AN.abs_(E.sin(x0)), R.one, AN.abs_(E.sin(d)), R.mul(two_r, ad)),
                _law(ctx, AN.abs_nonneg, E.sin(x0)),
                _law(ctx, abs_sin_le_one, x0),
                _law(ctx, AN.abs_nonneg, E.sin(d)),
                bs,
            ),
            (r, R.le(r, R.mul(R.one, R.mul(two_r, ad)))),
        ),
        (r, R.le(AN.abs_(t2), r)),
    )
    tot = ctx.subst(
        R.ring_eq(ctx, R.add(R.mul(two_r, ad), R.mul(two_r, ad)), R.mul(four_r, ad)),
        _use(
            ctx,
            AN.add_le_add,
            (AN.abs_(t1), R.mul(two_r, ad), AN.abs_(t2), R.mul(two_r, ad)),
            b1,
            b2,
        ),
        (r, R.le(R.add(AN.abs_(t1), AN.abs_(t2)), r)),
    )
    ctx.rewrite(diff_id)
    ctx.exact(
        _use(
            ctx,
            R.le_trans,
            (AN.abs_(R.add(t1, t2)), R.add(AN.abs_(t1), AN.abs_(t2)), R.mul(four_r, ad)),
            tri,
            tot,
        )
    )


@pi_thy.theorem
def cos_continuous() -> Prop:
    return ForAll(x, AN.continuous_at(Lam(y, E.cos(y)), x))


@pi_thy.proof(cos_continuous)
def _prove_cos_continuous(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    eps0 = ctx.intro()
    heps = ctx.intro()
    # delta = min(1, eps0 * inv(5))
    five_r = R.Real(5)
    five_pos = _pos_real(ctx, 5)
    e5 = R.mul(eps0, R.inv(five_r))
    e5_pos = _use(
        ctx, R.mul_pos, (eps0, R.inv(five_r)), heps, _use(ctx, AN.inv_pos, (five_r,), five_pos)
    )
    d0, hd_spec = ctx.obtain(
        _use(ctx, AN.min_exists, (R.one, e5), _law(ctx, R.zero_lt_one), e5_pos)
    )
    d_pos = ctx.and_left(hd_spec)
    d_le1 = ctx.and_left(ctx.and_right(hd_spec))
    d_le_e5 = ctx.and_right(ctx.and_right(hd_spec))
    ctx.exists(d0)
    ctx.split()
    with ctx.focus():
        ctx.exact(d_pos)
    with ctx.focus():
        y0 = ctx.intro()
        hy = ctx.intro()  # |y0 - x0| < d0
        ad = AN.abs_(R.sub(y0, x0))
        ad_le1 = _use(
            ctx, R.le_of_lt, (ad, R.one), _use(ctx, AN.lt_of_lt_of_le, (ad, d0, R.one), hy, d_le1)
        )
        lip = _use(ctx, cos_lipschitz, (x0, y0), ad_le1)
        ad_lt_e5 = _use(ctx, AN.lt_of_lt_of_le, (ad, d0, e5), hy, d_le_e5)
        four_pos = _pos_real(ctx, 4)
        # 4 * ad < 4 * e5 < 4 * e5 + e5 = 5 * e5 = eps0
        five_inv = _use(ctx, R.mul_inv, (five_r,), AN.ne_of_pos(ctx, five_r, five_pos))
        five_e5 = chain(
            ctx,
            ctx.congr(_law(ctx, R.mul_comm, eps0, R.inv(five_r)), (r, R.mul(five_r, r))),
            ctx.symm(_law(ctx, R.mul_assoc, five_r, R.inv(five_r), eps0)),
            ctx.congr(five_inv, (r, R.mul(r, eps0))),
            _law(ctx, R.one_mul, eps0),
        )
        four_plus_one = R.ring_eq(ctx, R.add(four_r, R.one), five_r)
        step_45 = chain(
            ctx,
            ctx.congr(ctx.symm(_law(ctx, R.one_mul, e5)), (r, R.add(R.mul(four_r, e5), r))),
            ctx.symm(_law(ctx, R.add_mul, four_r, R.one, e5)),
            ctx.congr(four_plus_one, (r, R.mul(r, e5))),
            five_e5,
        )
        four_e5_lt_eps = ctx.subst(
            step_45,
            _use(ctx, AN.lt_add_pos, (R.mul(four_r, e5), e5), e5_pos),
            (r, R.lt(R.mul(four_r, e5), r)),
        )
        # 4 * ad < 4 * e5 from 0 < 4 * (e5 - ad)
        sub_gt0 = _use(ctx, AN.sub_pos, (ad, e5), ad_lt_e5)
        four_diff_pos = _use(ctx, R.mul_pos, (four_r, R.sub(e5, ad)), four_pos, sub_gt0)
        four_ad_lt_4e5 = ctx.subst(
            chain(
                ctx,
                ctx.symm(_law(ctx, R.mul_add, four_r, ad, R.sub(e5, ad))),
                ctx.congr(
                    chain(
                        ctx,
                        ctx.congr(_law(ctx, R.add_comm, e5, R.neg(ad)), (r, R.add(ad, r))),
                        ctx.symm(_law(ctx, R.add_assoc, ad, R.neg(ad), e5)),
                        ctx.congr(_law(ctx, R.add_neg, ad), (r, R.add(r, e5))),
                        _law(ctx, R.zero_add, e5),
                    ),
                    (r, R.mul(four_r, r)),
                ),
            ),
            _use(
                ctx, AN.lt_add_pos, (R.mul(four_r, ad), R.mul(four_r, R.sub(e5, ad))), four_diff_pos
            ),
            (r, R.lt(R.mul(four_r, ad), r)),
        )
        four_ad_lt_eps = _use(
            ctx,
            AN.lt_of_lt_of_le,
            (R.mul(four_r, ad), R.mul(four_r, e5), eps0),
            four_ad_lt_4e5,
            _use(ctx, R.le_of_lt, (R.mul(four_r, e5), eps0), four_e5_lt_eps),
        )
        ctx.exact(
            _use(
                ctx,
                AN.lt_of_le_of_lt,
                (AN.abs_(R.sub(E.cos(y0), E.cos(x0))), R.mul(four_r, ad), eps0),
                lip,
                four_ad_lt_eps,
            )
        )


# --- alternating series bounds: cos(2) < 0 and sin(x) > 0 on (0, 2] ---------------------


@pi_thy.theorem
def neg_one_pow_even() -> Prop:
    return ForAll(k, Eq(P.pow(R.neg(R.one), SS.even(k)), R.one))


@pi_thy.proof(neg_one_pow_even)
def _prove_neg_one_pow_even(ctx: ProofContext) -> None:
    k0 = ctx.intro()
    ctx.rewrite(_law(ctx, EL.pow_neg_even, R.one, k0))
    ctx.exact(_law(ctx, P.one_pow, SS.even(k0)))


@pi_thy.theorem
def neg_one_pow_odd() -> Prop:
    return ForAll(k, Eq(P.pow(R.neg(R.one), SS.odd(k)), R.neg(R.one)))


@pi_thy.proof(neg_one_pow_odd)
def _prove_neg_one_pow_odd(ctx: ProofContext) -> None:
    k0 = ctx.intro()
    ctx.rewrite(_law(ctx, EL.pow_neg_odd, R.one, k0))
    ctx.rewrite(_law(ctx, P.one_pow, SS.odd(k0)))
    ctx.rfl()


@pi_thy.theorem
def taylor_step2() -> Prop:
    """((n+1)*(n+2)) * T.term(x, n+2) = x^2 * T.term(x, n)."""
    return ForAll(
        [x, n],
        Eq(
            R.mul(
                R.mul(P.of_nat(N.succ(n)), P.of_nat(N.succ(N.succ(n)))),
                T.term(x, N.succ(N.succ(n))),
            ),
            R.mul(R.mul(x, x), T.term(x, n)),
        ),
    )


@pi_thy.proof(taylor_step2)
def _prove_taylor_step2(ctx: ProofContext) -> None:
    x0, n0 = ctx.intro(), ctx.intro()
    a1, a2 = P.of_nat(N.succ(n0)), P.of_nat(N.succ(N.succ(n0)))
    fn = P.factorial(n0)
    a1_pos, a2_pos = _law(ctx, P.of_nat_succ_pos, n0), _law(ctx, P.of_nat_succ_pos, N.succ(n0))
    fn_pos = _law(ctx, P.factorial_pos, n0)
    # a2 * inv(a2 * (a1 * fn)) = inv(a1 * fn), and a1 * inv(a1 * fn) = inv(fn)
    c1 = EL._mul_inv_cancel_left(
        ctx, a2, R.mul(a1, fn), a2_pos, _use(ctx, R.mul_pos, (a1, fn), a1_pos, fn_pos)
    )
    c2 = EL._mul_inv_cancel_left(ctx, a1, fn, a1_pos, fn_pos)
    ctx.rewrite(_law(ctx, P.pow_succ, x0, N.succ(n0)))
    ctx.rewrite(_law(ctx, P.pow_succ, x0, n0))
    ctx.rewrite(_law(ctx, P.factorial_succ, N.succ(n0)))
    ctx.rewrite(_law(ctx, P.factorial_succ, n0))
    # Rearrange to x^n * x^2 * (a1 * (a2 * inv(a2 * (a1 * fn))))
    u = AN._var("_u", R.Real, x0, fn, a1, a2)
    step = chain(
        ctx,
        R.ring_eq(
            ctx,
            R.mul(
                R.mul(a1, a2),
                R.mul(R.mul(R.mul(P.pow(x0, n0), x0), x0), R.inv(R.mul(a2, R.mul(a1, fn)))),
            ),
            R.mul(
                R.mul(R.mul(x0, x0), P.pow(x0, n0)),
                R.mul(a1, R.mul(a2, R.inv(R.mul(a2, R.mul(a1, fn))))),
            ),
        ),
        ctx.congr(c1, (u, R.mul(R.mul(R.mul(x0, x0), P.pow(x0, n0)), R.mul(a1, u)))),
        ctx.congr(c2, (u, R.mul(R.mul(R.mul(x0, x0), P.pow(x0, n0)), u))),
        R.ring_eq(
            ctx,
            R.mul(R.mul(R.mul(x0, x0), P.pow(x0, n0)), R.inv(fn)),
            R.mul(R.mul(x0, x0), R.mul(P.pow(x0, n0), R.inv(fn))),
        ),
    )
    ctx.exact(step)


def _of_nat_ge(ctx: ProofContext, base: int, k0: Term) -> Fact:
    """R.Real(base) <= P.of_nat(add(numeral(base), k0)) or similar; build n_real <= P.of_nat(succ^base(k0))."""
    t = k0
    for _ in range(base):
        t = N.succ(t)
    # Prove directly by rewriting P.of_nat_succ `base` times
    h = ctx.have(R.le(R.Real(base), P.of_nat(t)))
    with ctx.focus():
        for j in range(base - 1, -1, -1):
            sub_t = k0
            for _ in range(j):
                sub_t = N.succ(sub_t)
            ctx.rewrite(_law(ctx, P.of_nat_succ, sub_t))
        step = _use(
            ctx,
            AN.add_le_add,
            (R.zero, P.of_nat(k0), R.Real(base), R.Real(base)),
            _law(ctx, P.of_nat_nonneg, k0),
            _law(ctx, R.le_refl, R.Real(base)),
        )
        rhs_t = P.of_nat(k0)
        for _ in range(base):
            rhs_t = R.add(rhs_t, R.one)
        ctx.exact(
            ctx.subst(
                R.ring_eq(ctx, R.add(P.of_nat(k0), R.Real(base)), rhs_t),
                ctx.subst(
                    R.ring_eq(ctx, R.add(R.zero, R.Real(base)), R.Real(base)),
                    step,
                    (r, R.le(r, R.add(P.of_nat(k0), R.Real(base)))),
                ),
                (r, R.le(R.Real(base), r)),
            )
        )
    return h


@pi_thy.theorem
def cos_two_lt_zero() -> Prop:
    return R.lt(E.cos(two_r), R.zero)


@pi_thy.proof(cos_two_lt_zero)
def _prove_cos_two_lt_zero(ctx: ProofContext) -> None:
    two_pos = _pos_real(ctx, 2)
    two_nn = _use(ctx, R.le_of_lt, (R.zero, two_r), two_pos)
    three_n = N.succ(N.succ(N.succ(N.zero)))

    # 1) For all k >= 1, T.term(2, even(S(k))) <= T.term(2, even(k))
    step_dec = ctx.have(
        ForAll(
            k,
            R.le(T.term(two_r, SS.even(N.succ(N.succ(k)))), T.term(two_r, SS.even(N.succ(k)))),
        )
    )
    with ctx.focus():
        k0 = ctx.intro()
        en = SS.even(N.succ(k0))  # = S(S(even(k0)))
        a1, a2 = P.of_nat(N.succ(en)), P.of_nat(N.succ(N.succ(en)))
        a1_pos, a2_pos = _law(ctx, P.of_nat_succ_pos, en), _law(ctx, P.of_nat_succ_pos, N.succ(en))
        prod_pos = _use(ctx, R.mul_pos, (a1, a2), a1_pos, a2_pos)
        # a1 >= 3, a2 >= 4, so a1*a2 >= 12 >= 4 = 2*2
        # Rewrite en = S(S(even(k0))) via SS.even_succ
        en_eq = _law(ctx, SS.even_succ, k0)
        ek = SS.even(k0)
        a1_ge3 = ctx.subst(
            ctx.congr(ctx.symm(en_eq), (n, P.of_nat(N.succ(n)))),
            _of_nat_ge(ctx, 3, ek),
            (r, R.le(three_r, r)),
        )
        a2_ge4 = ctx.subst(
            ctx.congr(ctx.symm(en_eq), (n, P.of_nat(N.succ(N.succ(n))))),
            _of_nat_ge(ctx, 4, ek),
            (r, R.le(four_r, r)),
        )
        three_nn = _use(ctx, R.le_of_lt, (R.zero, three_r), _pos_real(ctx, 3))
        four_nn = _use(ctx, R.le_of_lt, (R.zero, four_r), _pos_real(ctx, 4))
        twelve_le = _use(
            ctx, AN.mul_le_mul, (three_r, a1, four_r, a2), three_nn, a1_ge3, four_nn, a2_ge4
        )
        # 4 <= 3 * 4 <= a1 * a2
        four_le_12 = ctx.subst(
            R.ring_eq(ctx, R.add(four_r, R.Real(8)), R.mul(three_r, four_r)),
            ctx.subst(
                _law(ctx, R.add_zero, four_r),
                _use(
                    ctx,
                    AN.add_le_add,
                    (four_r, four_r, R.zero, R.Real(8)),
                    _law(ctx, R.le_refl, four_r),
                    _use(ctx, R.le_of_lt, (R.zero, R.Real(8)), _pos_real(ctx, 8)),
                ),
                (r, R.le(r, R.add(four_r, R.Real(8)))),
            ),
            (r, R.le(four_r, r)),
        )
        sq2_le = ctx.subst(
            R.ring_eq(ctx, four_r, R.mul(two_r, two_r)),
            _use(
                ctx,
                R.le_trans,
                (four_r, R.mul(three_r, four_r), R.mul(a1, a2)),
                four_le_12,
                twelve_le,
            ),
            (r, R.le(r, R.mul(a1, a2))),
        )
        u_nn = ctx.spec(_use(ctx, T.term_nonneg, (two_r,), two_nn), en)
        mul_bound = _use(
            ctx,
            AN.mul_le_mul,
            (R.mul(two_r, two_r), R.mul(a1, a2), T.term(two_r, en), T.term(two_r, en)),
            _use(ctx, R.mul_nonneg, (two_r, two_r), two_nn, two_nn),
            sq2_le,
            u_nn,
            _law(ctx, R.le_refl, T.term(two_r, en)),
        )
        # Rewrite even(S(S(k0))) = S(S(en)) and use taylor_step2
        ctx.rewrite(_law(ctx, SS.even_succ, N.succ(k0)))
        lhs_eq = _law(ctx, taylor_step2, two_r, en)
        mul_le = ctx.subst(
            ctx.symm(lhs_eq), mul_bound, (r, R.le(r, R.mul(R.mul(a1, a2), T.term(two_r, en))))
        )
        ctx.exact(
            _le_of_mul_le(
                ctx,
                T.term(two_r, N.succ(N.succ(en))),
                T.term(two_r, en),
                R.mul(a1, a2),
                prod_pos,
                mul_le,
            )
        )

    # 2) For all m, S_{3 + 2m}(cos_terms(2)) <= S_3(cos_terms(2))
    ct2 = E.cos_terms(two_r)
    s3 = S.partial_sum(ct2, three_n)
    sub_le_s3 = ctx.have(ForAll(m, R.le(S.partial_sum(ct2, N.add(three_n, SS.even(m))), s3)))
    with ctx.focus():
        ctx.induction()
        with ctx.focus():
            ctx.rewrite(_law(ctx, N.add_zero, N.zero))
            ctx.rewrite(_law(ctx, N.add_zero, three_n))
            ctx.exact(_law(ctx, R.le_refl, s3))
        with ctx.focus():
            m0, ih = ctx.intro(), ctx.intro()
            idx = N.add(three_n, SS.even(m0))
            # 3 + even(S(m0)) = S(S(3 + even(m0)))
            ctx.rewrite(_law(ctx, SS.even_succ, m0))
            ctx.rewrite(_law(ctx, N.add_succ, three_n, N.succ(SS.even(m0))))
            ctx.rewrite(_law(ctx, N.add_succ, three_n, SS.even(m0)))
            ctx.rewrite(_law(ctx, S.partial_sum_succ, ct2, N.succ(idx)))
            ctx.rewrite(_law(ctx, S.partial_sum_succ, ct2, idx))
            # Pair ct2(idx) + ct2(S(idx)) <= 0
            # Note idx = 3 + 2*m0 = S(2*(m0 + 1)) is odd, S(idx) = 2*(m0 + 2) is even!
            # Rewrite idx = odd(S(m0)) and S(idx) = even(S(S(m0)))!
            idx_odd = ctx.have(Eq(idx, SS.odd(N.succ(m0))))
            with ctx.focus():
                ctx.rewrite(_law(ctx, SS.even_succ, m0))
                ctx.ring()
            sidx_even = ctx.have(Eq(N.succ(idx), SS.even(N.succ(N.succ(m0)))))
            with ctx.focus():
                ctx.rewrite(_law(ctx, SS.even_succ, N.succ(m0)))
                ctx.rewrite(_law(ctx, SS.even_succ, m0))
                ctx.ring()
            pair_nonpos = ctx.have(R.le(R.add(ct2(idx), ct2(N.succ(idx))), R.zero))
            with ctx.focus():
                ctx.rewrite(sidx_even)
                ctx.rewrite(idx_odd)
                ctx.rewrite(_law(ctx, neg_one_pow_odd, N.succ(m0)))
                ctx.rewrite(_law(ctx, neg_one_pow_even, N.succ(N.succ(m0))))
                # (-1)*u(odd(S(m0))) + 1*u(even(S(S(m0)))) <= 0 since u(S(odd(S(m0)))) <= u(odd(S(m0)))
                # Wait: odd(S(m0)) = S(even(S(m0))) = S(2*m0 + 2) = 2*m0 + 3, and even(S(S(m0))) = S(odd(S(m0)))!
                dec_inst = ctx.spec(step_dec, SS.even(N.succ(m0)))
                eq_s2 = ctx.have(
                    Eq(N.succ(N.succ(SS.even(N.succ(m0)))), SS.even(N.succ(N.succ(m0))))
                )
                with ctx.focus():
                    ctx.rewrite(_law(ctx, SS.even_succ, N.succ(m0)))
                    ctx.rfl()
                j_v = AN._var("_j", N.Nat, m0)
                dec_clean = ctx.subst(
                    eq_s2,
                    dec_inst,
                    (
                        j_v,
                        R.le(
                            T.term(two_r, SS.even(j_v)), T.term(two_r, SS.even(SS.odd(N.succ(m0))))
                        ),
                    ),
                )
                u_hi = T.term(two_r, SS.even(SS.odd(N.succ(m0))))
                u_lo = T.term(two_r, SS.even(SS.even(N.succ(N.succ(m0)))))
                # Prove (-1)*a + 1*b <= 0 from b <= a using abstract lemma
                alt_le0 = ctx.have(
                    ForAll(
                        [x, y],
                        R.le(y, x) >> R.le(R.add(R.mul(R.neg(R.one), x), R.mul(R.one, y)), R.zero),
                    )
                )
                with ctx.focus():
                    a0, b0, hle = ctx.intro(), ctx.intro(), ctx.intro()
                    s0 = ctx.subst(
                        R.ring_eq(ctx, R.sub(a0, a0), R.zero),
                        _use(
                            ctx,
                            AN.add_le_add,
                            (b0, a0, R.neg(a0), R.neg(a0)),
                            hle,
                            _law(ctx, R.le_refl, R.neg(a0)),
                        ),
                        (r, R.le(R.sub(b0, a0), r)),
                    )
                    ctx.exact(
                        ctx.subst(
                            R.ring_eq(
                                ctx, R.sub(b0, a0), R.add(R.mul(R.neg(R.one), a0), R.mul(R.one, b0))
                            ),
                            s0,
                            (r, R.le(r, R.zero)),
                        )
                    )
                ctx.exact(ctx.mp(ctx.spec(ctx.spec(alt_le0, u_hi), u_lo), dec_clean))
            # (S_idx + ct2(idx)) + ct2(S(idx)) = S_idx + (ct2(idx) + ct2(S(idx))) <= s3 + 0 = s3
            sum_le = _use(
                ctx,
                AN.add_le_add,
                (S.partial_sum(ct2, idx), s3, R.add(ct2(idx), ct2(N.succ(idx))), R.zero),
                ih,
                pair_nonpos,
            )
            ctx.exact(
                ctx.subst(
                    _law(ctx, R.add_zero, s3),
                    ctx.subst(
                        ctx.symm(
                            _law(
                                ctx,
                                R.add_assoc,
                                S.partial_sum(ct2, idx),
                                EL._app(ct2, idx),
                                EL._app(ct2, N.succ(idx)),
                            )
                        ),
                        sum_le,
                        (r, R.le(r, R.add(s3, R.zero))),
                    ),
                    (r, R.le(R.add(R.add(S.partial_sum(ct2, idx), ct2(idx)), ct2(N.succ(idx))), r)),
                )
            )

    # 3) Compute s3 = -inv(3) < 0
    s3_lt_zero = ctx.have(R.lt(s3, R.zero))
    with ctx.focus():
        # Unfold s3 = ((0 + ct2(0)) + ct2(1)) + ct2(2)
        # Multiply by 24 > 0: 24 * s3 = 24*(1 - 2 + 16/24) = 24 - 48 + 16 = -8 < 0!
        # Even simpler: prove 24 * s3 = -8, then since 24 > 0 and -8 < 0, s3 < 0!
        z_n = N.zero
        n1 = N.succ(z_n)
        n2 = N.succ(n1)
        n4 = N.succ(N.succ(n2))
        # f(0) = 1, f(2) = 2, f(4) = 24
        f0_eq = _law(ctx, P.factorial_zero)
        f2_eq = ctx.have(Eq(P.factorial(n2), two_r))
        with ctx.focus():
            ctx.rewrite(_law(ctx, P.factorial_succ, n1))
            ctx.rewrite(_law(ctx, P.factorial_succ, z_n))
            ctx.rewrite(f0_eq)
            ctx.rewrite(_law(ctx, P.of_nat_succ, n1))
            ctx.rewrite(_law(ctx, P.of_nat_one))
            ctx.ring()
        f4_eq = ctx.have(Eq(P.factorial(n4), R.Real(24)))
        with ctx.focus():
            n3 = N.succ(n2)
            ctx.rewrite(_law(ctx, P.factorial_succ, n3))
            ctx.rewrite(_law(ctx, P.factorial_succ, n2))
            ctx.rewrite(f2_eq)
            ctx.rewrite(_law(ctx, P.of_nat_succ, n3))
            ctx.rewrite(_law(ctx, P.of_nat_succ, n2))
            ctx.rewrite(_law(ctx, P.of_nat_succ, n1))
            ctx.rewrite(_law(ctx, P.of_nat_one))
            ctx.ring()
        # Evaluate 3 * s3 = -1 (using 4 * inv(2) = 2 and 3 * (16 * inv(24)) = 2 * (24 * inv(24)) = 2)
        inv1 = EL._inv_one(ctx)
        inv2 = _use(ctx, R.mul_inv, (two_r,), AN.ne_of_pos(ctx, two_r, two_pos))
        p3 = _pos_real(ctx, 3)
        p24 = _pos_real(ctx, 24)
        inv24 = _use(ctx, R.mul_inv, (R.Real(24),), AN.ne_of_pos(ctx, R.Real(24), p24))
        u = AN._var("_u", R.Real)
        # Step 1: 4 * inv(2) = 2
        four_inv2 = chain(
            ctx,
            R.ring_eq(
                ctx,
                R.mul(R.mul(two_r, two_r), R.inv(two_r)),
                R.mul(two_r, R.mul(two_r, R.inv(two_r))),
            ),
            ctx.congr(inv2, (u, R.mul(two_r, u))),
            _law(ctx, R.mul_one, two_r),
        )
        # Step 2: 3 * (16 * inv(24)) = 2 * (24 * inv(24)) = 2
        t24 = R.Real(24)
        t8 = R.Real(8)
        t24_eq = R.ring_eq(ctx, t24, R.mul(three_r, t8))
        t16 = R.mul(R.mul(R.mul(two_r, two_r), two_r), two_r)
        t16_eq = R.ring_eq(ctx, t16, R.mul(two_r, t8))
        # 3 * ((2 * t8) * inv(t24)) = (3 * (2 * t8)) * inv(t24) = (2 * (3 * t8)) * inv(t24) = 2 * ((3 * t8) * inv(t24))
        three_16_inv24 = chain(
            ctx,
            ctx.congr(t16_eq, (u, R.mul(three_r, R.mul(u, R.inv(t24))))),
            ctx.symm(_law(ctx, R.mul_assoc, three_r, R.mul(two_r, t8), R.inv(t24))),
            ctx.congr(
                chain(
                    ctx,
                    ctx.symm(_law(ctx, R.mul_assoc, three_r, two_r, t8)),
                    ctx.congr(_law(ctx, R.mul_comm, three_r, two_r), (u, R.mul(u, t8))),
                    _law(ctx, R.mul_assoc, two_r, three_r, t8),
                ),
                (u, R.mul(u, R.inv(t24))),
            ),
            _law(ctx, R.mul_assoc, two_r, R.mul(three_r, t8), R.inv(t24)),
            ctx.congr(ctx.symm(t24_eq), (u, R.mul(two_r, R.mul(u, R.inv(t24))))),
            ctx.congr(inv24, (u, R.mul(two_r, u))),
            _law(ctx, R.mul_one, two_r),
        )
        s3_mul3 = ctx.have(Eq(R.mul(three_r, s3), R.neg(R.one)))
        with ctx.focus():
            ctx.rewrite(_law(ctx, S.partial_sum_succ, ct2, n2))
            ctx.rewrite(_law(ctx, S.partial_sum_succ, ct2, n1))
            ctx.rewrite(_law(ctx, S.partial_sum_succ, ct2, z_n))
            ctx.rewrite(_law(ctx, S.partial_sum_zero, ct2))
            e0 = _law(ctx, N.add_zero, z_n)
            e1 = ctx.have(Eq(SS.even(n1), n2))
            with ctx.focus():
                ctx.rewrite(_law(ctx, SS.even_succ, z_n))
                ctx.rewrite(e0)
                ctx.rfl()
            e2 = ctx.have(Eq(SS.even(n2), n4))
            with ctx.focus():
                ctx.rewrite(_law(ctx, SS.even_succ, n1))
                ctx.rewrite(e1)
                ctx.rfl()
            ctx.rewrite(e2)
            ctx.rewrite(e1)
            ctx.rewrite(e0)
            ctx.rewrite(f4_eq)
            ctx.rewrite(f2_eq)
            ctx.rewrite(f0_eq)
            ctx.rewrite(_law(ctx, P.pow_zero, R.neg(R.one)))
            ctx.rewrite(_law(ctx, P.pow_one, R.neg(R.one)))
            ctx.rewrite(_law(ctx, P.pow_succ, R.neg(R.one), n1))
            ctx.rewrite(_law(ctx, P.pow_one, R.neg(R.one)))
            ctx.rewrite(_law(ctx, P.pow_zero, two_r))
            ctx.rewrite(_law(ctx, P.pow_succ, two_r, N.succ(n2)))
            ctx.rewrite(_law(ctx, P.pow_succ, two_r, n2))
            ctx.rewrite(_law(ctx, P.pow_succ, two_r, n1))
            ctx.rewrite(_law(ctx, P.pow_one, two_r))
            ctx.rewrite(inv1)
            ctx.rewrite(four_inv2)
            # Target LHS is 3 * (p_head + p_tail)
            p_head = R.add(
                R.add(R.zero, R.mul(R.one, R.mul(R.one, R.one))), R.mul(R.neg(R.one), two_r)
            )
            p_tail = R.mul(R.mul(R.neg(R.one), R.neg(R.one)), R.mul(t16, R.inv(t24)))
            tail_simp = chain(
                ctx,
                ctx.congr(
                    R.ring_eq(ctx, R.mul(R.neg(R.one), R.neg(R.one)), R.one),
                    (u, R.mul(u, R.mul(t16, R.inv(t24)))),
                ),
                _law(ctx, R.one_mul, R.mul(t16, R.inv(t24))),
            )
            ctx.exact(
                chain(
                    ctx,
                    _law(ctx, R.mul_add, three_r, p_head, p_tail),
                    ctx.congr(
                        R.ring_eq(ctx, R.mul(three_r, p_head), R.neg(three_r)),
                        (u, R.add(u, R.mul(three_r, p_tail))),
                    ),
                    ctx.congr(
                        ctx.congr(tail_simp, (u, R.mul(three_r, u))), (u, R.add(R.neg(three_r), u))
                    ),
                    ctx.congr(three_16_inv24, (u, R.add(R.neg(three_r), u))),
                    R.ring_eq(ctx, R.add(R.neg(three_r), two_r), R.neg(R.one)),
                )
            )
        # 0 < 1 = -(3 * s3) = 3 * (-s3), so 0 < inv(3) * (3 * (-s3)) = -s3, hence s3 < 0
        neg_of_mul3 = ctx.have(ForAll(x, Eq(R.mul(three_r, x), R.neg(R.one)) >> R.lt(x, R.zero)))
        with ctx.focus():
            x0, hmul = ctx.intro(), ctx.intro()
            inv3 = _use(ctx, R.mul_inv, (three_r,), AN.ne_of_pos(ctx, three_r, p3))
            inv3_1 = chain(
                ctx,
                ctx.congr(
                    R.ring_eq(ctx, R.one, R.neg(R.neg(R.one))), (r, R.mul(R.inv(three_r), r))
                ),
                ctx.congr(ctx.symm(ctx.congr(hmul, (r, R.neg(r)))), (r, R.mul(R.inv(three_r), r))),
                R.ring_eq(
                    ctx,
                    R.mul(R.inv(three_r), R.neg(R.mul(three_r, x0))),
                    R.neg(R.mul(R.mul(three_r, R.inv(three_r)), x0)),
                ),
                ctx.congr(inv3, (r, R.neg(R.mul(r, x0)))),
                R.ring_eq(ctx, R.neg(R.mul(R.one, x0)), R.neg(x0)),
            )
            neg_x_gt0 = ctx.subst(
                inv3_1,
                _use(
                    ctx,
                    R.mul_pos,
                    (R.inv(three_r), R.one),
                    _use(ctx, AN.inv_pos, (three_r,), p3),
                    _law(ctx, R.zero_lt_one),
                ),
                (r, R.lt(R.zero, r)),
            )
            ctx.exact(
                ctx.subst(
                    _law(ctx, R.add_neg, x0),
                    _use(ctx, AN.lt_add_pos, (x0, R.neg(x0)), neg_x_gt0),
                    (r, R.lt(x0, r)),
                )
            )
        ctx.exact(ctx.mp(ctx.spec(neg_of_mul3, s3), s3_mul3))

    # 4) Pass to subsequence limit: cos(2) <= s3 < 0
    grows = ctx.have(ForAll(m, NO.le(m, N.add(three_n, SS.even(m)))))
    with ctx.focus():
        m0 = ctx.intro()
        ctx.exact(
            _use(
                ctx,
                NO.le_trans,
                (m0, SS.even(m0), N.add(three_n, SS.even(m0))),
                _law(ctx, NO.le_add, m0, m0),
                ctx.subst(
                    _law(ctx, N.add_comm, SS.even(m0), three_n),
                    _law(ctx, NO.le_add, SS.even(m0), three_n),
                    (n, NO.le(SS.even(m0), n)),
                ),
            )
        )
    sub_tends = _use(
        ctx,
        S.tends_subsequence,
        (S.partials(ct2), E.cos(two_r), Lam(m, N.add(three_n, SS.even(m)))),
        grows,
        _law(ctx, E.cos, two_r),
    )
    cos2_le_s3 = _use(
        ctx,
        tends_le,
        (Lam(m, S.partial_sum(ct2, N.add(three_n, SS.even(m)))), E.cos(two_r), s3),
        sub_tends,
        sub_le_s3,
    )
    ctx.exact(_use(ctx, AN.lt_of_le_of_lt, (E.cos(two_r), s3, R.zero), cos2_le_s3, s3_lt_zero))


@pi_thy.theorem
def sin_pos_on_two() -> Prop:
    return ForAll(x, R.lt(R.zero, x) >> (R.le(x, two_r) >> R.lt(R.zero, E.sin(x))))


@pi_thy.proof(sin_pos_on_two)
def _prove_sin_pos_on_two(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    hx_pos, hx_le2 = ctx.intro(), ctx.intro()
    hx_nn = _use(ctx, R.le_of_lt, (R.zero, x0), hx_pos)
    two_nn = _use(ctx, R.le_of_lt, (R.zero, two_r), _pos_real(ctx, 2))
    three_nn = _use(ctx, R.le_of_lt, (R.zero, three_r), _pos_real(ctx, 3))
    x2_le4 = ctx.subst(
        R.ring_eq(ctx, R.mul(two_r, two_r), four_r),
        _use(ctx, AN.mul_le_mul, (x0, two_r, x0, two_r), hx_nn, hx_le2, hx_nn, hx_le2),
        (r, R.le(R.mul(x0, x0), r)),
    )

    # 1) For all k, T.term(x0, odd(S(k))) <= T.term(x0, odd(k))
    step_dec = ctx.have(ForAll(k, R.le(T.term(x0, SS.odd(N.succ(k))), T.term(x0, SS.odd(k)))))
    with ctx.focus():
        k0 = ctx.intro()
        on = SS.odd(k0)
        a1, a2 = P.of_nat(N.succ(on)), P.of_nat(N.succ(N.succ(on)))
        a1_pos, a2_pos = _law(ctx, P.of_nat_succ_pos, on), _law(ctx, P.of_nat_succ_pos, N.succ(on))
        prod_pos = _use(ctx, R.mul_pos, (a1, a2), a1_pos, a2_pos)
        # a1 >= 2, a2 >= 3 → a1 * a2 >= 6 >= 4 >= x0^2
        a1_ge2 = _of_nat_ge(ctx, 2, SS.even(k0))
        a2_ge3 = _of_nat_ge(ctx, 3, SS.even(k0))
        six_le = _use(
            ctx, AN.mul_le_mul, (two_r, a1, three_r, a2), two_nn, a1_ge2, three_nn, a2_ge3
        )
        four_le6 = ctx.subst(
            R.ring_eq(ctx, R.add(four_r, two_r), R.mul(two_r, three_r)),
            ctx.subst(
                _law(ctx, R.add_zero, four_r),
                _use(
                    ctx,
                    AN.add_le_add,
                    (four_r, four_r, R.zero, two_r),
                    _law(ctx, R.le_refl, four_r),
                    two_nn,
                ),
                (r, R.le(r, R.add(four_r, two_r))),
            ),
            (r, R.le(four_r, r)),
        )
        x2_le_prod = _use(
            ctx,
            R.le_trans,
            (R.mul(x0, x0), four_r, R.mul(a1, a2)),
            x2_le4,
            _use(ctx, R.le_trans, (four_r, R.mul(two_r, three_r), R.mul(a1, a2)), four_le6, six_le),
        )
        v_nn = ctx.spec(_use(ctx, T.term_nonneg, (x0,), hx_nn), on)
        mul_bound = _use(
            ctx,
            AN.mul_le_mul,
            (R.mul(x0, x0), R.mul(a1, a2), T.term(x0, on), T.term(x0, on)),
            _use(ctx, R.mul_nonneg, (x0, x0), hx_nn, hx_nn),
            x2_le_prod,
            v_nn,
            _law(ctx, R.le_refl, T.term(x0, on)),
        )
        ctx.rewrite(_law(ctx, SS.even_succ, k0))
        lhs_eq = _law(ctx, taylor_step2, x0, on)
        mul_le = ctx.subst(
            ctx.symm(lhs_eq), mul_bound, (r, R.le(r, R.mul(R.mul(a1, a2), T.term(x0, on))))
        )
        ctx.exact(
            _le_of_mul_le(
                ctx, T.term(x0, N.succ(N.succ(on))), T.term(x0, on), R.mul(a1, a2), prod_pos, mul_le
            )
        )

    # 2) First pair S_2(sin_terms(x0)) > 0
    st = E.sin_terms(x0)
    two_n = N.succ(N.succ(N.zero))
    s2 = S.partial_sum(st, two_n)
    s2_pos = ctx.have(R.lt(R.zero, s2))
    with ctx.focus():
        z_n = N.zero
        n1 = N.succ(z_n)
        n3 = N.succ(two_n)
        f1_eq = ctx.have(Eq(P.factorial(n1), R.one))
        with ctx.focus():
            ctx.rewrite(_law(ctx, P.factorial_succ, z_n))
            ctx.rewrite(_law(ctx, P.factorial_zero))
            ctx.rewrite(_law(ctx, P.of_nat_one))
            ctx.ring()
        f3_eq = ctx.have(Eq(P.factorial(n3), six_r))
        with ctx.focus():
            ctx.rewrite(_law(ctx, P.factorial_succ, two_n))
            ctx.rewrite(_law(ctx, P.factorial_succ, n1))
            ctx.rewrite(f1_eq)
            ctx.rewrite(_law(ctx, P.of_nat_succ, two_n))
            ctx.rewrite(_law(ctx, P.of_nat_succ, n1))
            ctx.rewrite(_law(ctx, P.of_nat_one))
            ctx.ring()
        p6 = _pos_real(ctx, 6)
        inv6 = _use(ctx, R.mul_inv, (six_r,), AN.ne_of_pos(ctx, six_r, p6))
        inv1 = EL._inv_one(ctx)
        # 6 * s2 = x0 * (6 - x0^2) >= x0 * 2 > 0
        s2_mul6 = ctx.have(Eq(R.mul(six_r, s2), R.mul(x0, R.sub(six_r, R.mul(x0, x0)))))
        with ctx.focus():
            ctx.rewrite(_law(ctx, S.partial_sum_succ, st, n1))
            ctx.rewrite(_law(ctx, S.partial_sum_succ, st, z_n))
            ctx.rewrite(_law(ctx, S.partial_sum_zero, st))
            e0 = _law(ctx, N.add_zero, z_n)
            e1 = ctx.have(Eq(SS.even(n1), two_n))
            with ctx.focus():
                ctx.rewrite(_law(ctx, SS.even_succ, z_n))
                ctx.rewrite(e0)
                ctx.rfl()
            ctx.rewrite(e1)
            ctx.rewrite(e0)
            ctx.rewrite(f3_eq)
            ctx.rewrite(f1_eq)
            ctx.rewrite(_law(ctx, P.pow_zero, R.neg(R.one)))
            ctx.rewrite(_law(ctx, P.pow_one, R.neg(R.one)))
            ctx.rewrite(_law(ctx, P.pow_succ, x0, two_n))
            ctx.rewrite(_law(ctx, P.pow_succ, x0, n1))
            ctx.rewrite(_law(ctx, P.pow_one, x0))
            ctx.rewrite(inv1)
            u = AN._var("_u", R.Real, x0)
            ctx.exact(
                chain(
                    ctx,
                    R.ring_eq(
                        ctx,
                        ctx.goals[0].target.sides[0],
                        R.sub(
                            R.mul(six_r, x0),
                            R.mul(R.mul(R.mul(x0, x0), x0), R.mul(six_r, R.inv(six_r))),
                        ),
                    ),
                    ctx.congr(
                        inv6, (u, R.sub(R.mul(six_r, x0), R.mul(R.mul(R.mul(x0, x0), x0), u)))
                    ),
                    R.ring_eq(
                        ctx,
                        R.sub(R.mul(six_r, x0), R.mul(R.mul(R.mul(x0, x0), x0), R.one)),
                        R.mul(x0, R.sub(six_r, R.mul(x0, x0))),
                    ),
                )
            )
        # 2 <= 6 - x0^2 since x0^2 <= 4
        two_le_gap = ctx.subst(
            R.ring_eq(ctx, R.sub(six_r, four_r), two_r),
            _use(
                ctx,
                AN.add_le_add,
                (six_r, six_r, R.neg(four_r), R.neg(R.mul(x0, x0))),
                _law(ctx, R.le_refl, six_r),
                _neg_le_neg(ctx, R.mul(x0, x0), four_r, x2_le4),
            ),
            (r, R.le(r, R.sub(six_r, R.mul(x0, x0)))),
        )
        gap_pos = _use(
            ctx,
            AN.lt_of_lt_of_le,
            (R.zero, two_r, R.sub(six_r, R.mul(x0, x0))),
            _pos_real(ctx, 2),
            two_le_gap,
        )
        six_s2_pos = ctx.subst(
            ctx.symm(s2_mul6),
            _use(ctx, R.mul_pos, (x0, R.sub(six_r, R.mul(x0, x0))), hx_pos, gap_pos),
            (r, R.lt(R.zero, r)),
        )
        inv6_eq = chain(
            ctx,
            ctx.symm(_law(ctx, R.mul_assoc, R.inv(six_r), six_r, s2)),
            ctx.congr(_law(ctx, R.mul_comm, R.inv(six_r), six_r), (r, R.mul(r, s2))),
            ctx.congr(inv6, (r, R.mul(r, s2))),
            _law(ctx, R.one_mul, s2),
        )
        ctx.exact(
            ctx.subst(
                inv6_eq,
                _use(
                    ctx,
                    R.mul_pos,
                    (R.inv(six_r), R.mul(six_r, s2)),
                    _use(ctx, AN.inv_pos, (six_r,), p6),
                    six_s2_pos,
                ),
                (r, R.lt(R.zero, r)),
            )
        )

    # 3) For all m, s2 <= S_{2 + 2m}(st)
    sub_ge_s2 = ctx.have(ForAll(m, R.le(s2, S.partial_sum(st, SS.even(N.succ(m))))))
    with ctx.focus():
        ctx.induction()
        with ctx.focus():
            e1 = ctx.have(Eq(SS.even(N.succ(N.zero)), two_n))
            with ctx.focus():
                ctx.rewrite(_law(ctx, SS.even_succ, N.zero))
                ctx.rewrite(_law(ctx, N.add_zero, N.zero))
                ctx.rfl()
            ctx.rewrite(e1)
            ctx.exact(_law(ctx, R.le_refl, s2))
        with ctx.focus():
            m0, ih = ctx.intro(), ctx.intro()
            em = SS.even(N.succ(m0))
            ctx.rewrite(_law(ctx, SS.even_succ, N.succ(m0)))
            ctx.rewrite(_law(ctx, S.partial_sum_succ, st, N.succ(em)))
            ctx.rewrite(_law(ctx, S.partial_sum_succ, st, em))
            # Pair st(em) + st(S(em)) = v(em) - v(S(em)) >= 0
            pair_nn = ctx.have(R.le(R.zero, R.add(st(em), st(N.succ(em)))))
            with ctx.focus():
                ctx.rewrite(_law(ctx, neg_one_pow_even, N.succ(m0)))
                ctx.rewrite(_law(ctx, neg_one_pow_odd, N.succ(m0)))
                dec = ctx.spec(step_dec, em)
                v_hi, v_lo = T.term(x0, SS.odd(em)), T.term(x0, SS.odd(N.succ(em)))
                alt_ge0 = ctx.have(
                    ForAll(
                        [y, r],
                        R.le(r, y) >> R.le(R.zero, R.add(R.mul(R.one, y), R.mul(R.neg(R.one), r))),
                    )
                )
                with ctx.focus():
                    a0, b0, hle = ctx.intro(), ctx.intro(), ctx.intro()
                    u_v = AN._var("_u", R.Real, a0, b0)
                    s0 = ctx.subst(
                        R.ring_eq(ctx, R.sub(b0, b0), R.zero),
                        _use(
                            ctx,
                            AN.add_le_add,
                            (b0, a0, R.neg(b0), R.neg(b0)),
                            hle,
                            _law(ctx, R.le_refl, R.neg(b0)),
                        ),
                        (u_v, R.le(u_v, R.sub(a0, b0))),
                    )
                    ctx.exact(
                        ctx.subst(
                            R.ring_eq(
                                ctx, R.sub(a0, b0), R.add(R.mul(R.one, a0), R.mul(R.neg(R.one), b0))
                            ),
                            s0,
                            (u_v, R.le(R.zero, u_v)),
                        )
                    )
                ctx.exact(ctx.mp(ctx.spec(ctx.spec(alt_ge0, v_hi), v_lo), dec))
            sum_ge = _use(
                ctx,
                AN.add_le_add,
                (s2, S.partial_sum(st, em), R.zero, R.add(st(em), st(N.succ(em)))),
                ih,
                pair_nn,
            )
            ctx.exact(
                ctx.subst(
                    ctx.symm(
                        _law(
                            ctx,
                            R.add_assoc,
                            S.partial_sum(st, em),
                            EL._app(st, em),
                            EL._app(st, N.succ(em)),
                        )
                    ),
                    ctx.subst(
                        _law(ctx, R.add_zero, s2),
                        sum_ge,
                        (r, R.le(r, R.add(S.partial_sum(st, em), R.add(st(em), st(N.succ(em)))))),
                    ),
                    (r, R.le(s2, r)),
                )
            )

    # 4) Pass to subsequence limit: 0 < s2 <= sin(x0)
    grows = ctx.have(ForAll(m, NO.le(m, SS.even(N.succ(m)))))
    with ctx.focus():
        m0 = ctx.intro()
        ctx.exact(
            _use(
                ctx,
                NO.le_trans,
                (m0, N.succ(m0), SS.even(N.succ(m0))),
                _law(ctx, NO.le_succ, m0),
                _law(ctx, NO.le_add, N.succ(m0), N.succ(m0)),
            )
        )
    sub_tends = _use(
        ctx,
        S.tends_subsequence,
        (S.partials(st), E.sin(x0), Lam(m, SS.even(N.succ(m)))),
        grows,
        _law(ctx, E.sin, x0),
    )
    s2_le_sin = _use(
        ctx,
        tends_ge,
        (Lam(m, S.partial_sum(st, SS.even(N.succ(m)))), E.sin(x0), s2),
        sub_tends,
        sub_ge_s2,
    )
    ctx.exact(_use(ctx, AN.lt_of_lt_of_le, (R.zero, s2, E.sin(x0)), s2_pos, s2_le_sin))


# --- construction of half_pi, pi, and Euler's identity ----------------------------------


@pi_thy.theorem
def half_pi_exists() -> Prop:
    return Exists(
        x,
        And(
            And(R.lt(R.zero, x), R.le(x, two_r)),
            And(Eq(E.cos(x), R.zero), Eq(E.sin(x), R.one)),
        ),
    )


@pi_thy.proof(half_pi_exists)
def _prove_half_pi_exists(ctx: ProofContext) -> None:
    neg_cos = Lam(y, R.neg(E.cos(y)))
    cont_all = ctx.have(
        ForAll(x, (R.le(R.zero, x) & R.le(x, two_r)) >> AN.continuous_at(neg_cos, x))
    )
    with ctx.focus():
        x0 = ctx.intro()
        _ = ctx.intro()
        ctx.exact(
            _use(ctx, AN.continuous_neg, (Lam(y, E.cos(y)), x0), _law(ctx, cos_continuous, x0))
        )
    cont_on = _use(ctx, AN.continuous_on_of_at, (neg_cos, R.zero, two_r), cont_all)
    zero_le2 = _use(ctx, R.le_of_lt, (R.zero, two_r), _pos_real(ctx, 2))
    # -cos(0) = -1 <= 0
    neg_cos0_le0 = ctx.subst(
        ctx.symm(ctx.congr(ctx.thm(EL.cos_zero), (r, R.neg(r)))),
        ctx.subst(
            R.ring_eq(ctx, R.neg(R.zero), R.zero),
            _neg_le_neg(
                ctx, R.zero, R.one, _use(ctx, R.le_of_lt, (R.zero, R.one), _law(ctx, R.zero_lt_one))
            ),
            (r, R.le(R.neg(R.one), r)),
        ),
        (r, R.le(r, R.zero)),
    )
    # 0 <= -cos(2)
    zero_le_neg_cos2 = ctx.subst(
        R.ring_eq(ctx, R.neg(R.zero), R.zero),
        _neg_le_neg(
            ctx,
            E.cos(two_r),
            R.zero,
            _use(ctx, R.le_of_lt, (E.cos(two_r), R.zero), ctx.thm(cos_two_lt_zero)),
        ),
        (r, R.le(r, R.neg(E.cos(two_r)))),
    )
    c0, hc0 = ctx.obtain(
        _use(
            ctx,
            AN.intermediate_value,
            (neg_cos, R.zero, two_r, R.zero),
            zero_le2,
            cont_on,
            neg_cos0_le0,
            zero_le_neg_cos2,
        )
    )
    c_bounds, neg_cos_c = ctx.and_left(hc0), ctx.and_right(hc0)
    zero_le_c, c_le_2 = ctx.and_left(c_bounds), ctx.and_right(c_bounds)
    # -cos(c0) = 0 → cos(c0) = 0
    cos_c0 = chain(
        ctx,
        ctx.symm(_law(ctx, R.neg_neg, E.cos(c0))),
        ctx.congr(neg_cos_c, (r, R.neg(r))),
        R.ring_eq(ctx, R.neg(R.zero), R.zero),
    )
    # 0 < c0 (since if c0 = 0 then cos(0) = 0 contradicting cos(0) = 1)
    c0_pos = ctx.have(R.lt(R.zero, c0))
    with ctx.focus():
        h_lt, h_le = ctx.cases(_law(ctx, AN.lt_or_le, R.zero, c0))
        with ctx.focus():
            ctx.exact(h_lt)
        with ctx.focus():
            c_eq0 = _use(ctx, R.le_antisymm, (c0, R.zero), h_le, zero_le_c)
            zero_eq1 = chain(
                ctx,
                ctx.symm(cos_c0),
                ctx.congr(c_eq0, (r, E.cos(r))),
                ctx.thm(EL.cos_zero),
            )
            ctx.exact(ctx.absurd(ctx.mp(ctx.thm(R.zero_ne_one), zero_eq1), R.lt(R.zero, c0)))
    # sin(c0) > 0 and sin(c0)^2 = 1 → sin(c0) = 1
    sin_c_pos = _use(ctx, sin_pos_on_two, (c0,), c0_pos, c_le_2)
    sin_sq1 = ctx.have(Eq(R.mul(E.sin(c0), E.sin(c0)), R.one))
    with ctx.focus():
        cs = _law(ctx, EL.cos_sq_add_sin_sq, c0)
        cs0 = ctx.subst(cos_c0, cs, (r, Eq(R.add(R.mul(r, r), R.mul(E.sin(c0), E.sin(c0))), R.one)))
        ctx.exact(
            ctx.trans(
                R.ring_eq(
                    ctx,
                    R.mul(E.sin(c0), E.sin(c0)),
                    R.add(R.mul(R.zero, R.zero), R.mul(E.sin(c0), E.sin(c0))),
                ),
                cs0,
            )
        )
    # (sin(c0) - 1) * (sin(c0) + 1) = sin(c0)^2 - 1 = 0, and sin(c0) + 1 > 0 → sin(c0) = 1
    sp1 = R.add(E.sin(c0), R.one)
    sp1_pos = _use(ctx, AN.add_pos, (E.sin(c0), R.one), sin_c_pos, _law(ctx, R.zero_lt_one))
    sp1_inv = _use(ctx, R.mul_inv, (sp1,), AN.ne_of_pos(ctx, sp1, sp1_pos))
    prod_zero = chain(
        ctx,
        R.ring_eq(
            ctx, R.mul(R.sub(E.sin(c0), R.one), sp1), R.sub(R.mul(E.sin(c0), E.sin(c0)), R.one)
        ),
        ctx.congr(sin_sq1, (r, R.sub(r, R.one))),
        R.ring_eq(ctx, R.sub(R.one, R.one), R.zero),
    )
    sub_zero = chain(
        ctx,
        R.ring_eq(ctx, R.sub(E.sin(c0), R.one), R.mul(R.sub(E.sin(c0), R.one), R.one)),
        ctx.congr(ctx.symm(sp1_inv), (r, R.mul(R.sub(E.sin(c0), R.one), r))),
        R.ring_eq(
            ctx,
            R.mul(R.sub(E.sin(c0), R.one), R.mul(sp1, R.inv(sp1))),
            R.mul(R.mul(R.sub(E.sin(c0), R.one), sp1), R.inv(sp1)),
        ),
        ctx.congr(prod_zero, (r, R.mul(r, R.inv(sp1)))),
        R.ring_eq(ctx, R.mul(R.zero, R.inv(sp1)), R.zero),
    )
    sin_c1 = R.linear(ctx, E.sin(c0), R.one, [(sub_zero, R.one)])
    ctx.exists(c0)
    ctx.exact(ctx.and_intro(ctx.and_intro(c0_pos, c_le_2), ctx.and_intro(cos_c0, sin_c1)))


half_pi_spec = pi_thy.specify("half_pi", half_pi_exists)
_half_pi_term = half_pi_spec()
assert isinstance(_half_pi_term, Term)
half_pi: Term = _half_pi_term


@pi_thy.theorem
def pi_exists() -> Prop:
    return Exists(
        x,
        And(
            And(R.lt(R.zero, x), R.le(x, four_r)),
            And(Eq(E.cos(x), R.neg(R.one)), Eq(E.sin(x), R.zero)),
        ),
    )


@pi_thy.proof(pi_exists)
def _prove_pi_exists(ctx: ProofContext) -> None:
    hp = ctx.thm(half_pi_spec)
    bnds, vals = ctx.and_left(hp), ctx.and_right(hp)
    hp_pos, hp_le2 = ctx.and_left(bnds), ctx.and_right(bnds)
    cos_hp, sin_hp = ctx.and_left(vals), ctx.and_right(vals)
    p = R.add(half_pi, half_pi)
    p_pos = _use(ctx, AN.add_pos, (half_pi, half_pi), hp_pos, hp_pos)
    p_le4 = ctx.subst(
        R.ring_eq(ctx, R.add(two_r, two_r), four_r),
        _use(ctx, AN.add_le_add, (half_pi, two_r, half_pi, two_r), hp_le2, hp_le2),
        (r, R.le(p, r)),
    )
    cos_p = ctx.have(Eq(E.cos(p), R.neg(R.one)))
    with ctx.focus():
        ctx.rewrite(_law(ctx, EL.cos_two_mul, half_pi))
        ctx.rewrite(cos_hp)
        ctx.rewrite(sin_hp)
        ctx.ring()
    sin_p = ctx.have(Eq(E.sin(p), R.zero))
    with ctx.focus():
        ctx.rewrite(_law(ctx, EL.sin_two_mul, half_pi))
        ctx.rewrite(cos_hp)
        ctx.rewrite(sin_hp)
        ctx.ring()
    ctx.exists(p)
    ctx.exact(ctx.and_intro(ctx.and_intro(p_pos, p_le4), ctx.and_intro(cos_p, sin_p)))


pi_spec = pi_thy.specify("pi", pi_exists)
_pi_term = pi_spec()
assert isinstance(_pi_term, Term)
pi: Term = _pi_term


@pi_thy.theorem
def pi_pos() -> Prop:
    return R.lt(R.zero, pi)


@pi_thy.proof(pi_pos)
def _prove_pi_pos(ctx: ProofContext) -> None:
    ctx.exact(ctx.and_left(ctx.and_left(ctx.thm(pi_spec))))


@pi_thy.theorem
def pi_le_four() -> Prop:
    return R.le(pi, four_r)


@pi_thy.proof(pi_le_four)
def _prove_pi_le_four(ctx: ProofContext) -> None:
    ctx.exact(ctx.and_right(ctx.and_left(ctx.thm(pi_spec))))


@pi_thy.theorem
def cos_pi() -> Prop:
    return Eq(E.cos(pi), R.neg(R.one))


@pi_thy.proof(cos_pi)
def _prove_cos_pi(ctx: ProofContext) -> None:
    ctx.exact(ctx.and_left(ctx.and_right(ctx.thm(pi_spec))))


@pi_thy.theorem
def sin_pi() -> Prop:
    return Eq(E.sin(pi), R.zero)


@pi_thy.proof(sin_pi)
def _prove_sin_pi(ctx: ProofContext) -> None:
    ctx.exact(ctx.and_right(ctx.and_right(ctx.thm(pi_spec))))


@pi_thy.theorem
def euler_identity() -> Prop:
    """Euler's identity: exp(i·π) + 1 = 0."""
    return Eq(C.add(E.exp(C.mul(C.i, C.of_real(pi))), C.one), C.zero)


@pi_thy.proof(euler_identity)
def _prove_euler_identity(ctx: ProofContext) -> None:
    ctx.rewrite(_law(ctx, E.euler, pi))
    ctx.rewrite(ctx.thm(cos_pi))
    ctx.rewrite(ctx.thm(sin_pi))
    ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))
