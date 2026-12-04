"""Concrete 2x2 linear system over Q (`Rat`): determinant, invertibility, and unique solution (M21).

Solves A · x = b for A = [[2, 1], [1, 1]] and b = [3, 2]:
  - det(A) = 2·1 - 1·1 = 1 ≠ 0
  - A is invertible via `alg.matrix.det_ne_zero_iff_invertible`
  - x = [1, 1] is the unique solution on indices `< 2`

Run: uv run axw check examples/algebra/linear_system.py --policy extensional
"""

from axiomweave import Eq, ForAll, Lam, ProofContext, Prop, Term, Theory, Var
from axiomweave.lib.algebra import binomial as BN
from axiomweave.lib.algebra import instances as I
from axiomweave.lib.algebra import linalg as LA
from axiomweave.lib.algebra import matrix as MAT
from axiomweave.lib.algebra import poly as P
from axiomweave.lib.algebra import structures as ST
from axiomweave.lib.arithmetic import modular as M
from axiomweave.lib.arithmetic import order as NO
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.data import fin_bigop as FB
from axiomweave.lib.data.bigop import bigop_congr, bigop_cons, bigop_nil
from axiomweave.lib.data.list import append_cons, append_nil_left, cons, nil
from axiomweave.lib.numbers.rational import Rat

thy = Theory("examples.linear_system", imports=[MAT.matrix, I.instances])

RF = I.RAT.field
_ra, _rb = Var("ra", Rat), Var("rb", Rat)
RR = ST.CommRing(
    Rat,
    Lam([_ra, _rb], RF.add(_ra, _rb)),
    Lam([_ra, _rb], RF.mul(_ra, _rb)),
    RF.zero,
    RF.one,
    Lam(_ra, RF.neg(_ra)),
)
VRat = MAT.Vec(Rat)
MRat = MAT.Mat(Rat)

zero_n = N.zero
one_n = N.succ(zero_n)
two_n = N.succ(one_n)

two_q = RF.add(RF.one, RF.one)
three_q = RF.add(two_q, RF.one)


def _ite_q(cond: Term, t_branch: Term, e_branch: Term) -> Term:
    return P._ite_nat(Rat, cond, t_branch, e_branch)


def _mat2(a00: Term, a01: Term, a10: Term, a11: Term) -> Term:
    mi, mj = Var("_m2i", N.Nat), Var("_m2j", N.Nat)
    row0 = _ite_q(M.eqb(mj, zero_n), a00, a01)
    row1 = _ite_q(M.eqb(mj, zero_n), a10, a11)
    return Lam([mi, mj], _ite_q(M.eqb(mi, zero_n), row0, row1))


def _vec2(v0: Term, v1: Term) -> Term:
    vi = Var("_v2i", N.Nat)
    return Lam(vi, _ite_q(M.eqb(vi, zero_n), v0, v1))


# System A · x = b with A = [[2, 1], [1, 1]], b = [3, 2], solution x0 = [1, 1]
mat_A = _mat2(two_q, RF.one, RF.one, RF.one)
vec_b = _vec2(three_q, two_q)
vec_x0 = _vec2(RF.one, RF.one)


def _le_of_lt_succ(ctx: ProofContext, a_t: Term, b_t: Term, hlt: object) -> object:
    """From `lt(a, succ(b))`, derive `le(a, b)`."""
    h_le = ctx.have(NO.le(a_t, b_t))
    with ctx.focus():
        k_v, hk = ctx.obtain(hlt)
        ctx.exists(k_v)
        h_s = ctx.trans(ctx.symm(ctx.spec(ctx.thm(N.succ_add), a_t, k_v)), hk)
        ctx.exact(ctx.mp(ctx.spec(ctx.thm(N.succ_inj), N.add(a_t, k_v), b_t), h_s))
    return h_le


def _lt_two_cases(ctx: ProofContext, idx: Term, hlt: object) -> tuple[object, object]:
    """From `idx < 2`, produce `Or(idx = 0, idx = 1)`."""
    h_le1 = _le_of_lt_succ(ctx, idx, one_n, hlt)
    h_or = ctx.have(Eq(idx, zero_n) | Eq(idx, one_n))
    with ctx.focus():
        h1, h2 = ctx.cases(ctx.mp(ctx.spec(ctx.thm(NO.le_lt_or_eq), idx, one_n), h_le1))
        with ctx.focus():
            h_le0 = _le_of_lt_succ(ctx, idx, zero_n, h1)
            ctx.left()
            h_0le = ctx.have(NO.le(zero_n, idx))
            with ctx.focus():
                ctx.exists(idx)
                ctx.exact(ctx.spec(ctx.thm(N.zero_add), idx))
            ctx.exact(ctx.mp(ctx.mp(ctx.spec(ctx.thm(NO.le_antisymm), idx, zero_n), h_le0), h_0le))
        with ctx.focus():
            ctx.right()
            ctx.exact(h2)
    return ctx.cases(h_or)


def _eval_range_1(ctx: ProofContext) -> object:
    """Prove `range_list(1) = cons(0, nil)`."""
    h1 = ctx.have(Eq(FB.range_list(one_n), cons[N.Nat](zero_n, nil[N.Nat]())))
    with ctx.focus():
        ctx.rewrite(ctx.spec(ctx.thm(FB.range_succ), zero_n))
        ctx.rewrite(ctx.thm(FB.range_zero))
        ctx.rewrite(
            ctx.spec(
                ctx.thm(append_nil_left, sorts={"A": N.Nat}),
                cons[N.Nat](zero_n, nil[N.Nat]()),
            )
        )
        ctx.rfl()
    return h1


def _eval_range_2(ctx: ProofContext) -> object:
    """Prove `range_list(2) = cons(0, cons(1, nil))`."""
    h1 = _eval_range_1(ctx)
    h2 = ctx.have(Eq(FB.range_list(two_n), cons[N.Nat](zero_n, cons[N.Nat](one_n, nil[N.Nat]()))))
    with ctx.focus():
        ctx.rewrite(ctx.spec(ctx.thm(FB.range_succ), one_n))
        ctx.rewrite(h1)
        ctx.rewrite(
            ctx.spec(
                ctx.thm(append_cons, sorts={"A": N.Nat}),
                zero_n,
                nil[N.Nat](),
                cons[N.Nat](one_n, nil[N.Nat]()),
            )
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(append_nil_left, sorts={"A": N.Nat}),
                cons[N.Nat](one_n, nil[N.Nat]()),
            )
        )
        ctx.rfl()
    return h2


@thy.theorem
def q_vec_is_vector_space() -> Prop:
    """`Vec(Rat)` is a vector space over `Rat`."""
    u1, u2 = Var("_qvu1", VRat), Var("_qvu2", VRat)
    return LA.is_vector_space(
        *RF.ops,
        Lam([u1, u2], MAT.vec_add(RR.add, u1, u2)),
        MAT.vec_zero(RR.zero),
        Lam(u1, MAT.vec_neg(RR.neg, u1)),
        Lam([_ra, u1], MAT.vec_smul(RR.mul, _ra, u1)),
    )


@thy.proof(q_vec_is_vector_space)
def _prove_q_vec_is_vector_space(ctx: ProofContext) -> None:
    hf = ctx.thm(I.rat_field)
    hr = ctx.and_left(hf)
    ctx.split()
    with ctx.focus():
        ctx.exact(hf)
    with ctx.focus():
        ctx.exact(RR.use(ctx, MAT.vec_is_module, hr))


@thy.theorem
def q_mat_det_one() -> Prop:
    """`det(2, [[2, 1], [1, 1]]) = 1` over `Rat`."""
    return Eq(MAT.det(*RR.ops, two_n, mat_A), RF.one)


@thy.proof(q_mat_det_one)
def _prove_q_mat_det_one(ctx: ProofContext) -> None:
    hf = ctx.thm(I.rat_field)
    hr = ctx.and_left(hf)
    hr2 = _eval_range_2(ctx)
    hr1 = _eval_range_1(ctx)
    # Expand det(2, mat_A) via det_succ
    ctx.rewrite(RR.use(ctx, MAT.det_succ, hr, one_n, mat_A))
    ctx.rewrite(hr2)
    j_v = Var("j", N.Nat)
    outer_body = Lam(
        j_v,
        RR.mul(
            MAT.sign_pow(RR.mul, RR.one, RR.neg, j_v),
            RR.mul(
                mat_A(zero_n, j_v),
                MAT.det(*RR.ops, one_n, MAT.mat_minor(mat_A, zero_n, j_v)),
            ),
        ),
    )
    ctx.rewrite(
        ctx.spec(
            ctx.thm(bigop_cons, sorts={"A": N.Nat, "B": Rat}),
            RR.add,
            RR.zero,
            outer_body,
            zero_n,
            cons[N.Nat](one_n, nil[N.Nat]()),
        )
    )
    ctx.rewrite(
        ctx.spec(
            ctx.thm(bigop_cons, sorts={"A": N.Nat, "B": Rat}),
            RR.add,
            RR.zero,
            outer_body,
            one_n,
            nil[N.Nat](),
        )
    )
    ctx.rewrite(
        ctx.spec(
            ctx.thm(bigop_nil, sorts={"A": N.Nat, "B": Rat}),
            RR.add,
            RR.zero,
            outer_body,
        )
    )
    # Expand inner det(1, ...) via det_succ and det_zero
    for j_val in (zero_n, one_n):
        m_j = MAT.mat_minor(mat_A, zero_n, j_val)
        inner_body = Lam(
            j_v,
            RR.mul(
                MAT.sign_pow(RR.mul, RR.one, RR.neg, j_v),
                RR.mul(
                    m_j(zero_n, j_v),
                    MAT.det(*RR.ops, zero_n, MAT.mat_minor(m_j, zero_n, j_v)),
                ),
            ),
        )
        ctx.rewrite(RR.use(ctx, MAT.det_succ, hr, zero_n, m_j))
        ctx.rewrite(hr1)
        ctx.rewrite(
            ctx.spec(
                ctx.thm(bigop_cons, sorts={"A": N.Nat, "B": Rat}),
                RR.add,
                RR.zero,
                inner_body,
                zero_n,
                nil[N.Nat](),
            )
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(bigop_nil, sorts={"A": N.Nat, "B": Rat}),
                RR.add,
                RR.zero,
                inner_body,
            )
        )
        ctx.rewrite(RR.use(ctx, MAT.det_zero, hr, MAT.mat_minor(m_j, zero_n, zero_n)))
    # Simplify skip_idx, sign_pow, eqb, and ite_nat
    ctx.rewrite(ctx.spec(ctx.thm(MAT.skip_zero), zero_n))
    ctx.rewrite(
        ctx.mp(
            ctx.spec(ctx.thm(MAT.skip_lt), one_n, zero_n),
            ctx.spec(ctx.thm(NO.lt_succ), zero_n),
        )
    )
    ctx.rewrite(ctx.spec(ctx.thm(M.eqb_self), zero_n))
    h1_ne0 = ctx.spec(ctx.thm(N.succ_ne_zero), zero_n)
    ctx.rewrite(ctx.mp(ctx.spec(ctx.thm(M.eqb_of_ne), one_n, zero_n), h1_ne0))
    _im, _iih = Var("_im", N.Nat), Var("_iih", Rat)
    # Reduce inner then outer Nat.rec (two passes for nested row/col ite)
    for _ in range(2):
        ctx.rewrite(
            ctx.spec(
                ctx.thm(P._nat_rec_succ, sorts={"R": Rat}),
                RF.one,
                Lam([_im, _iih], two_q),
                zero_n,
            )
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(P._nat_rec_zero, sorts={"R": Rat}),
                RF.one,
                Lam([_im, _iih], two_q),
            )
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(P._nat_rec_succ, sorts={"R": Rat}),
                RF.one,
                Lam([_im, _iih], RF.one),
                zero_n,
            )
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(P._nat_rec_zero, sorts={"R": Rat}),
                RF.one,
                Lam([_im, _iih], RF.one),
            )
        )
    # Simplify sign_pow(0) = 1, sign_pow(1) = -1
    ctx.rewrite(
        ctx.spec(
            ctx.thm(BN.cpow_succ, sorts={"A": Rat}),
            RR.mul,
            RR.one,
            RR.neg(RR.one),
            zero_n,
        )
    )
    ctx.rewrite(
        ctx.spec(
            ctx.thm(BN.cpow_zero, sorts={"A": Rat}),
            RR.mul,
            RR.one,
            RR.neg(RR.one),
        )
    )
    # Finally: 1·(2·(1·(1·1)+0)) + (-1·1)·(1·(1·(1·1)+0)) + 0 = 1 by ring!
    ctx.ring(using=hr)


@thy.theorem
def q_mat_invertible() -> Prop:
    """`A = [[2, 1], [1, 1]]` is invertible over `Rat`."""
    return MAT.is_invertible(RR.add, RR.mul, RR.zero, RR.one, two_n, mat_A)


@thy.proof(q_mat_invertible)
def _prove_q_mat_invertible(ctx: ProofContext) -> None:
    hf = ctx.thm(I.rat_field)
    h1_ne0 = ctx.and_left(ctx.and_right(hf))
    hdet1 = ctx.thm(q_mat_det_one)
    hdet_ne0 = ctx.have(~Eq(MAT.det(*RR.ops, two_n, mat_A), RF.zero))
    with ctx.focus():
        hz = ctx.intro()
        ctx.exact(ctx.mp(h1_ne0, ctx.trans(ctx.symm(hz), hdet1)))
    hiff = RF.use(ctx, MAT.det_ne_zero_iff_invertible, hf, two_n, mat_A)
    ctx.exact(ctx.mp(ctx.and_left(hiff), hdet_ne0))


@thy.theorem
def q_linear_system_solution() -> Prop:
    """`x0 = [1, 1]` satisfies `A · x0 = [3, 2]` on indices `< 2`."""
    return MAT.vec_eq_on(
        two_n, MAT.mat_vec_mul(RR.add, RR.mul, RR.zero, two_n, mat_A, vec_x0), vec_b
    )


@thy.proof(q_linear_system_solution)
def _prove_q_linear_system_solution(ctx: ProofContext) -> None:
    hf = ctx.thm(I.rat_field)
    hr = ctx.and_left(hf)
    hr2 = _eval_range_2(ctx)
    i0 = ctx.intro("row_i")
    hi_lt = ctx.intro()
    h1_ne0 = ctx.spec(ctx.thm(N.succ_ne_zero), zero_n)
    _im, _iih = Var("_im", N.Nat), Var("_iih", Rat)
    heq0, heq1 = _lt_two_cases(ctx, i0, hi_lt)
    with ctx.focus():  # row 0: 2·1 + 1·1 = 3
        ctx.rewrite(heq0)
        ctx.rewrite(hr2)
        body0 = Lam(
            Var("_mk", N.Nat), RR.mul(mat_A(zero_n, Var("_mk", N.Nat)), vec_x0(Var("_mk", N.Nat)))
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(bigop_cons, sorts={"A": N.Nat, "B": Rat}),
                RR.add,
                RR.zero,
                body0,
                zero_n,
                cons[N.Nat](one_n, nil[N.Nat]()),
            )
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(bigop_cons, sorts={"A": N.Nat, "B": Rat}),
                RR.add,
                RR.zero,
                body0,
                one_n,
                nil[N.Nat](),
            )
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(bigop_nil, sorts={"A": N.Nat, "B": Rat}),
                RR.add,
                RR.zero,
                body0,
            )
        )
        ctx.rewrite(ctx.spec(ctx.thm(M.eqb_self), zero_n))
        ctx.rewrite(ctx.mp(ctx.spec(ctx.thm(M.eqb_of_ne), one_n, zero_n), h1_ne0))
        ctx.rewrite(
            ctx.spec(
                ctx.thm(P._nat_rec_succ, sorts={"R": Rat}), two_q, Lam([_im, _iih], three_q), zero_n
            )
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(P._nat_rec_succ, sorts={"R": Rat}), RF.one, Lam([_im, _iih], two_q), zero_n
            )
        )
        ctx.rewrite(
            ctx.spec(ctx.thm(P._nat_rec_zero, sorts={"R": Rat}), RF.one, Lam([_im, _iih], two_q))
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(P._nat_rec_succ, sorts={"R": Rat}), RF.one, Lam([_im, _iih], RF.one), zero_n
            )
        )
        ctx.rewrite(
            ctx.spec(ctx.thm(P._nat_rec_zero, sorts={"R": Rat}), RF.one, Lam([_im, _iih], RF.one))
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(P._nat_rec_succ, sorts={"R": Rat}), RF.one, Lam([_im, _iih], RF.one), zero_n
            )
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(P._nat_rec_succ, sorts={"R": Rat}), RF.one, Lam([_im, _iih], two_q), zero_n
            )
        )
        ctx.ring(using=hr)
    with ctx.focus():  # row 1: 1·1 + 1·1 = 2
        ctx.rewrite(heq1)
        ctx.rewrite(hr2)
        body1 = Lam(
            Var("_mk", N.Nat), RR.mul(mat_A(one_n, Var("_mk", N.Nat)), vec_x0(Var("_mk", N.Nat)))
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(bigop_cons, sorts={"A": N.Nat, "B": Rat}),
                RR.add,
                RR.zero,
                body1,
                zero_n,
                cons[N.Nat](one_n, nil[N.Nat]()),
            )
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(bigop_cons, sorts={"A": N.Nat, "B": Rat}),
                RR.add,
                RR.zero,
                body1,
                one_n,
                nil[N.Nat](),
            )
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(bigop_nil, sorts={"A": N.Nat, "B": Rat}),
                RR.add,
                RR.zero,
                body1,
            )
        )
        ctx.rewrite(ctx.spec(ctx.thm(M.eqb_self), zero_n))
        ctx.rewrite(ctx.mp(ctx.spec(ctx.thm(M.eqb_of_ne), one_n, zero_n), h1_ne0))
        ctx.rewrite(
            ctx.spec(ctx.thm(P._nat_rec_zero, sorts={"R": Rat}), two_q, Lam([_im, _iih], three_q))
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(P._nat_rec_succ, sorts={"R": Rat}), RF.one, Lam([_im, _iih], two_q), zero_n
            )
        )
        ctx.rewrite(
            ctx.spec(ctx.thm(P._nat_rec_zero, sorts={"R": Rat}), RF.one, Lam([_im, _iih], two_q))
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(P._nat_rec_succ, sorts={"R": Rat}), RF.one, Lam([_im, _iih], RF.one), zero_n
            )
        )
        ctx.rewrite(
            ctx.spec(ctx.thm(P._nat_rec_zero, sorts={"R": Rat}), RF.one, Lam([_im, _iih], RF.one))
        )
        ctx.rewrite(
            ctx.spec(ctx.thm(P._nat_rec_zero, sorts={"R": Rat}), RF.one, Lam([_im, _iih], two_q))
        )
        ctx.rewrite(
            ctx.spec(ctx.thm(P._nat_rec_zero, sorts={"R": Rat}), RF.one, Lam([_im, _iih], RF.one))
        )
        ctx.ring(using=hr)


@thy.theorem
def q_linear_system_unique() -> Prop:
    """Any vector `v` satisfying `A · v = b` on `< 2` agrees with `x0 = [1, 1]` on `< 2`."""
    v = Var("v", VRat)
    return ForAll(
        v,
        MAT.vec_eq_on(two_n, MAT.mat_vec_mul(RR.add, RR.mul, RR.zero, two_n, mat_A, v), vec_b)
        >> MAT.vec_eq_on(two_n, v, vec_x0),
    )


@thy.proof(q_linear_system_unique)
def _prove_q_linear_system_unique(ctx: ProofContext) -> None:
    hf = ctx.thm(I.rat_field)
    hr = ctx.and_left(hf)
    v0 = ctx.intro("sol_v")
    hv = ctx.intro()
    hsol = ctx.thm(q_linear_system_solution)
    # Unpack inverse B of A from q_mat_invertible
    mat_B, hB = ctx.obtain(ctx.thm(q_mat_invertible))
    hBA = ctx.and_right(hB)

    # Helper: for any vector w, mat_vec_mul(I, w)(i) = w(i) for i < 2
    def _id_vec_at(w_t: Term, idx: Term, hlt: object) -> object:
        # Show mat_vec_mul(mat_mul(B, A), w)(idx) = w(idx) via hBA and mat_vec_mul(I, w)(idx) = w(idx)
        h_id = ctx.have(
            Eq(
                MAT.mat_vec_mul(
                    RR.add,
                    RR.mul,
                    RR.zero,
                    two_n,
                    MAT.mat_mul(RR.add, RR.mul, RR.zero, two_n, mat_B, mat_A),
                    w_t,
                )(idx),
                w_t(idx),
            )
        )
        with ctx.focus():
            # Replace mat_mul(B, A)(idx, k) with mat_id(idx, k) using bigop_congr
            h_congr = ctx.have(
                Eq(
                    MAT.mat_vec_mul(
                        RR.add,
                        RR.mul,
                        RR.zero,
                        two_n,
                        MAT.mat_mul(RR.add, RR.mul, RR.zero, two_n, mat_B, mat_A),
                        w_t,
                    )(idx),
                    MAT.mat_vec_mul(
                        RR.add, RR.mul, RR.zero, two_n, MAT.mat_id(RR.zero, RR.one), w_t
                    )(idx),
                )
            )
            with ctx.focus():
                ctx.apply(
                    ctx.spec(
                        ctx.thm(bigop_congr, sorts={"A": N.Nat, "B": Rat}),
                        RR.add,
                        RR.zero,
                        Lam(
                            Var("_mk", N.Nat),
                            RR.mul(
                                MAT.mat_mul(RR.add, RR.mul, RR.zero, two_n, mat_B, mat_A)(
                                    idx, Var("_mk", N.Nat)
                                ),
                                w_t(Var("_mk", N.Nat)),
                            ),
                        ),
                        Lam(
                            Var("_mk", N.Nat),
                            RR.mul(
                                MAT.mat_id(RR.zero, RR.one)(idx, Var("_mk", N.Nat)),
                                w_t(Var("_mk", N.Nat)),
                            ),
                        ),
                        FB.range_list(two_n),
                    )
                )
                k0 = ctx.intro()
                hk_mem = ctx.intro()
                hk_lt = ctx.mp(ctx.and_left(ctx.spec(ctx.thm(FB.mem_range_iff), two_n, k0)), hk_mem)
                ctx.rewrite(ctx.mp(ctx.mp(ctx.spec(hBA, idx, k0), hlt), hk_lt))
                ctx.rfl()
            ctx.rewrite(h_congr)
            # Evaluate mat_vec_mul(I, w)(idx) = w(idx) by case split on idx < 2
            hr2 = _eval_range_2(ctx)
            h1_ne0 = ctx.spec(ctx.thm(N.succ_ne_zero), zero_n)
            h0_ne1 = ctx.have(~Eq(zero_n, one_n))
            with ctx.focus():
                he = ctx.intro()
                ctx.exact(ctx.mp(h1_ne0, ctx.symm(he)))
            _im, _iih = Var("_im", N.Nat), Var("_iih", Rat)
            heq0, heq1 = _lt_two_cases(ctx, idx, hlt)
            with ctx.focus():
                ctx.rewrite(heq0)
                ctx.rewrite(hr2)
                b_id0 = Lam(
                    Var("_mk", N.Nat),
                    RR.mul(
                        MAT.mat_id(RR.zero, RR.one)(zero_n, Var("_mk", N.Nat)),
                        w_t(Var("_mk", N.Nat)),
                    ),
                )
                ctx.rewrite(
                    ctx.spec(
                        ctx.thm(bigop_cons, sorts={"A": N.Nat, "B": Rat}),
                        RR.add,
                        RR.zero,
                        b_id0,
                        zero_n,
                        cons[N.Nat](one_n, nil[N.Nat]()),
                    )
                )
                ctx.rewrite(
                    ctx.spec(
                        ctx.thm(bigop_cons, sorts={"A": N.Nat, "B": Rat}),
                        RR.add,
                        RR.zero,
                        b_id0,
                        one_n,
                        nil[N.Nat](),
                    )
                )
                ctx.rewrite(
                    ctx.spec(
                        ctx.thm(bigop_nil, sorts={"A": N.Nat, "B": Rat}), RR.add, RR.zero, b_id0
                    )
                )
                ctx.rewrite(ctx.spec(ctx.thm(M.eqb_self), zero_n))
                ctx.rewrite(ctx.mp(ctx.spec(ctx.thm(M.eqb_of_ne), zero_n, one_n), h0_ne1))
                ctx.rewrite(
                    ctx.spec(
                        ctx.thm(P._nat_rec_succ, sorts={"R": Rat}),
                        RF.zero,
                        Lam([_im, _iih], RF.one),
                        zero_n,
                    )
                )
                ctx.rewrite(
                    ctx.spec(
                        ctx.thm(P._nat_rec_zero, sorts={"R": Rat}),
                        RF.zero,
                        Lam([_im, _iih], RF.one),
                    )
                )
                ctx.ring(using=hr)
            with ctx.focus():
                ctx.rewrite(heq1)
                ctx.rewrite(hr2)
                b_id1 = Lam(
                    Var("_mk", N.Nat),
                    RR.mul(
                        MAT.mat_id(RR.zero, RR.one)(one_n, Var("_mk", N.Nat)),
                        w_t(Var("_mk", N.Nat)),
                    ),
                )
                ctx.rewrite(
                    ctx.spec(
                        ctx.thm(bigop_cons, sorts={"A": N.Nat, "B": Rat}),
                        RR.add,
                        RR.zero,
                        b_id1,
                        zero_n,
                        cons[N.Nat](one_n, nil[N.Nat]()),
                    )
                )
                ctx.rewrite(
                    ctx.spec(
                        ctx.thm(bigop_cons, sorts={"A": N.Nat, "B": Rat}),
                        RR.add,
                        RR.zero,
                        b_id1,
                        one_n,
                        nil[N.Nat](),
                    )
                )
                ctx.rewrite(
                    ctx.spec(
                        ctx.thm(bigop_nil, sorts={"A": N.Nat, "B": Rat}), RR.add, RR.zero, b_id1
                    )
                )
                ctx.rewrite(ctx.spec(ctx.thm(M.eqb_self), one_n))
                ctx.rewrite(ctx.mp(ctx.spec(ctx.thm(M.eqb_of_ne), one_n, zero_n), h1_ne0))
                ctx.rewrite(
                    ctx.spec(
                        ctx.thm(P._nat_rec_succ, sorts={"R": Rat}),
                        RF.zero,
                        Lam([_im, _iih], RF.one),
                        zero_n,
                    )
                )
                ctx.rewrite(
                    ctx.spec(
                        ctx.thm(P._nat_rec_zero, sorts={"R": Rat}),
                        RF.zero,
                        Lam([_im, _iih], RF.one),
                    )
                )
                ctx.ring(using=hr)
        return h_id

    i0 = ctx.intro("row_i")
    hi_lt = ctx.intro()
    hcomp_v = ctx.congr(
        RR.use(ctx, MAT.mat_vec_mul_comp, hr, two_n, mat_B, mat_A, v0),
        (Var("_f", VRat), Var("_f", VRat)(i0)),
    )
    hcomp_x0 = ctx.congr(
        RR.use(ctx, MAT.mat_vec_mul_comp, hr, two_n, mat_B, mat_A, vec_x0),
        (Var("_f", VRat), Var("_f", VRat)(i0)),
    )
    # mat_vec_mul(B, mat_vec_mul(A, v0))(i0) = mat_vec_mul(B, mat_vec_mul(A, vec_x0))(i0)
    hB_eq = ctx.have(
        Eq(
            MAT.mat_vec_mul(
                RR.add,
                RR.mul,
                RR.zero,
                two_n,
                mat_B,
                MAT.mat_vec_mul(RR.add, RR.mul, RR.zero, two_n, mat_A, v0),
            )(i0),
            MAT.mat_vec_mul(
                RR.add,
                RR.mul,
                RR.zero,
                two_n,
                mat_B,
                MAT.mat_vec_mul(RR.add, RR.mul, RR.zero, two_n, mat_A, vec_x0),
            )(i0),
        )
    )
    with ctx.focus():
        ctx.apply(
            ctx.spec(
                ctx.thm(bigop_congr, sorts={"A": N.Nat, "B": Rat}),
                RR.add,
                RR.zero,
                Lam(
                    Var("_mk", N.Nat),
                    RR.mul(
                        mat_B(i0, Var("_mk", N.Nat)),
                        MAT.mat_vec_mul(RR.add, RR.mul, RR.zero, two_n, mat_A, v0)(
                            Var("_mk", N.Nat)
                        ),
                    ),
                ),
                Lam(
                    Var("_mk", N.Nat),
                    RR.mul(
                        mat_B(i0, Var("_mk", N.Nat)),
                        MAT.mat_vec_mul(RR.add, RR.mul, RR.zero, two_n, mat_A, vec_x0)(
                            Var("_mk", N.Nat)
                        ),
                    ),
                ),
                FB.range_list(two_n),
            )
        )
        k0 = ctx.intro()
        hk_mem = ctx.intro()
        hk_lt = ctx.mp(ctx.and_left(ctx.spec(ctx.thm(FB.mem_range_iff), two_n, k0)), hk_mem)
        ctx.rewrite(
            ctx.trans(ctx.mp(ctx.spec(hv, k0), hk_lt), ctx.symm(ctx.mp(ctx.spec(hsol, k0), hk_lt)))
        )
        ctx.rfl()
    # Combine: v0(i0) = ((B·A)·v0)(i0) = (B·(A·v0))(i0) = (B·(A·x0))(i0) = ((B·A)·x0)(i0) = x0(i0)
    ctx.exact(
        ctx.trans(
            ctx.symm(_id_vec_at(v0, i0, hi_lt)),
            ctx.trans(
                hcomp_v,
                ctx.trans(hB_eq, ctx.trans(ctx.symm(hcomp_x0), _id_vec_at(vec_x0, i0, hi_lt))),
            ),
        )
    )
