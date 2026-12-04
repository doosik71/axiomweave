"""Matrices, linear-map correspondence, determinants, adjugate, and invertibility (`alg.matrix`, M21).

Represents finite-indexed vectors as `Vec(A) := Fun(Nat, A)` and matrices as
`Mat(A) := Fun(Nat, Fun(Nat, A))` with explicit dimension parameters over `range_list`.

Provides:
- Matrix algebra (`mat_mul_assoc`, `mat_mul_id_left`, `mat_mul_id_right`,
  `mat_mul_add_left`, `mat_mul_add_right`, `mat_transpose_mul`) and vector-module /
  linear-map correspondence (`vec_is_module`, `mat_vec_mul_is_linear`, `mat_vec_mul_comp`).
- Recursive Laplace-expansion determinant `det(n, M)` with `det_congr`, `det_id`,
  `det_row_linear`, `det_alt`, `det_swap_rows`, alternating multilinear uniqueness
  (`alt_multilin_unique`), and determinant multiplicativity (`det_mul`).
- Cofactors, adjugate matrix `adjugate(n, M)`, Cramer's identity (`mat_mul_adjugate`),
  and the determinant-invertibility equivalence over a field (`det_ne_zero_iff_invertible`).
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
from axiomweave.lib.algebra import linalg as LA
from axiomweave.lib.algebra import poly as P
from axiomweave.lib.algebra import poly_field as PF
from axiomweave.lib.algebra import ring as RG
from axiomweave.lib.algebra.structures import CommRing, Field
from axiomweave.lib.arithmetic import modular as M
from axiomweave.lib.arithmetic import order as NO
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.data.bigop import bigop, bigop_congr, bigop_op
from axiomweave.lib.data.fin_bigop import (
    bigop_range_succ,
    bigop_range_succ_shift,
    bigop_range_zero,
    bigop_swap,
    mem_range_iff,
    range_list,
)
from axiomweave.lib.hol.hol import funext
from axiomweave.lib.logic.classical import P as EM_P
from axiomweave.lib.logic.classical import em
from axiomweave.lib.numbers.quotient import chain

matrix = Theory("alg.matrix", imports=[LA.linalg])

A = SortParam("A")
Nat = N.Nat
one_n = N.succ(N.zero)


def Vec(carrier: Sort) -> Sort:
    """Finite-indexed vector sort `Nat → carrier`."""
    return Fun(Nat, carrier)


def Mat(carrier: Sort) -> Sort:
    """Finite-indexed matrix sort `Nat → Nat → carrier`."""
    return Fun(Nat, Fun(Nat, carrier))


VA = Vec(A)
MA = Mat(A)
R = CommRing.over(A)
F = Field.over(A)

a, b, c = (Var(name, A) for name in ("a", "b", "c"))
u, v = (Var(name, VA) for name in ("u", "v"))
M1, M2, M3 = (Var(name, MA) for name in ("M1", "M2", "M3"))
i, j, k, m, n, r, r1, r2, s_n = (
    Var(name, Nat) for name in ("i", "j", "k", "m", "n", "r", "r1", "r2", "s_n")
)

_nat_rec, _nat_rec_zero, _nat_rec_succ = make_nat_rec(Nat, N.zero, N.succ)


def _rops(r: CommRing | Field) -> tuple[Term, Term, Term, Term, Term]:
    return (r.add, r.mul, r.zero, r.one, r.neg)


def _app(fn: Term, arg: Term) -> Term:
    res = fn(arg)
    assert isinstance(res, Term)
    return res


def _app2(fn: Term, arg1: Term, arg2: Term) -> Term:
    res = fn(arg1, arg2)
    assert isinstance(res, Term)
    return res


def _ne(x_t: Term, y_t: Term) -> Prop:
    return Not(Eq(x_t, y_t))


def _spec(
    ctx: ProofContext, decl: object, *terms: Term, sorts: dict[str, Sort] | None = None
) -> Fact:
    thm = ctx.thm(decl, sorts=sorts) if sorts is not None else ctx.thm(decl)
    return ctx.spec(thm, *terms) if terms else thm


# --- vector & matrix definitions -------------------------------------------------------


def vec_zero(zero_t: Term) -> Term:
    return Lam(Var("_vi", Nat), zero_t)


def vec_add(add_t: Term, u_t: Term, v_t: Term) -> Term:
    vi = Var("_vi", Nat)
    return Lam(vi, _app2(add_t, _app(u_t, vi), _app(v_t, vi)))


def vec_neg(neg_t: Term, u_t: Term) -> Term:
    vi = Var("_vi", Nat)
    return Lam(vi, _app(neg_t, _app(u_t, vi)))


def vec_smul(mul_t: Term, c_t: Term, u_t: Term) -> Term:
    vi = Var("_vi", Nat)
    return Lam(vi, _app2(mul_t, c_t, _app(u_t, vi)))


def mat_zero(zero_t: Term) -> Term:
    mi, mj = Var("_mi", Nat), Var("_mj", Nat)
    return Lam([mi, mj], zero_t)


def mat_id(zero_t: Term, one_t: Term) -> Term:
    carrier = zero_t.sort
    mi, mj = Var("_mi", Nat), Var("_mj", Nat)
    return Lam([mi, mj], P._ite_nat(carrier, M.eqb(mi, mj), one_t, zero_t))


def mat_add(add_t: Term, m1: Term, m2: Term) -> Term:
    mi, mj = Var("_mi", Nat), Var("_mj", Nat)
    return Lam([mi, mj], _app2(add_t, _app(_app(m1, mi), mj), _app(_app(m2, mi), mj)))


def mat_neg(neg_t: Term, m1: Term) -> Term:
    mi, mj = Var("_mi", Nat), Var("_mj", Nat)
    return Lam([mi, mj], _app(neg_t, _app(_app(m1, mi), mj)))


def mat_smul(mul_t: Term, c_t: Term, m1: Term) -> Term:
    mi, mj = Var("_mi", Nat), Var("_mj", Nat)
    return Lam([mi, mj], _app2(mul_t, c_t, _app(_app(m1, mi), mj)))


def mat_transpose(m1: Term) -> Term:
    mi, mj = Var("_mi", Nat), Var("_mj", Nat)
    return Lam([mi, mj], _app(_app(m1, mj), mi))


def mat_mul(add_t: Term, mul_t: Term, zero_t: Term, n_t: Term, m1: Term, m2: Term) -> Term:
    """Matrix product `(M1 · M2)(i)(k) = Σ_{j ∈ range(n)} M1(i)(j) · M2(j)(k)`."""
    carrier = zero_t.sort
    mi, mk, mj = Var("_mi", Nat), Var("_mk", Nat), Var("_mj", Nat)
    body = Lam(mj, _app2(mul_t, _app(_app(m1, mi), mj), _app(_app(m2, mj), mk)))
    return Lam([mi, mk], bigop[Nat, carrier](add_t, zero_t, body, range_list(n_t)))


def mat_vec_mul(add_t: Term, mul_t: Term, zero_t: Term, n_t: Term, m1: Term, v_t: Term) -> Term:
    """Matrix-vector product `(M1 · v)(i) = Σ_{j ∈ range(n)} M1(i)(j) · v(j)`."""
    carrier = zero_t.sort
    mi, mj = Var("_mi", Nat), Var("_mj", Nat)
    body = Lam(mj, _app2(mul_t, _app(_app(m1, mi), mj), _app(v_t, mj)))
    return Lam(mi, bigop[Nat, carrier](add_t, zero_t, body, range_list(n_t)))


def mat_eq_on(m_t: Term, n_t: Term, m1: Term, m2: Term) -> Prop:
    """Equality on the `m × n` top-left submatrix."""
    mi, mj = Var("_ei", Nat), Var("_ej", Nat)
    return ForAll(
        [mi, mj],
        NO.lt(mi, m_t) >> (NO.lt(mj, n_t) >> Eq(_app(_app(m1, mi), mj), _app(_app(m2, mi), mj))),
    )


def vec_eq_on(n_t: Term, u_t: Term, v_t: Term) -> Prop:
    """Equality on indices `i < n`."""
    vi = Var("_evi", Nat)
    return ForAll(vi, NO.lt(vi, n_t) >> Eq(_app(u_t, vi), _app(v_t, vi)))


def is_invertible(add_t: Term, mul_t: Term, zero_t: Term, one_t: Term, n_t: Term, m1: Term) -> Prop:
    """`M1` has a two-sided `n × n` inverse on `mat_eq_on(n, n, ...)`."""
    carrier = zero_t.sort
    inv_m = Var("_inv_m", Mat(carrier))
    id_m = mat_id(zero_t, one_t)
    return Exists(
        inv_m,
        And(
            mat_eq_on(n_t, n_t, mat_mul(add_t, mul_t, zero_t, n_t, m1, inv_m), id_m),
            mat_eq_on(n_t, n_t, mat_mul(add_t, mul_t, zero_t, n_t, inv_m, m1), id_m),
        ),
    )


def _funext_mat(ctx: ProofContext, carrier: Sort, m1: Term, m2: Term) -> tuple[Term, Term]:
    """Apply `funext` twice to a goal `Eq(m1, m2)` on `Mat(carrier)`."""
    ctx.apply(_spec(ctx, funext, m1, m2, sorts={"A": Nat, "B": Vec(carrier)}))
    i0 = ctx.intro()
    ctx.apply(_spec(ctx, funext, _app(m1, i0), _app(m2, i0), sorts={"A": Nat, "B": carrier}))
    j0 = ctx.intro()
    return i0, j0


def _funext_vec(ctx: ProofContext, carrier: Sort, v1: Term, v2: Term) -> Term:
    ctx.apply(_spec(ctx, funext, v1, v2, sorts={"A": Nat, "B": carrier}))
    return ctx.intro()


# --- Part 1: matrix algebra & linear map correspondence --------------------------------


@matrix.theorem
def vec_is_module() -> Prop:
    """`Vec(A)` with pointwise `(vec_add, vec_zero, vec_neg, vec_smul)` is a module over `R`."""
    u1, u2 = Var("_vu1", VA), Var("_vu2", VA)
    return R.forall(
        LA.is_module(
            *_rops(R),
            Lam([u1, u2], vec_add(R.add, u1, u2)),
            vec_zero(R.zero),
            Lam(u1, vec_neg(R.neg, u1)),
            Lam([a, u1], vec_smul(R.mul, a, u1)),
        )
    )


@matrix.proof(vec_is_module)
def _prove_vec_is_module(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.exact(hr)
        with ctx.focus():  # comm group on Vec(A)
            ctx.split()
            with ctx.focus():
                ctx.split()
                with ctx.focus():
                    ctx.split()
                    with ctx.focus():
                        ctx.split()
                        with ctx.focus():
                            ctx.split()
                            with ctx.focus():
                                x1, x2, x3 = ctx.intro(), ctx.intro(), ctx.intro()
                                _funext_vec(
                                    ctx,
                                    A,
                                    vec_add(s.add, vec_add(s.add, x1, x2), x3),
                                    vec_add(s.add, x1, vec_add(s.add, x2, x3)),
                                )
                                ctx.ring(using=hr)
                            with ctx.focus():
                                x1 = ctx.intro()
                                _funext_vec(ctx, A, vec_add(s.add, vec_zero(s.zero), x1), x1)
                                ctx.ring(using=hr)
                        with ctx.focus():
                            x1 = ctx.intro()
                            _funext_vec(ctx, A, vec_add(s.add, x1, vec_zero(s.zero)), x1)
                            ctx.ring(using=hr)
                    with ctx.focus():
                        x1 = ctx.intro()
                        _funext_vec(
                            ctx, A, vec_add(s.add, vec_neg(s.neg, x1), x1), vec_zero(s.zero)
                        )
                        ctx.ring(using=hr)
                with ctx.focus():
                    x1 = ctx.intro()
                    _funext_vec(ctx, A, vec_add(s.add, x1, vec_neg(s.neg, x1)), vec_zero(s.zero))
                    ctx.ring(using=hr)
            with ctx.focus():
                x1, x2 = ctx.intro(), ctx.intro()
                _funext_vec(ctx, A, vec_add(s.add, x1, x2), vec_add(s.add, x2, x1))
                ctx.ring(using=hr)
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.split()
            with ctx.focus():
                r0, x1, x2 = ctx.intro(), ctx.intro(), ctx.intro()
                _funext_vec(
                    ctx,
                    A,
                    vec_smul(s.mul, r0, vec_add(s.add, x1, x2)),
                    vec_add(s.add, vec_smul(s.mul, r0, x1), vec_smul(s.mul, r0, x2)),
                )
                ctx.ring(using=hr)
            with ctx.focus():
                r0, s0, x1 = ctx.intro(), ctx.intro(), ctx.intro()
                _funext_vec(
                    ctx,
                    A,
                    vec_smul(s.mul, s.add(r0, s0), x1),
                    vec_add(s.add, vec_smul(s.mul, r0, x1), vec_smul(s.mul, s0, x1)),
                )
                ctx.ring(using=hr)
        with ctx.focus():
            ctx.split()
            with ctx.focus():
                r0, s0, x1 = ctx.intro(), ctx.intro(), ctx.intro()
                _funext_vec(
                    ctx,
                    A,
                    vec_smul(s.mul, s.mul(r0, s0), x1),
                    vec_smul(s.mul, r0, vec_smul(s.mul, s0, x1)),
                )
                ctx.ring(using=hr)
            with ctx.focus():
                x1 = ctx.intro()
                _funext_vec(ctx, A, vec_smul(s.mul, s.one, x1), x1)
                ctx.ring(using=hr)


@matrix.theorem
def mat_mul_assoc() -> Prop:
    """Associativity of matrix multiplication: `(M1 · M2) · M3 = M1 · (M2 · M3)`."""
    return R.forall(
        ForAll(
            [n, M1, M2, M3],
            Eq(
                mat_mul(R.add, R.mul, R.zero, n, mat_mul(R.add, R.mul, R.zero, n, M1, M2), M3),
                mat_mul(R.add, R.mul, R.zero, n, M1, mat_mul(R.add, R.mul, R.zero, n, M2, M3)),
            ),
        )
    )


@matrix.proof(mat_mul_assoc)
def _prove_mat_mul_assoc(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    n0, a_m, b_m, c_m = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    lhs = mat_mul(s.add, s.mul, s.zero, n0, mat_mul(s.add, s.mul, s.zero, n0, a_m, b_m), c_m)
    rhs = mat_mul(s.add, s.mul, s.zero, n0, a_m, mat_mul(s.add, s.mul, s.zero, n0, b_m, c_m))
    i0, l0 = _funext_mat(ctx, A, lhs, rhs)
    hcm = P._add_cm(ctx, hr)
    hcs = P._comm_semiring_of(ctx, s, hr)
    rn = range_list(n0)
    # G(k, j) = (A(i0, j) · B(j, k)) · C(k, l0)
    g_kj = Lam(
        [k, j], s.mul(s.mul(_app(_app(a_m, i0), j), _app(_app(b_m, j), k)), _app(_app(c_m, k), l0))
    )
    dbl_kj = bigop[Nat, A](
        s.add, s.zero, Lam(k, bigop[Nat, A](s.add, s.zero, Lam(j, _app2(g_kj, k, j)), rn)), rn
    )
    dbl_jk = bigop[Nat, A](
        s.add, s.zero, Lam(j, bigop[Nat, A](s.add, s.zero, Lam(k, _app2(g_kj, k, j)), rn)), rn
    )
    h1 = ctx.have(Eq(_app(_app(lhs, i0), l0), dbl_kj))
    with ctx.focus():
        f_l = Lam(
            k,
            s.mul(
                bigop[Nat, A](
                    s.add, s.zero, Lam(j, s.mul(_app(_app(a_m, i0), j), _app(_app(b_m, j), k))), rn
                ),
                _app(_app(c_m, k), l0),
            ),
        )
        ctx.apply(
            _spec(
                ctx,
                bigop_congr,
                s.add,
                s.zero,
                f_l,
                Lam(k, bigop[Nat, A](s.add, s.zero, Lam(j, _app2(g_kj, k, j)), rn)),
                rn,
                sorts={"A": Nat, "B": A},
            )
        )
        k0 = ctx.intro()
        ctx.intro()
        ck = _app(_app(c_m, k0), l0)
        ab_f = Lam(j, s.mul(_app(_app(a_m, i0), j), _app(_app(b_m, j), k0)))
        ctx.rewrite(
            ctx.ring_eq(
                s.mul(bigop[Nat, A](s.add, s.zero, ab_f, rn), ck),
                s.mul(ck, bigop[Nat, A](s.add, s.zero, ab_f, rn)),
                using=hr,
            )
        )
        ctx.rewrite(
            ctx.spec(
                ctx.mp(_spec(ctx, BN.bigop_mul_left, *s.ops[:4], sorts={"A": A}), hcs), ck, ab_f, rn
            )
        )
        ctx.apply(
            _spec(
                ctx,
                bigop_congr,
                s.add,
                s.zero,
                Lam(j, s.mul(ck, _app(ab_f, j))),
                Lam(j, _app2(g_kj, k0, j)),
                rn,
                sorts={"A": Nat, "B": A},
            )
        )
        ctx.intro()
        ctx.intro()
        ctx.ring(using=hr)
    hswap = ctx.spec(
        ctx.mp(_spec(ctx, bigop_swap, s.add, s.zero, sorts={"A": Nat, "B": Nat, "C": A}), hcm),
        g_kj,
        rn,
        rn,
    )
    h2 = ctx.have(Eq(dbl_jk, _app(_app(rhs, i0), l0)))
    with ctx.focus():
        f_r = Lam(
            j,
            s.mul(
                _app(_app(a_m, i0), j),
                bigop[Nat, A](
                    s.add, s.zero, Lam(k, s.mul(_app(_app(b_m, j), k), _app(_app(c_m, k), l0))), rn
                ),
            ),
        )
        ctx.apply(
            _spec(
                ctx,
                bigop_congr,
                s.add,
                s.zero,
                Lam(j, bigop[Nat, A](s.add, s.zero, Lam(k, _app2(g_kj, k, j)), rn)),
                f_r,
                rn,
                sorts={"A": Nat, "B": A},
            )
        )
        j0 = ctx.intro()
        ctx.intro()
        aj = _app(_app(a_m, i0), j0)
        bc_f = Lam(k, s.mul(_app(_app(b_m, j0), k), _app(_app(c_m, k), l0)))
        ctx.rewrite(
            ctx.spec(
                ctx.mp(_spec(ctx, BN.bigop_mul_left, *s.ops[:4], sorts={"A": A}), hcs), aj, bc_f, rn
            )
        )
        ctx.apply(
            _spec(
                ctx,
                bigop_congr,
                s.add,
                s.zero,
                Lam(k, _app2(g_kj, k, j0)),
                Lam(k, s.mul(aj, _app(bc_f, k))),
                rn,
                sorts={"A": Nat, "B": A},
            )
        )
        ctx.intro()
        ctx.intro()
        ctx.ring(using=hr)
    ctx.exact(chain(ctx, h1, hswap, h2))


@matrix.theorem
def mat_mul_id_left() -> Prop:
    """`mat_eq_on(n, n, I · M, M)`."""
    return R.forall(
        ForAll(
            [n, M1],
            mat_eq_on(n, n, mat_mul(R.add, R.mul, R.zero, n, mat_id(R.zero, R.one), M1), M1),
        )
    )


@matrix.proof(mat_mul_id_left)
def _prove_mat_mul_id_left(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    n0, m0 = ctx.intro(), ctx.intro()
    i0, k0 = ctx.intro("row_i"), ctx.intro("col_k")
    hi_lt, _hk_lt = ctx.intro(), ctx.intro()
    hcm = P._add_cm(ctx, hr)
    f0 = Lam(j, s.mul(P._ite_nat(A, M.eqb(i0, j), s.one, s.zero), _app(_app(m0, j), k0)))
    hsingle = ctx.have(Eq(bigop[Nat, A](s.add, s.zero, f0, range_list(n0)), _app(f0, i0)))
    with ctx.focus():
        ctx.apply(
            ctx.mp(
                ctx.spec(
                    ctx.mp(_spec(ctx, PF.bigop_range_single, s.add, s.zero, sorts={"A": A}), hcm),
                    i0,
                    n0,
                    f0,
                ),
                hi_lt,
            )
        )
        j0 = ctx.intro()
        ctx.intro()
        hj_ne = ctx.intro()
        hi_ne = ctx.have(_ne(i0, j0))
        with ctx.focus():
            he = ctx.intro()
            ctx.exact(ctx.mp(hj_ne, ctx.symm(he)))
        heqb = ctx.mp(_spec(ctx, M.eqb_of_ne, i0, j0), hi_ne)
        _m, _ih = Var("_im", Nat), Var("_iih", A)
        ctx.rewrite(
            ctx.trans(
                ctx.congr(heqb, (Var("_x", Nat), P._ite_nat(A, Var("_x", Nat), s.one, s.zero))),
                _spec(ctx, _nat_rec_zero, s.zero, Lam([_m, _ih], s.one), sorts={"R": A}),
            )
        )
        ctx.ring(using=hr)
    ctx.rewrite(hsingle)
    heqb = ctx.mp(_spec(ctx, M.eqb_of_eq, i0, i0), ctx.refl(i0))
    _m, _ih = Var("_im", Nat), Var("_iih", A)
    ctx.rewrite(
        ctx.trans(
            ctx.congr(heqb, (Var("_x", Nat), P._ite_nat(A, Var("_x", Nat), s.one, s.zero))),
            _spec(ctx, _nat_rec_succ, s.zero, Lam([_m, _ih], s.one), N.zero, sorts={"R": A}),
        )
    )
    ctx.ring(using=hr)


@matrix.theorem
def mat_mul_id_right() -> Prop:
    """`mat_eq_on(n, n, M · I, M)`."""
    return R.forall(
        ForAll(
            [n, M1],
            mat_eq_on(n, n, mat_mul(R.add, R.mul, R.zero, n, M1, mat_id(R.zero, R.one)), M1),
        )
    )


@matrix.proof(mat_mul_id_right)
def _prove_mat_mul_id_right(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    n0, m0 = ctx.intro(), ctx.intro()
    i0, k0 = ctx.intro("row_i"), ctx.intro("col_k")
    _hi_lt, hk_lt = ctx.intro(), ctx.intro()
    hcm = P._add_cm(ctx, hr)
    f0 = Lam(j, s.mul(_app(_app(m0, i0), j), P._ite_nat(A, M.eqb(j, k0), s.one, s.zero)))
    hsingle = ctx.have(Eq(bigop[Nat, A](s.add, s.zero, f0, range_list(n0)), _app(f0, k0)))
    with ctx.focus():
        ctx.apply(
            ctx.mp(
                ctx.spec(
                    ctx.mp(_spec(ctx, PF.bigop_range_single, s.add, s.zero, sorts={"A": A}), hcm),
                    k0,
                    n0,
                    f0,
                ),
                hk_lt,
            )
        )
        j0 = ctx.intro()
        ctx.intro()
        hj_ne = ctx.intro()
        heqb = ctx.mp(_spec(ctx, M.eqb_of_ne, j0, k0), hj_ne)
        _m, _ih = Var("_im", Nat), Var("_iih", A)
        ctx.rewrite(
            ctx.trans(
                ctx.congr(heqb, (Var("_x", Nat), P._ite_nat(A, Var("_x", Nat), s.one, s.zero))),
                _spec(ctx, _nat_rec_zero, s.zero, Lam([_m, _ih], s.one), sorts={"R": A}),
            )
        )
        ctx.ring(using=hr)
    ctx.rewrite(hsingle)
    heqb = ctx.mp(_spec(ctx, M.eqb_of_eq, k0, k0), ctx.refl(k0))
    _m, _ih = Var("_im", Nat), Var("_iih", A)
    ctx.rewrite(
        ctx.trans(
            ctx.congr(heqb, (Var("_x", Nat), P._ite_nat(A, Var("_x", Nat), s.one, s.zero))),
            _spec(ctx, _nat_rec_succ, s.zero, Lam([_m, _ih], s.one), N.zero, sorts={"R": A}),
        )
    )
    ctx.ring(using=hr)


@matrix.theorem
def mat_vec_mul_is_linear() -> Prop:
    """`v ↦ mat_vec_mul(n, M, v)` is a linear map `Vec(A) → Vec(A)`."""
    u1, u2 = Var("_vu1", VA), Var("_vu2", VA)
    v_add_fn = Lam([u1, u2], vec_add(R.add, u1, u2))
    v_smul_fn = Lam([a, u1], vec_smul(R.mul, a, u1))
    return R.forall(
        ForAll(
            [n, M1],
            LA.is_linear_map(
                A,
                v_add_fn,
                v_smul_fn,
                v_add_fn,
                v_smul_fn,
                Lam(u1, mat_vec_mul(R.add, R.mul, R.zero, n, M1, u1)),
            ),
        )
    )


@matrix.proof(mat_vec_mul_is_linear)
def _prove_mat_vec_mul_is_linear(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    n0, m0 = ctx.intro(), ctx.intro()
    hcm = P._add_cm(ctx, hr)
    hcs = P._comm_semiring_of(ctx, s, hr)
    rn = range_list(n0)
    ctx.split()
    with ctx.focus():  # additivity
        x0, y0 = ctx.intro(), ctx.intro()
        i0 = _funext_vec(
            ctx,
            A,
            mat_vec_mul(s.add, s.mul, s.zero, n0, m0, vec_add(s.add, x0, y0)),
            vec_add(
                s.add,
                mat_vec_mul(s.add, s.mul, s.zero, n0, m0, x0),
                mat_vec_mul(s.add, s.mul, s.zero, n0, m0, y0),
            ),
        )
        fx = Lam(j, s.mul(_app(_app(m0, i0), j), _app(x0, j)))
        fy = Lam(j, s.mul(_app(_app(m0, i0), j), _app(y0, j)))
        ctx.rewrite(
            ctx.spec(
                ctx.mp(_spec(ctx, bigop_op, s.add, s.zero, sorts={"A": Nat, "B": A}), hcm),
                fx,
                fy,
                rn,
            ),
            reverse=True,
        )
        ctx.apply(
            _spec(
                ctx,
                bigop_congr,
                s.add,
                s.zero,
                Lam(j, s.mul(_app(_app(m0, i0), j), s.add(_app(x0, j), _app(y0, j)))),
                Lam(j, s.add(_app(fx, j), _app(fy, j))),
                rn,
                sorts={"A": Nat, "B": A},
            )
        )
        ctx.intro()
        ctx.intro()
        ctx.ring(using=hr)
    with ctx.focus():  # homogeneity
        r0, x0 = ctx.intro(), ctx.intro()
        i0 = _funext_vec(
            ctx,
            A,
            mat_vec_mul(s.add, s.mul, s.zero, n0, m0, vec_smul(s.mul, r0, x0)),
            vec_smul(s.mul, r0, mat_vec_mul(s.add, s.mul, s.zero, n0, m0, x0)),
        )
        fx = Lam(j, s.mul(_app(_app(m0, i0), j), _app(x0, j)))
        ctx.rewrite(
            ctx.spec(
                ctx.mp(_spec(ctx, BN.bigop_mul_left, *s.ops[:4], sorts={"A": A}), hcs), r0, fx, rn
            )
        )
        ctx.apply(
            _spec(
                ctx,
                bigop_congr,
                s.add,
                s.zero,
                Lam(j, s.mul(_app(_app(m0, i0), j), s.mul(r0, _app(x0, j)))),
                Lam(j, s.mul(r0, _app(fx, j))),
                rn,
                sorts={"A": Nat, "B": A},
            )
        )
        ctx.intro()
        ctx.intro()
        ctx.ring(using=hr)


@matrix.theorem
def mat_vec_mul_comp() -> Prop:
    """`(M1 · M2) · v = M1 · (M2 · v)`."""
    return R.forall(
        ForAll(
            [n, M1, M2, v],
            Eq(
                mat_vec_mul(R.add, R.mul, R.zero, n, mat_mul(R.add, R.mul, R.zero, n, M1, M2), v),
                mat_vec_mul(
                    R.add, R.mul, R.zero, n, M1, mat_vec_mul(R.add, R.mul, R.zero, n, M2, v)
                ),
            ),
        )
    )


@matrix.proof(mat_vec_mul_comp)
def _prove_mat_vec_mul_comp(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    n0, a_m, b_m, v0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    # Treat v0 as a matrix whose column 0 is v0, and apply mat_mul_assoc!
    v_mat = Lam([Var("_ri", Nat), Var("_rj", Nat)], _app(v0, Var("_ri", Nat)))
    hass = s.use(ctx, mat_mul_assoc, hr, n0, a_m, b_m, v_mat)
    i0 = _funext_vec(
        ctx,
        A,
        mat_vec_mul(s.add, s.mul, s.zero, n0, mat_mul(s.add, s.mul, s.zero, n0, a_m, b_m), v0),
        mat_vec_mul(s.add, s.mul, s.zero, n0, a_m, mat_vec_mul(s.add, s.mul, s.zero, n0, b_m, v0)),
    )
    ctx.exact(ctx.congr(hass, (Var("_M", MA), _app(_app(Var("_M", MA), i0), N.zero))))


# --- Part 2a: skip, minors, Laplace determinant, multilinearity & alternating ----------


def skip_idx(r_t: Term, i_t: Term) -> Term:
    """`skip(r, i)`: `i` if `i < r`, `S(i)` if `r ≤ i`."""
    return M.ite(P._le_b(N.succ(i_t), r_t), i_t, N.succ(i_t))


def mat_minor(m1: Term, r_t: Term, c_t: Term) -> Term:
    """`(r, c)`-minor obtained by deleting row `r` and column `c`."""
    mi, mj = Var("_mni", Nat), Var("_mnj", Nat)
    return Lam([mi, mj], _app(_app(m1, skip_idx(r_t, mi)), skip_idx(c_t, mj)))


def mat_set_row(carrier: Sort, m1: Term, r_t: Term, row_t: Term) -> Term:
    """Matrix `m1` with row `r_t` replaced by `row_t : Vec(carrier)`."""
    mi = Var("_sri", Nat)
    return Lam(mi, LA._ite_sort(Vec(carrier), M.eqb(mi, r_t), row_t, _app(m1, mi)))


def mat_swap_rows(carrier: Sort, m1: Term, r1_t: Term, r2_t: Term) -> Term:
    """Matrix `m1` with rows `r1_t` and `r2_t` swapped."""
    return LA.seq_swap(Vec(carrier), m1, r1_t, r2_t)


def sign_pow(mul_t: Term, one_t: Term, neg_t: Term, k_t: Term) -> Term:
    """`(-1)^k` in `A`."""
    return BN.cpow[one_t.sort](mul_t, one_t, _app(neg_t, one_t), k_t)


_det_m = Var("_dm", MA)
_det_j = Var("_dj", Nat)
det_fn = matrix.define_ind(
    "det_fn",
    [Fun(A, A, A), Fun(A, A, A), A, A, Fun(A, A), Nat],
    Fun(MA, A),
    {
        "zero": lambda _add, _mul, _zero, one_, _neg: Lam(_det_m, one_),
        "succ": lambda add_, mul_, zero_, one_, neg_, n_, ih: Lam(
            _det_m,
            bigop[Nat, A](
                add_,
                zero_,
                Lam(
                    _det_j,
                    _app2(
                        mul_,
                        sign_pow(mul_, one_, neg_, _det_j),
                        _app2(
                            mul_,
                            _app(_app(_det_m, N.zero), _det_j),
                            _app(ih, mat_minor(_det_m, N.zero, _det_j)),
                        ),
                    ),
                ),
                range_list(N.succ(n_)),
            ),
        ),
    },
    on=5,
    params=[A],
)


def det(
    add_t: Term, mul_t: Term, zero_t: Term, one_t: Term, neg_t: Term, n_t: Term, m_t: Term
) -> Term:
    """Recursive Laplace-expansion determinant `det(n, M)`."""
    carrier = zero_t.sort
    return _app(det_fn[carrier](add_t, mul_t, zero_t, one_t, neg_t, n_t), m_t)


# --- skip_idx lemmas -------------------------------------------------------------------


@matrix.theorem
def skip_lt() -> Prop:
    """`i < r → skip(r, i) = i`."""
    return ForAll([r, i], NO.lt(i, r) >> Eq(skip_idx(r, i), i))


@matrix.proof(skip_lt)
def _prove_skip_lt(ctx: ProofContext) -> None:
    r0, i0 = ctx.intro(), ctx.intro()
    hlt = ctx.intro()
    hsub = ctx.mp(_spec(ctx, M.sub_eq_zero_of_le, N.succ(i0), r0), hlt)
    heqb = ctx.mp(_spec(ctx, M.eqb_of_eq, M.sub(N.succ(i0), r0), N.zero), hsub)
    ctx.rewrite(heqb)
    ctx.exact(_spec(ctx, M.ite_succ, N.zero, i0, N.succ(i0)))


@matrix.theorem
def skip_ge() -> Prop:
    """`r ≤ i → skip(r, i) = S(i)`."""
    return ForAll([r, i], NO.le(r, i) >> Eq(skip_idx(r, i), N.succ(i)))


@matrix.proof(skip_ge)
def _prove_skip_ge(ctx: ProofContext) -> None:
    r0, i0 = ctx.intro(), ctx.intro()
    hle = ctx.intro()
    # r0 < S(i0)
    hlt = ctx.mp(_spec(ctx, NO.succ_le_succ, r0, i0), hle)
    hne = ctx.have(_ne(M.sub(N.succ(i0), r0), N.zero))
    with ctx.focus():
        hz = ctx.intro()
        hle2 = ctx.mp(_spec(ctx, M.le_of_sub_eq_zero, N.succ(i0), r0), hz)
        ctx.exact(
            ctx.mp(
                _spec(ctx, NO.lt_irrefl, r0),
                ctx.mp(ctx.mp(_spec(ctx, NO.le_trans, N.succ(r0), N.succ(i0), r0), hlt), hle2),
            )
        )
    heqb = ctx.mp(_spec(ctx, M.eqb_of_ne, M.sub(N.succ(i0), r0), N.zero), hne)
    ctx.rewrite(heqb)
    ctx.exact(_spec(ctx, M.ite_zero, i0, N.succ(i0)))


@matrix.theorem
def skip_zero() -> Prop:
    """`skip(0, i) = S(i)`."""
    return ForAll(i, Eq(skip_idx(N.zero, i), N.succ(i)))


@matrix.proof(skip_zero)
def _prove_skip_zero(ctx: ProofContext) -> None:
    i0 = ctx.intro()
    hz = ctx.have(NO.le(N.zero, i0))
    with ctx.focus():
        ctx.exists(i0)
        ctx.exact(_spec(ctx, N.zero_add, i0))
    ctx.exact(ctx.mp(_spec(ctx, skip_ge, N.zero, i0), hz))


@matrix.theorem
def skip_lt_bound() -> Prop:
    """`i < n → skip(r, i) < S(n)`."""
    return ForAll([n, r, i], NO.lt(i, n) >> NO.lt(skip_idx(r, i), N.succ(n)))


@matrix.proof(skip_lt_bound)
def _prove_skip_lt_bound(ctx: ProofContext) -> None:
    n0, r0, i0 = ctx.intro(), ctx.intro(), ctx.intro()
    hi_lt = ctx.intro()
    h1, h2 = ctx.cases(_spec(ctx, NO.le_total, r0, i0))
    with ctx.focus():  # r0 ≤ i0 → skip = S(i0) < S(n0)
        ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, r0, i0), h1))
        ctx.exact(ctx.mp(_spec(ctx, NO.succ_le_succ, N.succ(i0), n0), hi_lt))
    with ctx.focus():  # i0 ≤ r0
        hlt_r, heq_r = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, i0, r0), h2))
        with ctx.focus():  # i0 < r0 → skip = i0 < n0 < S(n0)
            ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, r0, i0), hlt_r))
            ctx.exact(
                ctx.mp(
                    ctx.mp(_spec(ctx, NO.lt_trans, i0, n0, N.succ(n0)), hi_lt),
                    _spec(ctx, NO.lt_succ, n0),
                )
            )
        with ctx.focus():  # i0 = r0 → r0 ≤ i0
            hr_le = ctx.have(NO.le(r0, i0))
            with ctx.focus():
                ctx.exists(N.zero)
                ctx.exact(ctx.trans(_spec(ctx, N.add_zero, r0), ctx.symm(heq_r)))
            ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, r0, i0), hr_le))
            ctx.exact(ctx.mp(_spec(ctx, NO.succ_le_succ, N.succ(i0), n0), hi_lt))


@matrix.theorem
def skip_comm_lt() -> Prop:
    """For `r1 < r2`, `skip(r2, skip(r1, i)) = skip(r1, skip(pred(r2), i))`."""
    return ForAll(
        [r1, r2, i],
        NO.lt(r1, r2) >> Eq(skip_idx(r2, skip_idx(r1, i)), skip_idx(r1, skip_idx(M.pred(r2), i))),
    )


@matrix.proof(skip_comm_lt)
def _prove_skip_comm_lt(ctx: ProofContext) -> None:
    r1_0, _r2_0, i0 = ctx.intro(), ctx.intro(), ctx.intro()
    hlt = ctx.intro()  # S(r1_0) ≤ r2_0
    # Write r2_0 = S(r2_p) so pred(r2_0) = r2_p and r1_0 ≤ r2_p
    d0, hd0 = ctx.obtain(hlt)  # S(r1_0) + d0 = r2_0
    r2_p = N.add(r1_0, d0)
    hr2_eq = ctx.trans(ctx.symm(hd0), _spec(ctx, N.succ_add, r1_0, d0))  # r2_0 = S(r2_p)
    hr1_le_p = ctx.have(NO.le(r1_0, r2_p))
    with ctx.focus():
        ctx.exists(d0)
        ctx.rfl()
    ctx.rewrite(hr2_eq)
    ctx.rewrite(_spec(ctx, M.pred_succ, r2_p))
    # Case split on i0 vs r1_0 and i0 vs r2_p
    h1, h2 = ctx.cases(_spec(ctx, NO.le_total, N.succ(i0), r1_0))
    with ctx.focus():  # i0 < r1_0 ≤ r2_p < S(r2_p)
        hi_lt_p = ctx.mp(ctx.mp(_spec(ctx, NO.le_trans, N.succ(i0), r1_0, r2_p), h1), hr1_le_p)
        hi_lt_sp = ctx.mp(
            ctx.mp(_spec(ctx, NO.lt_trans, i0, r2_p, N.succ(r2_p)), hi_lt_p),
            _spec(ctx, NO.lt_succ, r2_p),
        )
        ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, r1_0, i0), h1))
        ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, N.succ(r2_p), i0), hi_lt_sp))
        ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, r2_p, i0), hi_lt_p))
        ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, r1_0, i0), h1))
        ctx.rfl()
    with ctx.focus():  # r1_0 ≤ S(i0) → either r1_0 ≤ i0 or r1_0 = S(i0)
        hlt_r, heq_r = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, r1_0, N.succ(i0)), h2))
        with ctx.focus():  # r1_0 ≤ i0
            hr1_le_i = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, r1_0, i0), hlt_r)
            ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, r1_0, i0), hr1_le_i))
            # Now compare i0 with r2_p:
            ha, hb = ctx.cases(_spec(ctx, NO.le_total, r2_p, i0))
            with ctx.focus():  # r2_p ≤ i0 → S(r2_p) ≤ S(i0), and r1_0 ≤ S(i0)
                ctx.rewrite(
                    ctx.mp(
                        _spec(ctx, skip_ge, N.succ(r2_p), N.succ(i0)),
                        ctx.mp(_spec(ctx, NO.succ_le_succ, r2_p, i0), ha),
                    )
                )
                ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, r2_p, i0), ha))
                ctx.rewrite(
                    ctx.mp(
                        _spec(ctx, skip_ge, r1_0, N.succ(i0)),
                        ctx.mp(
                            ctx.mp(_spec(ctx, NO.le_trans, r1_0, i0, N.succ(i0)), hr1_le_i),
                            LA._le_succ(ctx, i0),
                        ),
                    )
                )
                ctx.rfl()
            with ctx.focus():  # i0 ≤ r2_p
                hba, hbb = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, i0, r2_p), hb))
                with ctx.focus():  # i0 < r2_p → S(i0) < S(r2_p)
                    ctx.rewrite(
                        ctx.mp(
                            _spec(ctx, skip_lt, N.succ(r2_p), N.succ(i0)),
                            ctx.mp(_spec(ctx, NO.succ_le_succ, N.succ(i0), r2_p), hba),
                        )
                    )
                    ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, r2_p, i0), hba))
                    ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, r1_0, i0), hr1_le_i))
                    ctx.rfl()
                with ctx.focus():  # i0 = r2_p → r2_p ≤ i0
                    hp_le = ctx.have(NO.le(r2_p, i0))
                    with ctx.focus():
                        ctx.exists(N.zero)
                        ctx.exact(ctx.trans(_spec(ctx, N.add_zero, r2_p), ctx.symm(hbb)))
                    ctx.rewrite(
                        ctx.mp(
                            _spec(ctx, skip_ge, N.succ(r2_p), N.succ(i0)),
                            ctx.mp(_spec(ctx, NO.succ_le_succ, r2_p, i0), hp_le),
                        )
                    )
                    ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, r2_p, i0), hp_le))
                    ctx.rewrite(
                        ctx.mp(
                            _spec(ctx, skip_ge, r1_0, N.succ(i0)),
                            ctx.mp(
                                ctx.mp(_spec(ctx, NO.le_trans, r1_0, i0, N.succ(i0)), hr1_le_i),
                                LA._le_succ(ctx, i0),
                            ),
                        )
                    )
                    ctx.rfl()
        with ctx.focus():  # r1_0 = S(i0) → i0 < r1_0 ≤ r2_p
            hi_lt_r1 = ctx.have(NO.lt(i0, r1_0))
            with ctx.focus():
                ctx.exists(N.zero)
                ctx.exact(ctx.trans(_spec(ctx, N.add_zero, N.succ(i0)), ctx.symm(heq_r)))
            hi_lt_p = ctx.mp(
                ctx.mp(_spec(ctx, NO.le_trans, N.succ(i0), r1_0, r2_p), hi_lt_r1), hr1_le_p
            )
            hi_lt_sp = ctx.mp(
                ctx.mp(_spec(ctx, NO.lt_trans, i0, r2_p, N.succ(r2_p)), hi_lt_p),
                _spec(ctx, NO.lt_succ, r2_p),
            )
            ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, r1_0, i0), hi_lt_r1))
            ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, N.succ(r2_p), i0), hi_lt_sp))
            ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, r2_p, i0), hi_lt_p))
            ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, r1_0, i0), hi_lt_r1))
            ctx.rfl()


# --- det unfolding & basic properties --------------------------------------------------


def _det_zero_eq(ctx: ProofContext, s: CommRing, m_t: Term) -> Fact:
    step = Lam(
        [Var("_n", Nat), Var("_ih", Fun(MA, A))],
        Lam(
            _det_m,
            bigop[Nat, A](
                s.add,
                s.zero,
                Lam(
                    _det_j,
                    s.mul(
                        sign_pow(s.mul, s.one, s.neg, _det_j),
                        s.mul(
                            _app(_app(_det_m, N.zero), _det_j),
                            _app(Var("_ih", Fun(MA, A)), mat_minor(_det_m, N.zero, _det_j)),
                        ),
                    ),
                ),
                range_list(N.succ(Var("_n", Nat))),
            ),
        ),
    )
    h1 = ctx.congr(
        _spec(ctx, det_fn, *_rops(s), N.zero, sorts={"A": A}),
        (Var("_f", Fun(MA, A)), _app(Var("_f", Fun(MA, A)), m_t)),
    )
    h2 = ctx.congr(
        _spec(ctx, _nat_rec_zero, Lam(_det_m, s.one), step, sorts={"R": Fun(MA, A)}),
        (Var("_f", Fun(MA, A)), _app(Var("_f", Fun(MA, A)), m_t)),
    )
    return ctx.trans(h1, h2)


@matrix.theorem
def det_zero() -> Prop:
    """`det(0, M) = 1`."""
    return R.forall(ForAll(M1, Eq(det(*_rops(R), N.zero, M1), R.one)))


@matrix.proof(det_zero)
def _prove_det_zero(ctx: ProofContext) -> None:
    s, _hr = RG._open(ctx, CommRing, A)
    m0 = ctx.intro()
    ctx.exact(_det_zero_eq(ctx, s, m0))


@matrix.theorem
def det_succ() -> Prop:
    """`det(S(n), M) = Σ_{j ∈ range(S(n))} (-1)^j · M(0)(j) · det(n, minor(M, 0, j))`."""
    return R.forall(
        ForAll(
            [n, M1],
            Eq(
                det(*_rops(R), N.succ(n), M1),
                bigop[Nat, A](
                    R.add,
                    R.zero,
                    Lam(
                        j,
                        R.mul(
                            sign_pow(R.mul, R.one, R.neg, j),
                            R.mul(
                                _app(_app(M1, N.zero), j),
                                det(*_rops(R), n, mat_minor(M1, N.zero, j)),
                            ),
                        ),
                    ),
                    range_list(N.succ(n)),
                ),
            ),
        )
    )


@matrix.proof(det_succ)
def _prove_det_succ(ctx: ProofContext) -> None:
    s, _hr = RG._open(ctx, CommRing, A)
    n0, m0 = ctx.intro(), ctx.intro()
    step = Lam(
        [Var("_n", Nat), Var("_ih", Fun(MA, A))],
        Lam(
            _det_m,
            bigop[Nat, A](
                s.add,
                s.zero,
                Lam(
                    _det_j,
                    s.mul(
                        sign_pow(s.mul, s.one, s.neg, _det_j),
                        s.mul(
                            _app(_app(_det_m, N.zero), _det_j),
                            _app(Var("_ih", Fun(MA, A)), mat_minor(_det_m, N.zero, _det_j)),
                        ),
                    ),
                ),
                range_list(N.succ(Var("_n", Nat))),
            ),
        ),
    )
    h1 = ctx.congr(
        _spec(ctx, det_fn, *_rops(s), N.succ(n0), sorts={"A": A}),
        (Var("_f", Fun(MA, A)), _app(Var("_f", Fun(MA, A)), m0)),
    )
    h2 = ctx.congr(
        _spec(ctx, _nat_rec_succ, Lam(_det_m, s.one), step, n0, sorts={"R": Fun(MA, A)}),
        (Var("_f", Fun(MA, A)), _app(Var("_f", Fun(MA, A)), m0)),
    )
    hdef_n = _spec(ctx, det_fn, *_rops(s), n0, sorts={"A": A})
    ctx.rewrite(ctx.trans(h1, h2))
    rec_n = _nat_rec[Fun(MA, A)](Lam(_det_m, s.one), step, n0)
    assert isinstance(rec_n, Term)
    f_l = Lam(
        _det_j,
        s.mul(
            sign_pow(s.mul, s.one, s.neg, _det_j),
            s.mul(_app(_app(m0, N.zero), _det_j), _app(rec_n, mat_minor(m0, N.zero, _det_j))),
        ),
    )
    f_r = Lam(
        j,
        s.mul(
            sign_pow(s.mul, s.one, s.neg, j),
            s.mul(_app(_app(m0, N.zero), j), det(*_rops(s), n0, mat_minor(m0, N.zero, j))),
        ),
    )
    ctx.apply(
        _spec(
            ctx,
            bigop_congr,
            s.add,
            s.zero,
            f_l,
            f_r,
            range_list(N.succ(n0)),
            sorts={"A": Nat, "B": A},
        )
    )
    j0 = ctx.intro()
    ctx.intro()
    ctx.rewrite(
        ctx.congr(
            ctx.symm(hdef_n),
            (Var("_f", Fun(MA, A)), _app(Var("_f", Fun(MA, A)), mat_minor(m0, N.zero, j0))),
        )
    )
    ctx.rfl()


@matrix.theorem
def det_congr() -> Prop:
    """`mat_eq_on(n, n, M1, M2) → det(n, M1) = det(n, M2)`."""
    return R.forall(
        ForAll(
            [n, M1, M2],
            mat_eq_on(n, n, M1, M2) >> Eq(det(*_rops(R), n, M1), det(*_rops(R), n, M2)),
        )
    )


@matrix.proof(det_congr)
def _prove_det_congr(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    ctx.induction()
    with ctx.focus():
        m1, m2 = ctx.intro(), ctx.intro()
        ctx.intro()
        ctx.rewrite(s.use(ctx, det_zero, hr, m1))
        ctx.rewrite(s.use(ctx, det_zero, hr, m2))
        ctx.rfl()
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        m1, m2 = ctx.intro(), ctx.intro()
        heq = ctx.intro()
        ctx.rewrite(s.use(ctx, det_succ, hr, n0, m1))
        ctx.rewrite(s.use(ctx, det_succ, hr, n0, m2))
        f1 = Lam(
            j,
            s.mul(
                sign_pow(s.mul, s.one, s.neg, j),
                s.mul(_app(_app(m1, N.zero), j), det(*_rops(s), n0, mat_minor(m1, N.zero, j))),
            ),
        )
        f2 = Lam(
            j,
            s.mul(
                sign_pow(s.mul, s.one, s.neg, j),
                s.mul(_app(_app(m2, N.zero), j), det(*_rops(s), n0, mat_minor(m2, N.zero, j))),
            ),
        )
        ctx.apply(
            _spec(
                ctx,
                bigop_congr,
                s.add,
                s.zero,
                f1,
                f2,
                range_list(N.succ(n0)),
                sorts={"A": Nat, "B": A},
            )
        )
        j0 = ctx.intro()
        hj_mem = ctx.intro()
        hj_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, N.succ(n0), j0)), hj_mem)
        h0_lt = ctx.have(NO.lt(N.zero, N.succ(n0)))
        with ctx.focus():
            ctx.exists(n0)
            ctx.ring()
        ctx.rewrite(ctx.mp(ctx.mp(ctx.spec(heq, N.zero, j0), h0_lt), hj_lt))
        hmin = ctx.have(mat_eq_on(n0, n0, mat_minor(m1, N.zero, j0), mat_minor(m2, N.zero, j0)))
        with ctx.focus():
            r0, c0 = ctx.intro(), ctx.intro()
            hr_lt, hc_lt = ctx.intro(), ctx.intro()
            ctx.exact(
                ctx.mp(
                    ctx.mp(
                        ctx.spec(heq, skip_idx(N.zero, r0), skip_idx(j0, c0)),
                        ctx.mp(_spec(ctx, skip_lt_bound, n0, N.zero, r0), hr_lt),
                    ),
                    ctx.mp(_spec(ctx, skip_lt_bound, n0, j0, c0), hc_lt),
                )
            )
        ctx.rewrite(
            ctx.mp(ctx.spec(ih, mat_minor(m1, N.zero, j0), mat_minor(m2, N.zero, j0)), hmin)
        )
        ctx.rfl()


@matrix.theorem
def det_id() -> Prop:
    """`det(n, I) = 1`."""
    return R.forall(ForAll(n, Eq(det(*_rops(R), n, mat_id(R.zero, R.one)), R.one)))


@matrix.proof(det_id)
def _prove_det_id(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    hcm = P._add_cm(ctx, hr)
    id_m = mat_id(s.zero, s.one)
    _m, _ih = Var("_im", Nat), Var("_iih", A)
    ctx.induction()
    with ctx.focus():
        ctx.exact(s.use(ctx, det_zero, hr, id_m))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(s.use(ctx, det_succ, hr, n0, id_m))
        f0 = Lam(
            j,
            s.mul(
                sign_pow(s.mul, s.one, s.neg, j),
                s.mul(_app(_app(id_m, N.zero), j), det(*_rops(s), n0, mat_minor(id_m, N.zero, j))),
            ),
        )
        h0_lt = ctx.have(NO.lt(N.zero, N.succ(n0)))
        with ctx.focus():
            ctx.exists(n0)
            ctx.ring()
        hsingle = ctx.have(
            Eq(bigop[Nat, A](s.add, s.zero, f0, range_list(N.succ(n0))), _app(f0, N.zero))
        )
        with ctx.focus():
            ctx.apply(
                ctx.mp(
                    ctx.spec(
                        ctx.mp(
                            _spec(ctx, PF.bigop_range_single, s.add, s.zero, sorts={"A": A}), hcm
                        ),
                        N.zero,
                        N.succ(n0),
                        f0,
                    ),
                    h0_lt,
                )
            )
            j0 = ctx.intro()
            ctx.intro()
            hj_ne = ctx.intro()
            h0_ne = ctx.have(_ne(N.zero, j0))
            with ctx.focus():
                he = ctx.intro()
                ctx.exact(ctx.mp(hj_ne, ctx.symm(he)))
            heqb = ctx.mp(_spec(ctx, M.eqb_of_ne, N.zero, j0), h0_ne)
            ctx.rewrite(
                ctx.trans(
                    ctx.congr(heqb, (Var("_x", Nat), P._ite_nat(A, Var("_x", Nat), s.one, s.zero))),
                    _spec(ctx, _nat_rec_zero, s.zero, Lam([_m, _ih], s.one), sorts={"R": A}),
                )
            )
            ctx.ring(using=hr)
        ctx.rewrite(hsingle)
        ctx.rewrite(_spec(ctx, BN.cpow_zero, s.mul, s.one, s.neg(s.one), sorts={"A": A}))
        heqb0 = ctx.mp(_spec(ctx, M.eqb_of_eq, N.zero, N.zero), ctx.refl(N.zero))
        ctx.rewrite(
            ctx.trans(
                ctx.congr(heqb0, (Var("_x", Nat), P._ite_nat(A, Var("_x", Nat), s.one, s.zero))),
                _spec(ctx, _nat_rec_succ, s.zero, Lam([_m, _ih], s.one), N.zero, sorts={"R": A}),
            )
        )
        # minor(id_m, 0, 0) agrees with id_m on n0 × n0
        hmin = ctx.have(mat_eq_on(n0, n0, mat_minor(id_m, N.zero, N.zero), id_m))
        with ctx.focus():
            r0, c0 = ctx.intro(), ctx.intro()
            ctx.intro()
            ctx.intro()
            ctx.rewrite(_spec(ctx, skip_zero, r0))
            ctx.rewrite(_spec(ctx, skip_zero, c0))
            heq, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(r0, c0)}))
            with ctx.focus():
                ctx.rewrite(heq)
                ctx.rewrite(_spec(ctx, M.eqb_self, N.succ(c0)))
                ctx.rewrite(_spec(ctx, M.eqb_self, c0))
                ctx.rfl()
            with ctx.focus():
                hsne = ctx.have(_ne(N.succ(r0), N.succ(c0)))
                with ctx.focus():
                    he = ctx.intro()
                    ctx.exact(ctx.mp(hne, ctx.mp(_spec(ctx, N.succ_inj, r0, c0), he)))
                ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, N.succ(r0), N.succ(c0)), hsne))
                ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, r0, c0), hne))
                ctx.rfl()
        ctx.rewrite(
            ctx.mp(s.use(ctx, det_congr, hr, n0, mat_minor(id_m, N.zero, N.zero), id_m), hmin)
        )
        ctx.rewrite(ih)
        ctx.ring(using=hr)


@matrix.theorem
def det_row_linear() -> Prop:
    """Multilinearity of `det` in any row `r < n`."""
    return R.forall(
        ForAll(
            [n, r, M1, a, b, u, v],
            NO.lt(r, n)
            >> Eq(
                det(
                    *_rops(R),
                    n,
                    mat_set_row(
                        A, M1, r, vec_add(R.add, vec_smul(R.mul, a, u), vec_smul(R.mul, b, v))
                    ),
                ),
                R.add(
                    R.mul(a, det(*_rops(R), n, mat_set_row(A, M1, r, u))),
                    R.mul(b, det(*_rops(R), n, mat_set_row(A, M1, r, v))),
                ),
            ),
        )
    )


@matrix.proof(det_row_linear)
def _prove_det_row_linear(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    hcm = P._add_cm(ctx, hr)
    hcs = P._comm_semiring_of(ctx, s, hr)
    ctx.induction()
    with ctx.focus():  # n = 0: vacuous
        r0 = ctx.intro()
        for _ in range(5):
            ctx.intro()
        hlt = ctx.intro()
        ctx.exact(ctx.absurd(ctx.mp(_spec(ctx, NO.not_lt_zero, r0), hlt), ctx.goals[0].target))
    with ctx.focus():  # n = S(n0)
        n0, ih = ctx.intro(), ctx.intro()
        r0, m0, a0, b0, u0, v0 = [ctx.intro() for _ in range(6)]
        hr_lt = ctx.intro()
        row_comb = vec_add(s.add, vec_smul(s.mul, a0, u0), vec_smul(s.mul, b0, v0))
        mc = mat_set_row(A, m0, r0, row_comb)
        mu = mat_set_row(A, m0, r0, u0)
        mv = mat_set_row(A, m0, r0, v0)
        ctx.rewrite(s.use(ctx, det_succ, hr, n0, mc))
        ctx.rewrite(s.use(ctx, det_succ, hr, n0, mu))
        ctx.rewrite(s.use(ctx, det_succ, hr, n0, mv))
        rn = range_list(N.succ(n0))
        fu = Lam(
            j,
            s.mul(
                sign_pow(s.mul, s.one, s.neg, j),
                s.mul(_app(_app(mu, N.zero), j), det(*_rops(s), n0, mat_minor(mu, N.zero, j))),
            ),
        )
        fv = Lam(
            j,
            s.mul(
                sign_pow(s.mul, s.one, s.neg, j),
                s.mul(_app(_app(mv, N.zero), j), det(*_rops(s), n0, mat_minor(mv, N.zero, j))),
            ),
        )
        fc = Lam(
            j,
            s.mul(
                sign_pow(s.mul, s.one, s.neg, j),
                s.mul(_app(_app(mc, N.zero), j), det(*_rops(s), n0, mat_minor(mc, N.zero, j))),
            ),
        )
        ctx.rewrite(
            ctx.spec(
                ctx.mp(_spec(ctx, BN.bigop_mul_left, *s.ops[:4], sorts={"A": A}), hcs), a0, fu, rn
            )
        )
        ctx.rewrite(
            ctx.spec(
                ctx.mp(_spec(ctx, BN.bigop_mul_left, *s.ops[:4], sorts={"A": A}), hcs), b0, fv, rn
            )
        )
        ctx.rewrite(
            ctx.spec(
                ctx.mp(_spec(ctx, bigop_op, s.add, s.zero, sorts={"A": Nat, "B": A}), hcm),
                Lam(j, s.mul(a0, _app(fu, j))),
                Lam(j, s.mul(b0, _app(fv, j))),
                rn,
            ),
            reverse=True,
        )
        ctx.apply(
            _spec(
                ctx,
                bigop_congr,
                s.add,
                s.zero,
                fc,
                Lam(j, s.add(s.mul(a0, _app(fu, j)), s.mul(b0, _app(fv, j)))),
                rn,
                sorts={"A": Nat, "B": A},
            )
        )
        j0 = ctx.intro()
        ctx.intro()
        # Case split on r0 = 0 vs r0 = S(r')
        heq0, hne0 = ctx.cases(ctx.thm(em, {EM_P: Eq(r0, N.zero)}))
        with ctx.focus():  # r0 = 0: row 0 is linear, minors are all identical to minor(m0, 0, j0)!
            h0_eq = ctx.symm(heq0)
            h_mc0 = ctx.congr(
                LA._ite_eq(ctx, VA, N.zero, r0, row_comb, _app(m0, N.zero), h0_eq),
                (Var("_f", VA), _app(Var("_f", VA), j0)),
            )
            h_mu0 = ctx.congr(
                LA._ite_eq(ctx, VA, N.zero, r0, u0, _app(m0, N.zero), h0_eq),
                (Var("_f", VA), _app(Var("_f", VA), j0)),
            )
            h_mv0 = ctx.congr(
                LA._ite_eq(ctx, VA, N.zero, r0, v0, _app(m0, N.zero), h0_eq),
                (Var("_f", VA), _app(Var("_f", VA), j0)),
            )

            def _minor_eq_m0(mat_x: Term, row_x: Term) -> Fact:
                h = ctx.have(
                    mat_eq_on(n0, n0, mat_minor(mat_x, N.zero, j0), mat_minor(m0, N.zero, j0))
                )
                with ctx.focus():
                    ri, ci = ctx.intro(), ctx.intro()
                    ctx.intro()
                    ctx.intro()
                    ctx.rewrite(_spec(ctx, skip_zero, ri))
                    hne_s = ctx.have(_ne(N.succ(ri), r0))
                    with ctx.focus():
                        he = ctx.intro()
                        ctx.exact(ctx.mp(_spec(ctx, N.succ_ne_zero, ri), ctx.trans(he, heq0)))
                    ctx.exact(
                        ctx.congr(
                            LA._ite_ne(ctx, VA, N.succ(ri), r0, row_x, _app(m0, N.succ(ri)), hne_s),
                            (Var("_f", VA), _app(Var("_f", VA), skip_idx(j0, ci))),
                        )
                    )
                return ctx.mp(
                    s.use(
                        ctx,
                        det_congr,
                        hr,
                        n0,
                        mat_minor(mat_x, N.zero, j0),
                        mat_minor(m0, N.zero, j0),
                    ),
                    h,
                )

            ctx.rewrite(h_mc0)
            ctx.rewrite(h_mu0)
            ctx.rewrite(h_mv0)
            ctx.rewrite(_minor_eq_m0(mc, row_comb))
            ctx.rewrite(_minor_eq_m0(mu, u0))
            ctx.rewrite(_minor_eq_m0(mv, v0))
            ctx.ring(using=hr)
        with ctx.focus():  # r0 = S(r_p): row 0 is m0(0), apply IH to minor at row r_p!
            r_p, hr_eq = M.succ_of_ne_zero(ctx, r0, hne0)
            h0_ne = ctx.have(_ne(N.zero, r0))
            with ctx.focus():
                he = ctx.intro()
                ctx.exact(ctx.mp(hne0, ctx.symm(he)))
            ctx.rewrite(
                ctx.congr(
                    LA._ite_ne(ctx, VA, N.zero, r0, row_comb, _app(m0, N.zero), h0_ne),
                    (Var("_f", VA), _app(Var("_f", VA), j0)),
                )
            )
            ctx.rewrite(
                ctx.congr(
                    LA._ite_ne(ctx, VA, N.zero, r0, u0, _app(m0, N.zero), h0_ne),
                    (Var("_f", VA), _app(Var("_f", VA), j0)),
                )
            )
            ctx.rewrite(
                ctx.congr(
                    LA._ite_ne(ctx, VA, N.zero, r0, v0, _app(m0, N.zero), h0_ne),
                    (Var("_f", VA), _app(Var("_f", VA), j0)),
                )
            )
            hrp_lt = ctx.mp(
                _spec(ctx, NO.le_of_succ_le_succ, N.succ(r_p), n0),
                ctx.subst(hr_eq, hr_lt, (Var("_x", Nat), NO.lt(Var("_x", Nat), N.succ(n0)))),
            )
            u_del = Lam(k, _app(u0, skip_idx(j0, k)))
            v_del = Lam(k, _app(v0, skip_idx(j0, k)))
            min0 = mat_minor(m0, N.zero, j0)

            def _minor_is_set(mat_x: Term, row_x: Term, row_del: Term) -> Fact:
                h = ctx.have(
                    mat_eq_on(
                        n0, n0, mat_minor(mat_x, N.zero, j0), mat_set_row(A, min0, r_p, row_del)
                    )
                )
                with ctx.focus():
                    ri, ci = ctx.intro(), ctx.intro()
                    ctx.intro()
                    ctx.intro()
                    he_r, hne_r = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, r_p)}))
                    with ctx.focus():
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_eq(ctx, VA, ri, r_p, row_del, _app(min0, ri), he_r),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rewrite(_spec(ctx, skip_zero, ri))
                        hs_eq = ctx.trans(
                            ctx.congr(he_r, (Var("_x", Nat), N.succ(Var("_x", Nat)))),
                            ctx.symm(hr_eq),
                        )
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_eq(
                                    ctx, VA, N.succ(ri), r0, row_x, _app(m0, N.succ(ri)), hs_eq
                                ),
                                (Var("_f", VA), _app(Var("_f", VA), skip_idx(j0, ci))),
                            )
                        )
                        ctx.rfl()
                    with ctx.focus():
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_ne(ctx, VA, ri, r_p, row_del, _app(min0, ri), hne_r),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rewrite(_spec(ctx, skip_zero, ri))
                        hs_ne = ctx.have(_ne(N.succ(ri), r0))
                        with ctx.focus():
                            he = ctx.intro()
                            ctx.exact(
                                ctx.mp(
                                    hne_r,
                                    ctx.mp(_spec(ctx, N.succ_inj, ri, r_p), ctx.trans(he, hr_eq)),
                                )
                            )
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_ne(
                                    ctx, VA, N.succ(ri), r0, row_x, _app(m0, N.succ(ri)), hs_ne
                                ),
                                (Var("_f", VA), _app(Var("_f", VA), skip_idx(j0, ci))),
                            )
                        )
                        ctx.rfl()
                return ctx.mp(
                    s.use(
                        ctx,
                        det_congr,
                        hr,
                        n0,
                        mat_minor(mat_x, N.zero, j0),
                        mat_set_row(A, min0, r_p, row_del),
                    ),
                    h,
                )

            ctx.rewrite(
                _minor_is_set(
                    mc,
                    row_comb,
                    vec_add(s.add, vec_smul(s.mul, a0, u_del), vec_smul(s.mul, b0, v_del)),
                )
            )
            ctx.rewrite(_minor_is_set(mu, u0, u_del))
            ctx.rewrite(_minor_is_set(mv, v0, v_del))
            ctx.rewrite(ctx.mp(ctx.spec(ih, r_p, min0, a0, b0, u_del, v_del), hrp_lt))
            ctx.ring(using=hr)


# --- Part 2b: alternating property, swaps, Laplace along any row -----------------------


@matrix.theorem
def bigop_antisym_zero() -> Prop:
    """In any `CommRing`, if `G(j, j) = 0` and `G(j, k) + G(k, j) = 0` for `j, k < n`,
    then `Σ_{j < n} Σ_{k < n} G(j, k) = 0`."""
    g_fn = Var("g_fn", Fun(Nat, Nat, A))
    return R.forall(
        ForAll(
            [n, g_fn],
            ForAll(j, NO.lt(j, n) >> Eq(_app2(g_fn, j, j), R.zero))
            >> (
                ForAll(
                    [j, k],
                    NO.lt(j, n)
                    >> (NO.lt(k, n) >> Eq(R.add(_app2(g_fn, j, k), _app2(g_fn, k, j)), R.zero)),
                )
                >> Eq(
                    bigop[Nat, A](
                        R.add,
                        R.zero,
                        Lam(
                            j,
                            bigop[Nat, A](R.add, R.zero, Lam(k, _app2(g_fn, j, k)), range_list(n)),
                        ),
                        range_list(n),
                    ),
                    R.zero,
                )
            ),
        )
    )


@matrix.proof(bigop_antisym_zero)
def _prove_bigop_antisym_zero(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    hcm = P._add_cm(ctx, hr)
    hmon = ctx.and_left(hcm)
    b_succ = ctx.mp(_spec(ctx, bigop_range_succ, s.add, s.zero, sorts={"C": A}), hmon)
    ctx.induction()
    with ctx.focus():  # n = 0
        g0 = ctx.intro()
        ctx.intro()
        ctx.intro()
        ctx.exact(
            _spec(
                ctx,
                bigop_range_zero,
                s.add,
                s.zero,
                Lam(j, bigop[Nat, A](s.add, s.zero, Lam(k, _app2(g0, j, k)), range_list(N.zero))),
                sorts={"C": A},
            )
        )
    with ctx.focus():  # n = S(n0)
        n0, ih = ctx.intro(), ctx.intro()
        g0 = ctx.intro()
        hdiag, hanti = ctx.intro(), ctx.intro()
        rn = range_list(n0)
        rsn = range_list(N.succ(n0))
        outer_f = Lam(j, bigop[Nat, A](s.add, s.zero, Lam(k, _app2(g0, j, k)), rsn))
        ctx.rewrite(ctx.spec(b_succ, outer_f, n0))
        ctx.rewrite(ctx.spec(b_succ, Lam(k, _app2(g0, n0, k)), n0))
        # Expand inner sum for j < n0
        hinner = ctx.have(
            Eq(
                bigop[Nat, A](s.add, s.zero, outer_f, rn),
                s.add(
                    bigop[Nat, A](
                        s.add,
                        s.zero,
                        Lam(j, bigop[Nat, A](s.add, s.zero, Lam(k, _app2(g0, j, k)), rn)),
                        rn,
                    ),
                    bigop[Nat, A](s.add, s.zero, Lam(j, _app2(g0, j, n0)), rn),
                ),
            )
        )
        with ctx.focus():
            ctx.rewrite(
                ctx.spec(
                    ctx.mp(_spec(ctx, bigop_op, s.add, s.zero, sorts={"A": Nat, "B": A}), hcm),
                    Lam(j, bigop[Nat, A](s.add, s.zero, Lam(k, _app2(g0, j, k)), rn)),
                    Lam(j, _app2(g0, j, n0)),
                    rn,
                ),
                reverse=True,
            )
            ctx.apply(
                _spec(
                    ctx,
                    bigop_congr,
                    s.add,
                    s.zero,
                    outer_f,
                    Lam(
                        j,
                        s.add(
                            bigop[Nat, A](s.add, s.zero, Lam(k, _app2(g0, j, k)), rn),
                            _app2(g0, j, n0),
                        ),
                    ),
                    rn,
                    sorts={"A": Nat, "B": A},
                )
            )
            j0 = ctx.intro()
            ctx.intro()
            ctx.exact(ctx.spec(b_succ, Lam(k, _app2(g0, j0, k)), n0))
        ctx.rewrite(hinner)
        # IH gives the n0 × n0 double sum = 0
        hdiag_n0 = ctx.have(ForAll(j, NO.lt(j, n0) >> Eq(_app2(g0, j, j), s.zero)))
        with ctx.focus():
            j0 = ctx.intro()
            hj_lt = ctx.intro()
            ctx.exact(
                ctx.mp(
                    ctx.spec(hdiag, j0),
                    ctx.mp(
                        ctx.mp(_spec(ctx, NO.lt_trans, j0, n0, N.succ(n0)), hj_lt),
                        _spec(ctx, NO.lt_succ, n0),
                    ),
                )
            )
        hanti_n0 = ctx.have(
            ForAll(
                [j, k],
                NO.lt(j, n0)
                >> (NO.lt(k, n0) >> Eq(s.add(_app2(g0, j, k), _app2(g0, k, j)), s.zero)),
            )
        )
        with ctx.focus():
            j0, k0 = ctx.intro(), ctx.intro()
            hj_lt, hk_lt = ctx.intro(), ctx.intro()
            ctx.exact(
                ctx.mp(
                    ctx.mp(
                        ctx.spec(hanti, j0, k0),
                        ctx.mp(
                            ctx.mp(_spec(ctx, NO.lt_trans, j0, n0, N.succ(n0)), hj_lt),
                            _spec(ctx, NO.lt_succ, n0),
                        ),
                    ),
                    ctx.mp(
                        ctx.mp(_spec(ctx, NO.lt_trans, k0, n0, N.succ(n0)), hk_lt),
                        _spec(ctx, NO.lt_succ, n0),
                    ),
                )
            )
        ctx.rewrite(ctx.mp(ctx.mp(ctx.spec(ih, g0), hdiag_n0), hanti_n0))
        ctx.rewrite(ctx.mp(ctx.spec(hdiag, n0), _spec(ctx, NO.lt_succ, n0)))
        # Combine Σ G(j, n0) + Σ G(n0, j) = Σ (G(j, n0) + G(n0, j)) = 0
        hpair0 = ctx.have(
            Eq(
                s.add(
                    bigop[Nat, A](s.add, s.zero, Lam(j, _app2(g0, j, n0)), rn),
                    bigop[Nat, A](s.add, s.zero, Lam(k, _app2(g0, n0, k)), rn),
                ),
                s.zero,
            )
        )
        with ctx.focus():
            ctx.rewrite(
                ctx.spec(
                    ctx.mp(_spec(ctx, bigop_op, s.add, s.zero, sorts={"A": Nat, "B": A}), hcm),
                    Lam(j, _app2(g0, j, n0)),
                    Lam(k, _app2(g0, n0, k)),
                    rn,
                ),
                reverse=True,
            )
            P._bigop_zero_step(
                ctx, s.add, s.zero, hmon, Lam(j, s.add(_app2(g0, j, n0), _app2(g0, n0, j))), rn
            )
            j0 = ctx.intro()
            hj_mem = ctx.intro()
            hj_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, n0, j0)), hj_mem)
            ctx.exact(
                ctx.mp(
                    ctx.mp(
                        ctx.spec(hanti, j0, n0),
                        ctx.mp(
                            ctx.mp(_spec(ctx, NO.lt_trans, j0, n0, N.succ(n0)), hj_lt),
                            _spec(ctx, NO.lt_succ, n0),
                        ),
                    ),
                    _spec(ctx, NO.lt_succ, n0),
                )
            )
        ctx.exact(
            chain(
                ctx,
                ctx.ring_eq(
                    s.add(
                        s.add(s.zero, bigop[Nat, A](s.add, s.zero, Lam(j, _app2(g0, j, n0)), rn)),
                        s.add(bigop[Nat, A](s.add, s.zero, Lam(k, _app2(g0, n0, k)), rn), s.zero),
                    ),
                    s.add(
                        bigop[Nat, A](s.add, s.zero, Lam(j, _app2(g0, j, n0)), rn),
                        bigop[Nat, A](s.add, s.zero, Lam(k, _app2(g0, n0, k)), rn),
                    ),
                    using=hr,
                ),
                hpair0,
            )
        )


@matrix.theorem
def det_alt_adj() -> Prop:
    """If adjacent rows `r` and `S(r)` (`S(r) < n`) agree on `j < n`, then `det(n, M) = 0`."""
    return R.forall(
        ForAll(
            [n, r, M1],
            NO.lt(N.succ(r), n)
            >> (
                vec_eq_on(n, _app(M1, r), _app(M1, N.succ(r))) >> Eq(det(*_rops(R), n, M1), R.zero)
            ),
        )
    )


@matrix.proof(det_alt_adj)
def _prove_det_alt_adj(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    hcm = P._add_cm(ctx, hr)
    hmon = ctx.and_left(hcm)
    hcs = P._comm_semiring_of(ctx, s, hr)
    b_shift = ctx.mp(_spec(ctx, bigop_range_succ_shift, s.add, s.zero, sorts={"C": A}), hmon)

    ctx.induction()
    with ctx.focus():  # n = 0
        r0, _m = ctx.intro(), ctx.intro()
        hlt = ctx.intro()
        ctx.intro()
        ctx.exact(
            ctx.absurd(ctx.mp(_spec(ctx, NO.not_lt_zero, N.succ(r0)), hlt), ctx.goals[0].target)
        )
    with ctx.focus():  # n = S(n0)
        n0, ih = ctx.intro(), ctx.intro()
        r0, m0 = ctx.intro(), ctx.intro()
        hr_lt, hrow_eq = ctx.intro(), ctx.intro()
        heq0, hne0 = ctx.cases(ctx.thm(em, {EM_P: Eq(r0, N.zero)}))
        with (
            ctx.focus()
        ):  # r0 = 0: S(0) < S(n0) → n0 = S(m_dim), expand 2 levels and use bigop_antisym_zero!
            hn0_ne = ctx.have(_ne(n0, N.zero))
            with ctx.focus():
                hz = ctx.intro()
                h1 = ctx.subst(
                    heq0, hr_lt, (Var("_x", Nat), NO.lt(N.succ(Var("_x", Nat)), N.succ(n0)))
                )
                h2 = ctx.subst(hz, h1, (Var("_x", Nat), NO.lt(one_n, N.succ(Var("_x", Nat)))))
                ctx.exact(ctx.mp(_spec(ctx, NO.lt_irrefl, one_n), h2))
            md, hmd = M.succ_of_ne_zero(ctx, n0, hn0_ne)  # n0 = S(md)
            hrow01 = ctx.subst(
                heq0,
                hrow_eq,
                (
                    Var("_x", Nat),
                    vec_eq_on(
                        N.succ(n0), _app(m0, Var("_x", Nat)), _app(m0, N.succ(Var("_x", Nat)))
                    ),
                ),
            )
            ctx.rewrite(hmd)
            ctx.rewrite(s.use(ctx, det_succ, hr, N.succ(md), m0))
            dim = N.succ(N.succ(md))
            rdim = range_list(dim)

            # Define antisymmetric G(j, k):
            # if j = k then 0
            # else if j < k then (-1)^(j + pred(k)) · m0(0, j) · m0(1, k) · det(md, minor(minor(m0, 0, j), 0, pred(k)))
            # else (-1)^(j + k) · m0(0, j) · m0(1, k) · det(md, minor(minor(m0, 0, j), 0, k))
            def g_body(jv: Term, kv: Term) -> Term:
                t_lt = s.mul(
                    sign_pow(s.mul, s.one, s.neg, N.add(jv, M.pred(kv))),
                    s.mul(
                        _app(_app(m0, N.zero), jv),
                        s.mul(
                            _app(_app(m0, one_n), kv),
                            det(
                                *_rops(s),
                                md,
                                mat_minor(mat_minor(m0, N.zero, jv), N.zero, M.pred(kv)),
                            ),
                        ),
                    ),
                )
                t_gt = s.mul(
                    sign_pow(s.mul, s.one, s.neg, N.add(jv, kv)),
                    s.mul(
                        _app(_app(m0, N.zero), jv),
                        s.mul(
                            _app(_app(m0, one_n), kv),
                            det(*_rops(s), md, mat_minor(mat_minor(m0, N.zero, jv), N.zero, kv)),
                        ),
                    ),
                )
                return P._ite_nat(
                    A, M.eqb(jv, kv), s.zero, P._ite_nat(A, P._le_b(N.succ(jv), kv), t_lt, t_gt)
                )

            _gj, _gk = Var("_gj", Nat), Var("_gk", Nat)
            g_fn = Lam([_gj, _gk], g_body(_gj, _gk))
            # Show det(dim, m0) = Σ_{j < dim} Σ_{k < dim} G(j, k)
            _rk = Var("_rk", Nat)
            hrew = ctx.have(
                Eq(
                    bigop[Nat, A](
                        s.add,
                        s.zero,
                        Lam(
                            j,
                            s.mul(
                                sign_pow(s.mul, s.one, s.neg, j),
                                s.mul(
                                    _app(_app(m0, N.zero), j),
                                    det(*_rops(s), N.succ(md), mat_minor(m0, N.zero, j)),
                                ),
                            ),
                        ),
                        rdim,
                    ),
                    bigop[Nat, A](
                        s.add,
                        s.zero,
                        Lam(j, bigop[Nat, A](s.add, s.zero, Lam(_rk, _app2(g_fn, j, _rk)), rdim)),
                        rdim,
                    ),
                )
            )
            with ctx.focus():
                ctx.apply(
                    _spec(
                        ctx,
                        bigop_congr,
                        s.add,
                        s.zero,
                        Lam(
                            j,
                            s.mul(
                                sign_pow(s.mul, s.one, s.neg, j),
                                s.mul(
                                    _app(_app(m0, N.zero), j),
                                    det(*_rops(s), N.succ(md), mat_minor(m0, N.zero, j)),
                                ),
                            ),
                        ),
                        Lam(j, bigop[Nat, A](s.add, s.zero, Lam(_rk, _app2(g_fn, j, _rk)), rdim)),
                        rdim,
                        sorts={"A": Nat, "B": A},
                    )
                )
                j0 = ctx.intro()
                hj_mem = ctx.intro()
                hj_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, dim, j0)), hj_mem)
                ctx.rewrite(s.use(ctx, det_succ, hr, md, mat_minor(m0, N.zero, j0)))
                # Distribute (-1)^j0 · m0(0, j0) into inner sum over range(S(md))
                coeff_j = s.mul(sign_pow(s.mul, s.one, s.neg, j0), _app(_app(m0, N.zero), j0))
                inner_det = Lam(
                    j,
                    s.mul(
                        sign_pow(s.mul, s.one, s.neg, j),
                        s.mul(
                            _app(_app(mat_minor(m0, N.zero, j0), N.zero), j),
                            det(*_rops(s), md, mat_minor(mat_minor(m0, N.zero, j0), N.zero, j)),
                        ),
                    ),
                )
                ctx.rewrite(
                    ctx.ring_eq(
                        s.mul(
                            sign_pow(s.mul, s.one, s.neg, j0),
                            s.mul(
                                _app(_app(m0, N.zero), j0),
                                bigop[Nat, A](s.add, s.zero, inner_det, range_list(N.succ(md))),
                            ),
                        ),
                        s.mul(
                            coeff_j, bigop[Nat, A](s.add, s.zero, inner_det, range_list(N.succ(md)))
                        ),
                        using=hr,
                    )
                )
                ctx.rewrite(
                    ctx.spec(
                        ctx.mp(_spec(ctx, BN.bigop_mul_left, *s.ops[:4], sorts={"A": A}), hcs),
                        coeff_j,
                        inner_det,
                        range_list(N.succ(md)),
                    )
                )
                # Split both range(S(md)) and range(dim) at j0!
                # Since j0 < S(S(md)), j0 ≤ S(md), so ∃d_j. j0 + d_j = S(md) and j0 + S(d_j) = dim
                hj_le_sm = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, j0, N.succ(md)), hj_lt)
                d_j, hd_j = ctx.obtain(hj_le_sm)  # j0 + d_j = S(md)
                ctx.trans(
                    ctx.congr(ctx.symm(hd_j), (Var("_x", Nat), N.succ(Var("_x", Nat)))),
                    ctx.symm(_spec(ctx, N.add_succ, j0, d_j)),
                )
                f_lhs = Lam(_rk, s.mul(coeff_j, _app(inner_det, _rk)))
                f_rhs = Lam(_rk, _app2(g_fn, j0, _rk))
                # Note bigop_mul_left produces binder `k1` (or `k`), so match via bigop_congr or exact trans
                ctx.rewrite(hd_j, reverse=True)
                ctx.rewrite(_spec(ctx, N.add_succ, j0, d_j), reverse=True)
                # Use trans with bigop_range_add directly (alpha-equivalence!)
                hl_split = ctx.spec(
                    ctx.mp(_spec(ctx, P.bigop_range_add, s.add, s.zero, sorts={"A": A}), hcm),
                    j0,
                    d_j,
                    f_lhs,
                )
                hr_split = ctx.spec(
                    ctx.mp(_spec(ctx, P.bigop_range_add, s.add, s.zero, sorts={"A": A}), hcm),
                    j0,
                    N.succ(d_j),
                    f_rhs,
                )
                ctx.rewrite(hl_split)
                ctx.rewrite(hr_split)
                # Peel k = j0 off right tail via bigop_range_succ_shift (it's G(j0, j0) = 0!)
                ctx.rewrite(
                    ctx.spec(
                        b_shift, Lam(Var("t", Nat), _app(f_rhs, N.add(j0, Var("t", Nat)))), d_j
                    )
                )
                ctx.rewrite(_spec(ctx, N.add_zero, j0))
                _im, _iih = Var("_im", Nat), Var("_iih", A)
                # G(j0, j0) = 0
                hgg0 = ctx.have(Eq(_app2(g_fn, j0, j0), s.zero))
                with ctx.focus():
                    ctx.rewrite(_spec(ctx, M.eqb_self, j0))
                    ctx.exact(
                        _spec(
                            ctx,
                            _nat_rec_succ,
                            P._ite_nat(
                                A,
                                P._le_b(N.succ(j0), j0),
                                s.mul(
                                    sign_pow(s.mul, s.one, s.neg, N.add(j0, M.pred(j0))),
                                    s.mul(
                                        _app(_app(m0, N.zero), j0),
                                        s.mul(
                                            _app(_app(m0, one_n), j0),
                                            det(
                                                *_rops(s),
                                                md,
                                                mat_minor(
                                                    mat_minor(m0, N.zero, j0), N.zero, M.pred(j0)
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                                s.mul(
                                    sign_pow(s.mul, s.one, s.neg, N.add(j0, j0)),
                                    s.mul(
                                        _app(_app(m0, N.zero), j0),
                                        s.mul(
                                            _app(_app(m0, one_n), j0),
                                            det(
                                                *_rops(s),
                                                md,
                                                mat_minor(mat_minor(m0, N.zero, j0), N.zero, j0),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                            Lam([_im, _iih], s.zero),
                            N.zero,
                            sorts={"R": A},
                        )
                    )
                ctx.rewrite(hgg0)
                # Helper: (-1)^a · (-1)^b = (-1)^(a + b)
                hsign_add = ctx.have(
                    ForAll(
                        [i, k],
                        Eq(
                            s.mul(
                                sign_pow(s.mul, s.one, s.neg, i), sign_pow(s.mul, s.one, s.neg, k)
                            ),
                            sign_pow(s.mul, s.one, s.neg, N.add(i, k)),
                        ),
                    )
                )
                with ctx.focus():
                    ctx.induction()
                    with ctx.focus():
                        k1 = ctx.intro()
                        ctx.rewrite(_spec(ctx, N.zero_add, k1))
                        ctx.rewrite(
                            _spec(ctx, BN.cpow_zero, s.mul, s.one, s.neg(s.one), sorts={"A": A})
                        )
                        ctx.ring(using=hr)
                    with ctx.focus():
                        i1, ihi = ctx.intro(), ctx.intro()
                        k1 = ctx.intro()
                        ctx.rewrite(_spec(ctx, N.succ_add, i1, k1))
                        ctx.rewrite(
                            _spec(ctx, BN.cpow_succ, s.mul, s.one, s.neg(s.one), i1, sorts={"A": A})
                        )
                        ctx.rewrite(
                            _spec(
                                ctx,
                                BN.cpow_succ,
                                s.mul,
                                s.one,
                                s.neg(s.one),
                                N.add(i1, k1),
                                sorts={"A": A},
                            )
                        )
                        ctx.rewrite(ctx.spec(ihi, k1), reverse=True)
                        ctx.ring(using=hr)
                # Part A: range(j0) (k < j0)
                hpart_a = ctx.have(
                    Eq(
                        bigop[Nat, A](s.add, s.zero, f_lhs, range_list(j0)),
                        bigop[Nat, A](s.add, s.zero, f_rhs, range_list(j0)),
                    )
                )
                with ctx.focus():
                    ctx.apply(
                        _spec(
                            ctx,
                            bigop_congr,
                            s.add,
                            s.zero,
                            f_lhs,
                            f_rhs,
                            range_list(j0),
                            sorts={"A": Nat, "B": A},
                        )
                    )
                    k0 = ctx.intro()
                    hk_mem = ctx.intro()
                    hk_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, j0, k0)), hk_mem)
                    hj_ne_k = ctx.have(_ne(j0, k0))
                    with ctx.focus():
                        he = ctx.intro()
                        ctx.exact(
                            ctx.mp(
                                _spec(ctx, NO.lt_irrefl, j0),
                                ctx.subst(
                                    ctx.symm(he), hk_lt, (Var("_x", Nat), NO.lt(Var("_x", Nat), j0))
                                ),
                            )
                        )
                    ctx.rewrite(_spec(ctx, skip_zero, N.zero))
                    ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, j0, k0), hk_lt))
                    ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, j0, k0), hj_ne_k))
                    # Evaluate outer ite_nat(0, ...) and inner ite_nat(le_b(S(j0), k0), ...) since k0 < S(j0)
                    hk_lt_sj = ctx.mp(
                        ctx.mp(_spec(ctx, NO.lt_trans, k0, j0, N.succ(j0)), hk_lt),
                        _spec(ctx, NO.lt_succ, j0),
                    )
                    ctx.rewrite(
                        ctx.mp(
                            _spec(
                                ctx,
                                P.ite_nat_le_false,
                                N.succ(j0),
                                k0,
                                s.mul(
                                    sign_pow(s.mul, s.one, s.neg, N.add(j0, M.pred(k0))),
                                    s.mul(
                                        _app(_app(m0, N.zero), j0),
                                        s.mul(
                                            _app(_app(m0, one_n), k0),
                                            det(
                                                *_rops(s),
                                                md,
                                                mat_minor(
                                                    mat_minor(m0, N.zero, j0), N.zero, M.pred(k0)
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                                s.mul(
                                    sign_pow(s.mul, s.one, s.neg, N.add(j0, k0)),
                                    s.mul(
                                        _app(_app(m0, N.zero), j0),
                                        s.mul(
                                            _app(_app(m0, one_n), k0),
                                            det(
                                                *_rops(s),
                                                md,
                                                mat_minor(mat_minor(m0, N.zero, j0), N.zero, k0),
                                            ),
                                        ),
                                    ),
                                ),
                                sorts={"A": A},
                            ),
                            hk_lt_sj,
                        )
                    )
                    ctx.rewrite(
                        _spec(
                            ctx,
                            _nat_rec_zero,
                            s.mul(
                                sign_pow(s.mul, s.one, s.neg, N.add(j0, k0)),
                                s.mul(
                                    _app(_app(m0, N.zero), j0),
                                    s.mul(
                                        _app(_app(m0, one_n), k0),
                                        det(
                                            *_rops(s),
                                            md,
                                            mat_minor(mat_minor(m0, N.zero, j0), N.zero, k0),
                                        ),
                                    ),
                                ),
                            ),
                            Lam([_im, _iih], s.zero),
                            sorts={"R": A},
                        )
                    )
                    ctx.rewrite(ctx.spec(hsign_add, j0, k0), reverse=True)
                    ctx.ring(using=hr)
                # Part B: range(d_j) (t -> j0 + t vs j0 + S(t))
                hpart_b = ctx.have(
                    Eq(
                        bigop[Nat, A](
                            s.add,
                            s.zero,
                            Lam(Var("t", Nat), _app(f_lhs, N.add(j0, Var("t", Nat)))),
                            range_list(d_j),
                        ),
                        bigop[Nat, A](
                            s.add,
                            s.zero,
                            Lam(_rk, _app(f_rhs, N.add(j0, N.succ(_rk)))),
                            range_list(d_j),
                        ),
                    )
                )
                with ctx.focus():
                    ctx.apply(
                        _spec(
                            ctx,
                            bigop_congr,
                            s.add,
                            s.zero,
                            Lam(Var("t", Nat), _app(f_lhs, N.add(j0, Var("t", Nat)))),
                            Lam(_rk, _app(f_rhs, N.add(j0, N.succ(_rk)))),
                            range_list(d_j),
                            sorts={"A": Nat, "B": A},
                        )
                    )
                    t0 = ctx.intro()
                    ctx.intro()
                    hj_le_jt = ctx.have(NO.le(j0, N.add(j0, t0)))
                    with ctx.focus():
                        ctx.exists(t0)
                        ctx.rfl()
                    hj_lt_jst = ctx.have(NO.lt(j0, N.add(j0, N.succ(t0))))
                    with ctx.focus():
                        ctx.exists(t0)
                        ctx.ring()
                    hj_ne_jst = ctx.have(_ne(j0, N.add(j0, N.succ(t0))))
                    with ctx.focus():
                        he = ctx.intro()
                        ctx.exact(
                            ctx.mp(
                                _spec(ctx, NO.lt_irrefl, j0),
                                ctx.subst(
                                    ctx.symm(he),
                                    hj_lt_jst,
                                    (Var("_x", Nat), NO.lt(j0, Var("_x", Nat))),
                                ),
                            )
                        )
                    hpred_eq = ctx.trans(
                        ctx.congr(
                            _spec(ctx, N.add_succ, j0, t0), (Var("_x", Nat), M.pred(Var("_x", Nat)))
                        ),
                        _spec(ctx, M.pred_succ, N.add(j0, t0)),
                    )
                    ctx.rewrite(_spec(ctx, skip_zero, N.zero))
                    ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, j0, N.add(j0, t0)), hj_le_jt))
                    ctx.rewrite(_spec(ctx, N.add_succ, j0, t0), reverse=True)
                    ctx.rewrite(
                        ctx.mp(_spec(ctx, M.eqb_of_ne, j0, N.add(j0, N.succ(t0))), hj_ne_jst)
                    )
                    ctx.rewrite(
                        ctx.mp(
                            _spec(
                                ctx,
                                P.ite_nat_le_true,
                                N.succ(j0),
                                N.add(j0, N.succ(t0)),
                                s.mul(
                                    sign_pow(
                                        s.mul,
                                        s.one,
                                        s.neg,
                                        N.add(j0, M.pred(N.add(j0, N.succ(t0)))),
                                    ),
                                    s.mul(
                                        _app(_app(m0, N.zero), j0),
                                        s.mul(
                                            _app(_app(m0, one_n), N.add(j0, N.succ(t0))),
                                            det(
                                                *_rops(s),
                                                md,
                                                mat_minor(
                                                    mat_minor(m0, N.zero, j0),
                                                    N.zero,
                                                    M.pred(N.add(j0, N.succ(t0))),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                                s.mul(
                                    sign_pow(s.mul, s.one, s.neg, N.add(j0, N.add(j0, N.succ(t0)))),
                                    s.mul(
                                        _app(_app(m0, N.zero), j0),
                                        s.mul(
                                            _app(_app(m0, one_n), N.add(j0, N.succ(t0))),
                                            det(
                                                *_rops(s),
                                                md,
                                                mat_minor(
                                                    mat_minor(m0, N.zero, j0),
                                                    N.zero,
                                                    N.add(j0, N.succ(t0)),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                                sorts={"A": A},
                            ),
                            hj_lt_jst,
                        )
                    )
                    ctx.rewrite(
                        _spec(
                            ctx,
                            _nat_rec_zero,
                            s.mul(
                                sign_pow(
                                    s.mul, s.one, s.neg, N.add(j0, M.pred(N.add(j0, N.succ(t0))))
                                ),
                                s.mul(
                                    _app(_app(m0, N.zero), j0),
                                    s.mul(
                                        _app(_app(m0, one_n), N.add(j0, N.succ(t0))),
                                        det(
                                            *_rops(s),
                                            md,
                                            mat_minor(
                                                mat_minor(m0, N.zero, j0),
                                                N.zero,
                                                M.pred(N.add(j0, N.succ(t0))),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                            Lam([_im, _iih], s.zero),
                            sorts={"R": A},
                        )
                    )
                    ctx.rewrite(hpred_eq)
                    ctx.rewrite(ctx.spec(hsign_add, j0, N.add(j0, t0)), reverse=True)
                    ctx.ring(using=hr)
                ctx.rewrite(hpart_a)
                ctx.rewrite(hpart_b)
                ctx.ring(using=hr)

            ctx.rewrite(hrew)
            ctx.apply(s.use(ctx, bigop_antisym_zero, hr, dim, g_fn))
            with ctx.focus():  # diagonal G(j, j) = 0
                j0 = ctx.intro()
                ctx.intro()
                _im, _iih = Var("_im", Nat), Var("_iih", A)
                ctx.rewrite(_spec(ctx, M.eqb_self, j0))
                ctx.exact(
                    _spec(
                        ctx,
                        _nat_rec_succ,
                        P._ite_nat(
                            A,
                            P._le_b(N.succ(j0), j0),
                            s.mul(
                                sign_pow(s.mul, s.one, s.neg, N.add(j0, M.pred(j0))),
                                s.mul(
                                    _app(_app(m0, N.zero), j0),
                                    s.mul(
                                        _app(_app(m0, one_n), j0),
                                        det(
                                            *_rops(s),
                                            md,
                                            mat_minor(
                                                mat_minor(m0, N.zero, j0), N.zero, M.pred(j0)
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                            s.mul(
                                sign_pow(s.mul, s.one, s.neg, N.add(j0, j0)),
                                s.mul(
                                    _app(_app(m0, N.zero), j0),
                                    s.mul(
                                        _app(_app(m0, one_n), j0),
                                        det(
                                            *_rops(s),
                                            md,
                                            mat_minor(mat_minor(m0, N.zero, j0), N.zero, j0),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                        Lam([_im, _iih], s.zero),
                        N.zero,
                        sorts={"R": A},
                    )
                )
            with ctx.focus():  # antisymmetry G(j, k) + G(k, j) = 0
                j0, k0 = ctx.intro(), ctx.intro()
                hj_lt, hk_lt = ctx.intro(), ctx.intro()
                _im, _iih = Var("_im", Nat), Var("_iih", A)

                # Helper for j < k
                def _prove_lt_pair(
                    a_n: Term, b_n: Term, ha_lt: Fact, hb_lt: Fact, hab_lt: Fact
                ) -> Fact:
                    h = ctx.have(Eq(s.add(_app2(g_fn, a_n, b_n), _app2(g_fn, b_n, a_n)), s.zero))
                    with ctx.focus():
                        hne_ab = ctx.have(_ne(a_n, b_n))
                        with ctx.focus():
                            he = ctx.intro()
                            ctx.exact(
                                ctx.mp(
                                    _spec(ctx, NO.lt_irrefl, b_n),
                                    ctx.subst(
                                        he, hab_lt, (Var("_x", Nat), NO.lt(Var("_x", Nat), b_n))
                                    ),
                                )
                            )
                        hne_ba = ctx.have(_ne(b_n, a_n))
                        with ctx.focus():
                            he = ctx.intro()
                            ctx.exact(ctx.mp(hne_ab, ctx.symm(he)))
                        ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, a_n, b_n), hne_ab))
                        ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, b_n, a_n), hne_ba))
                        ha_lt_sb = ctx.mp(
                            ctx.mp(_spec(ctx, NO.lt_trans, a_n, b_n, N.succ(b_n)), hab_lt),
                            _spec(ctx, NO.lt_succ, b_n),
                        )
                        t_ab = s.mul(
                            sign_pow(s.mul, s.one, s.neg, N.add(a_n, M.pred(b_n))),
                            s.mul(
                                _app(_app(m0, N.zero), a_n),
                                s.mul(
                                    _app(_app(m0, one_n), b_n),
                                    det(
                                        *_rops(s),
                                        md,
                                        mat_minor(mat_minor(m0, N.zero, a_n), N.zero, M.pred(b_n)),
                                    ),
                                ),
                            ),
                        )
                        t_ba = s.mul(
                            sign_pow(s.mul, s.one, s.neg, N.add(b_n, a_n)),
                            s.mul(
                                _app(_app(m0, N.zero), b_n),
                                s.mul(
                                    _app(_app(m0, one_n), a_n),
                                    det(
                                        *_rops(s),
                                        md,
                                        mat_minor(mat_minor(m0, N.zero, b_n), N.zero, a_n),
                                    ),
                                ),
                            ),
                        )
                        ctx.rewrite(
                            ctx.mp(
                                _spec(
                                    ctx,
                                    P.ite_nat_le_true,
                                    N.succ(a_n),
                                    b_n,
                                    t_ab,
                                    s.mul(
                                        sign_pow(s.mul, s.one, s.neg, N.add(a_n, b_n)),
                                        s.mul(
                                            _app(_app(m0, N.zero), a_n),
                                            s.mul(
                                                _app(_app(m0, one_n), b_n),
                                                det(
                                                    *_rops(s),
                                                    md,
                                                    mat_minor(
                                                        mat_minor(m0, N.zero, a_n), N.zero, b_n
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                    sorts={"A": A},
                                ),
                                hab_lt,
                            )
                        )
                        ctx.rewrite(
                            ctx.mp(
                                _spec(
                                    ctx,
                                    P.ite_nat_le_false,
                                    N.succ(b_n),
                                    a_n,
                                    s.mul(
                                        sign_pow(s.mul, s.one, s.neg, N.add(b_n, M.pred(a_n))),
                                        s.mul(
                                            _app(_app(m0, N.zero), b_n),
                                            s.mul(
                                                _app(_app(m0, one_n), a_n),
                                                det(
                                                    *_rops(s),
                                                    md,
                                                    mat_minor(
                                                        mat_minor(m0, N.zero, b_n),
                                                        N.zero,
                                                        M.pred(a_n),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                    t_ba,
                                    sorts={"A": A},
                                ),
                                ha_lt_sb,
                            )
                        )
                        ctx.rewrite(
                            _spec(
                                ctx, _nat_rec_zero, t_ab, Lam([_im, _iih], s.zero), sorts={"R": A}
                            )
                        )
                        ctx.rewrite(
                            _spec(
                                ctx, _nat_rec_zero, t_ba, Lam([_im, _iih], s.zero), sorts={"R": A}
                            )
                        )
                        # Equal minors via skip_comm_lt!
                        hmin_eq = ctx.have(
                            mat_eq_on(
                                md,
                                md,
                                mat_minor(mat_minor(m0, N.zero, a_n), N.zero, M.pred(b_n)),
                                mat_minor(mat_minor(m0, N.zero, b_n), N.zero, a_n),
                            )
                        )
                        with ctx.focus():
                            _ri, ci = ctx.intro(), ctx.intro()
                            ctx.intro()
                            ctx.intro()
                            ctx.rewrite(ctx.mp(_spec(ctx, skip_comm_lt, a_n, b_n, ci), hab_lt))
                            ctx.rfl()
                        ctx.rewrite(
                            ctx.mp(
                                s.use(
                                    ctx,
                                    det_congr,
                                    hr,
                                    md,
                                    mat_minor(mat_minor(m0, N.zero, a_n), N.zero, M.pred(b_n)),
                                    mat_minor(mat_minor(m0, N.zero, b_n), N.zero, a_n),
                                ),
                                hmin_eq,
                            )
                        )
                        # Row 0 = Row 1 at a_n and b_n
                        hrow01_d = ctx.subst(
                            hmd,
                            hrow01,
                            (
                                Var("_x", Nat),
                                vec_eq_on(
                                    N.succ(Var("_x", Nat)), _app(m0, N.zero), _app(m0, one_n)
                                ),
                            ),
                        )
                        ctx.rewrite(ctx.mp(ctx.spec(hrow01_d, a_n), ha_lt))
                        ctx.rewrite(ctx.mp(ctx.spec(hrow01_d, b_n), hb_lt))
                        # b_n + a_n = S(a_n + pred(b_n))
                        hb_ne0 = ctx.have(_ne(b_n, N.zero))
                        with ctx.focus():
                            hz = ctx.intro()
                            ctx.exact(
                                ctx.mp(
                                    _spec(ctx, NO.not_lt_zero, a_n),
                                    ctx.subst(
                                        hz, hab_lt, (Var("_x", Nat), NO.lt(a_n, Var("_x", Nat)))
                                    ),
                                )
                            )
                        bp, hbp = M.succ_of_ne_zero(ctx, b_n, hb_ne0)
                        hba_s = chain(
                            ctx,
                            _spec(ctx, N.add_comm, b_n, a_n),
                            ctx.congr(hbp, (Var("_x", Nat), N.add(a_n, Var("_x", Nat)))),
                            _spec(ctx, N.add_succ, a_n, bp),
                            ctx.congr(
                                ctx.symm(_spec(ctx, M.pred_succ, bp)),
                                (Var("_x", Nat), N.succ(N.add(a_n, Var("_x", Nat)))),
                            ),
                            ctx.congr(
                                ctx.symm(hbp),
                                (Var("_x", Nat), N.succ(N.add(a_n, M.pred(Var("_x", Nat))))),
                            ),
                        )
                        ctx.rewrite(hba_s)
                        ctx.rewrite(
                            _spec(
                                ctx,
                                BN.cpow_succ,
                                s.mul,
                                s.one,
                                s.neg(s.one),
                                N.add(a_n, M.pred(b_n)),
                                sorts={"A": A},
                            )
                        )
                        ctx.ring(using=hr)
                    return h

                h1, h2 = ctx.cases(_spec(ctx, NO.le_total, j0, k0))
                with ctx.focus():
                    hlt_jk, heq_jk = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, j0, k0), h1))
                    with ctx.focus():
                        ctx.exact(_prove_lt_pair(j0, k0, hj_lt, hk_lt, hlt_jk))
                    with ctx.focus():
                        ctx.rewrite(heq_jk)
                        ctx.rewrite(_spec(ctx, M.eqb_self, k0))
                        ctx.rewrite(
                            _spec(
                                ctx,
                                _nat_rec_succ,
                                P._ite_nat(
                                    A,
                                    P._le_b(N.succ(k0), k0),
                                    s.mul(
                                        sign_pow(s.mul, s.one, s.neg, N.add(k0, M.pred(k0))),
                                        s.mul(
                                            _app(_app(m0, N.zero), k0),
                                            s.mul(
                                                _app(_app(m0, one_n), k0),
                                                det(
                                                    *_rops(s),
                                                    md,
                                                    mat_minor(
                                                        mat_minor(m0, N.zero, k0),
                                                        N.zero,
                                                        M.pred(k0),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                    s.mul(
                                        sign_pow(s.mul, s.one, s.neg, N.add(k0, k0)),
                                        s.mul(
                                            _app(_app(m0, N.zero), k0),
                                            s.mul(
                                                _app(_app(m0, one_n), k0),
                                                det(
                                                    *_rops(s),
                                                    md,
                                                    mat_minor(
                                                        mat_minor(m0, N.zero, k0), N.zero, k0
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                                Lam([_im, _iih], s.zero),
                                N.zero,
                                sorts={"R": A},
                            )
                        )
                        ctx.ring(using=hr)
                with ctx.focus():
                    hlt_kj, heq_kj = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, k0, j0), h2))
                    with ctx.focus():
                        ctx.exact(
                            ctx.trans(
                                ctx.ring_eq(
                                    s.add(_app2(g_fn, j0, k0), _app2(g_fn, k0, j0)),
                                    s.add(_app2(g_fn, k0, j0), _app2(g_fn, j0, k0)),
                                    using=hr,
                                ),
                                _prove_lt_pair(k0, j0, hk_lt, hj_lt, hlt_kj),
                            )
                        )
                    with ctx.focus():
                        ctx.rewrite(heq_kj)
                        ctx.rewrite(_spec(ctx, M.eqb_self, j0))
                        ctx.rewrite(
                            _spec(
                                ctx,
                                _nat_rec_succ,
                                P._ite_nat(
                                    A,
                                    P._le_b(N.succ(j0), j0),
                                    s.mul(
                                        sign_pow(s.mul, s.one, s.neg, N.add(j0, M.pred(j0))),
                                        s.mul(
                                            _app(_app(m0, N.zero), j0),
                                            s.mul(
                                                _app(_app(m0, one_n), j0),
                                                det(
                                                    *_rops(s),
                                                    md,
                                                    mat_minor(
                                                        mat_minor(m0, N.zero, j0),
                                                        N.zero,
                                                        M.pred(j0),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                    s.mul(
                                        sign_pow(s.mul, s.one, s.neg, N.add(j0, j0)),
                                        s.mul(
                                            _app(_app(m0, N.zero), j0),
                                            s.mul(
                                                _app(_app(m0, one_n), j0),
                                                det(
                                                    *_rops(s),
                                                    md,
                                                    mat_minor(
                                                        mat_minor(m0, N.zero, j0), N.zero, j0
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                                Lam([_im, _iih], s.zero),
                                N.zero,
                                sorts={"R": A},
                            )
                        )
                        ctx.ring(using=hr)
        with ctx.focus():  # r0 = S(r_p): apply IH to every minor!
            r_p, hr_eq = M.succ_of_ne_zero(ctx, r0, hne0)
            hrp_lt = ctx.mp(
                _spec(ctx, NO.le_of_succ_le_succ, N.succ(N.succ(r_p)), n0),
                ctx.subst(
                    hr_eq, hr_lt, (Var("_x", Nat), NO.lt(N.succ(Var("_x", Nat)), N.succ(n0)))
                ),
            )
            ctx.rewrite(s.use(ctx, det_succ, hr, n0, m0))
            f0 = Lam(
                j,
                s.mul(
                    sign_pow(s.mul, s.one, s.neg, j),
                    s.mul(_app(_app(m0, N.zero), j), det(*_rops(s), n0, mat_minor(m0, N.zero, j))),
                ),
            )
            P._bigop_zero_step(ctx, s.add, s.zero, hmon, f0, range_list(N.succ(n0)))
            j0 = ctx.intro()
            ctx.intro()
            hmin_eq = ctx.have(
                vec_eq_on(
                    n0,
                    _app(mat_minor(m0, N.zero, j0), r_p),
                    _app(mat_minor(m0, N.zero, j0), N.succ(r_p)),
                )
            )
            with ctx.focus():
                c0 = ctx.intro()
                hc_lt = ctx.intro()
                ctx.rewrite(_spec(ctx, skip_zero, r_p))
                ctx.rewrite(_spec(ctx, skip_zero, N.succ(r_p)))
                ctx.rewrite(hr_eq, reverse=True)
                ctx.exact(
                    ctx.mp(
                        ctx.spec(hrow_eq, skip_idx(j0, c0)),
                        ctx.mp(_spec(ctx, skip_lt_bound, n0, j0, c0), hc_lt),
                    )
                )
            ctx.rewrite(
                ctx.mp(ctx.mp(ctx.spec(ih, r_p, mat_minor(m0, N.zero, j0)), hrp_lt), hmin_eq)
            )
            ctx.ring(using=hr)


@matrix.theorem
def det_swap_adj() -> Prop:
    """Swapping adjacent rows `r` and `S(r)` (`S(r) < n`) negates `det`."""
    return R.forall(
        ForAll(
            [n, r, M1],
            NO.lt(N.succ(r), n)
            >> Eq(
                det(*_rops(R), n, mat_swap_rows(A, M1, r, N.succ(r))), R.neg(det(*_rops(R), n, M1))
            ),
        )
    )


@matrix.proof(det_swap_adj)
def _prove_det_swap_adj(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    n0, r0, m0 = ctx.intro(), ctx.intro(), ctx.intro()
    hsr_lt = ctx.intro()
    hr_lt = ctx.mp(
        ctx.mp(_spec(ctx, NO.lt_trans, r0, N.succ(r0), n0), _spec(ctx, NO.lt_succ, r0)), hsr_lt
    )
    u0 = _app(m0, r0)
    v0 = _app(m0, N.succ(r0))
    uv = vec_add(s.add, u0, v0)
    # Build M_uv with both row r0 and row S(r0) set to u0 + v0
    m_base = mat_set_row(A, m0, r0, uv)
    m_both = mat_set_row(A, m_base, N.succ(r0), uv)

    # det(n0, m_both) = 0 by det_alt_adj
    hboth0 = ctx.have(Eq(det(*_rops(s), n0, m_both), s.zero))
    with ctx.focus():
        ctx.apply(ctx.mp(s.use(ctx, det_alt_adj, hr, n0, r0, m_both), hsr_lt))
        c0 = ctx.intro()
        ctx.intro()
        hr_ne = ctx.have(_ne(r0, N.succ(r0)))
        with ctx.focus():
            he = ctx.intro()
            ctx.exact(
                ctx.mp(
                    _spec(ctx, NO.lt_irrefl, r0),
                    ctx.subst(
                        ctx.symm(he),
                        _spec(ctx, NO.lt_succ, r0),
                        (Var("_x", Nat), NO.lt(r0, Var("_x", Nat))),
                    ),
                )
            )
        ctx.rewrite(
            ctx.congr(
                LA._ite_ne(ctx, VA, r0, N.succ(r0), uv, _app(m_base, r0), hr_ne),
                (Var("_f", VA), _app(Var("_f", VA), c0)),
            )
        )
        ctx.rewrite(
            ctx.congr(
                LA._ite_eq(ctx, VA, r0, r0, uv, _app(m0, r0), ctx.refl(r0)),
                (Var("_f", VA), _app(Var("_f", VA), c0)),
            )
        )
        ctx.rewrite(
            ctx.congr(
                LA._ite_eq(
                    ctx,
                    VA,
                    N.succ(r0),
                    N.succ(r0),
                    uv,
                    _app(m_base, N.succ(r0)),
                    ctx.refl(N.succ(r0)),
                ),
                (Var("_f", VA), _app(Var("_f", VA), c0)),
            )
        )
        ctx.rfl()

    # Expand m_both linearly in row S(r0), then in row r0:
    # 0 = det(u, u) + det(v, u) + det(u, v) + det(v, v) = 0 + det(swap) + det(m0) + 0!
    def _lin_add(mat_x: Term, row_idx: Term, hlt_idx: Fact, rx: Term, ry: Term) -> Fact:
        h1 = ctx.mp(
            s.use(ctx, det_row_linear, hr, n0, row_idx, mat_x, s.one, s.one, rx, ry), hlt_idx
        )
        h2 = ctx.have(
            mat_eq_on(
                n0,
                n0,
                mat_set_row(A, mat_x, row_idx, vec_add(s.add, rx, ry)),
                mat_set_row(
                    A,
                    mat_x,
                    row_idx,
                    vec_add(s.add, vec_smul(s.mul, s.one, rx), vec_smul(s.mul, s.one, ry)),
                ),
            )
        )
        with ctx.focus():
            ri, ci = ctx.intro(), ctx.intro()
            ctx.intro()
            ctx.intro()
            heq, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, row_idx)}))
            with ctx.focus():
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_eq(
                            ctx, VA, ri, row_idx, vec_add(s.add, rx, ry), _app(mat_x, ri), heq
                        ),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_eq(
                            ctx,
                            VA,
                            ri,
                            row_idx,
                            vec_add(s.add, vec_smul(s.mul, s.one, rx), vec_smul(s.mul, s.one, ry)),
                            _app(mat_x, ri),
                            heq,
                        ),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.ring(using=hr)
            with ctx.focus():
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_ne(
                            ctx, VA, ri, row_idx, vec_add(s.add, rx, ry), _app(mat_x, ri), hne
                        ),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_ne(
                            ctx,
                            VA,
                            ri,
                            row_idx,
                            vec_add(s.add, vec_smul(s.mul, s.one, rx), vec_smul(s.mul, s.one, ry)),
                            _app(mat_x, ri),
                            hne,
                        ),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rfl()
        return chain(
            ctx,
            ctx.mp(
                s.use(
                    ctx,
                    det_congr,
                    hr,
                    n0,
                    mat_set_row(A, mat_x, row_idx, vec_add(s.add, rx, ry)),
                    mat_set_row(
                        A,
                        mat_x,
                        row_idx,
                        vec_add(s.add, vec_smul(s.mul, s.one, rx), vec_smul(s.mul, s.one, ry)),
                    ),
                ),
                h2,
            ),
            h1,
            ctx.ring_eq(
                s.add(
                    s.mul(s.one, det(*_rops(s), n0, mat_set_row(A, mat_x, row_idx, rx))),
                    s.mul(s.one, det(*_rops(s), n0, mat_set_row(A, mat_x, row_idx, ry))),
                ),
                s.add(
                    det(*_rops(s), n0, mat_set_row(A, mat_x, row_idx, rx)),
                    det(*_rops(s), n0, mat_set_row(A, mat_x, row_idx, ry)),
                ),
                using=hr,
            ),
        )

    def _pair_mat(rx: Term, ry: Term) -> Term:
        return mat_set_row(A, mat_set_row(A, m0, N.succ(r0), ry), r0, rx)

    def _swap_set_order(rx: Term, ry: Term) -> Fact:
        m_a = mat_set_row(A, mat_set_row(A, m0, r0, rx), N.succ(r0), ry)
        m_b = _pair_mat(rx, ry)
        h = ctx.have(mat_eq_on(n0, n0, m_a, m_b))
        with ctx.focus():
            ri, ci = ctx.intro(), ctx.intro()
            ctx.intro()
            ctx.intro()
            he1, hne1 = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, N.succ(r0))}))
            with ctx.focus():
                hne_r = ctx.have(_ne(ri, r0))
                with ctx.focus():
                    he = ctx.intro()
                    hbad = ctx.trans(ctx.symm(he), he1)
                    ctx.exact(
                        ctx.mp(
                            _spec(ctx, NO.lt_irrefl, r0),
                            ctx.subst(
                                ctx.symm(hbad),
                                _spec(ctx, NO.lt_succ, r0),
                                (Var("_x", Nat), NO.lt(r0, Var("_x", Nat))),
                            ),
                        )
                    )
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_eq(
                            ctx, VA, ri, N.succ(r0), ry, _app(mat_set_row(A, m0, r0, rx), ri), he1
                        ),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_ne(
                            ctx, VA, ri, r0, rx, _app(mat_set_row(A, m0, N.succ(r0), ry), ri), hne_r
                        ),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_eq(ctx, VA, ri, N.succ(r0), ry, _app(m0, ri), he1),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rfl()
            with ctx.focus():
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_ne(
                            ctx, VA, ri, N.succ(r0), ry, _app(mat_set_row(A, m0, r0, rx), ri), hne1
                        ),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                he2, hne2 = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, r0)}))
                with ctx.focus():
                    ctx.rewrite(
                        ctx.congr(
                            LA._ite_eq(ctx, VA, ri, r0, rx, _app(m0, ri), he2),
                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                        )
                    )
                    ctx.rewrite(
                        ctx.congr(
                            LA._ite_eq(
                                ctx,
                                VA,
                                ri,
                                r0,
                                rx,
                                _app(mat_set_row(A, m0, N.succ(r0), ry), ri),
                                he2,
                            ),
                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                        )
                    )
                    ctx.rfl()
                with ctx.focus():
                    ctx.rewrite(
                        ctx.congr(
                            LA._ite_ne(ctx, VA, ri, r0, rx, _app(m0, ri), hne2),
                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                        )
                    )
                    ctx.rewrite(
                        ctx.congr(
                            LA._ite_ne(
                                ctx,
                                VA,
                                ri,
                                r0,
                                rx,
                                _app(mat_set_row(A, m0, N.succ(r0), ry), ri),
                                hne2,
                            ),
                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                        )
                    )
                    ctx.rewrite(
                        ctx.congr(
                            LA._ite_ne(ctx, VA, ri, N.succ(r0), ry, _app(m0, ri), hne1),
                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                        )
                    )
                    ctx.rfl()
        return ctx.mp(s.use(ctx, det_congr, hr, n0, m_a, m_b), h)

    def _same_pair_zero(rx: Term) -> Fact:
        m_xx = _pair_mat(rx, rx)
        h = ctx.have(Eq(det(*_rops(s), n0, m_xx), s.zero))
        with ctx.focus():
            ctx.apply(ctx.mp(s.use(ctx, det_alt_adj, hr, n0, r0, m_xx), hsr_lt))
            c0 = ctx.intro()
            ctx.intro()
            hsr_ne = ctx.have(_ne(N.succ(r0), r0))
            with ctx.focus():
                he = ctx.intro()
                ctx.exact(
                    ctx.mp(
                        _spec(ctx, NO.lt_irrefl, r0),
                        ctx.subst(
                            he,
                            _spec(ctx, NO.lt_succ, r0),
                            (Var("_x", Nat), NO.lt(r0, Var("_x", Nat))),
                        ),
                    )
                )
            ctx.rewrite(
                ctx.congr(
                    LA._ite_eq(
                        ctx,
                        VA,
                        r0,
                        r0,
                        rx,
                        _app(mat_set_row(A, m0, N.succ(r0), rx), r0),
                        ctx.refl(r0),
                    ),
                    (Var("_f", VA), _app(Var("_f", VA), c0)),
                )
            )
            ctx.rewrite(
                ctx.congr(
                    LA._ite_ne(
                        ctx,
                        VA,
                        N.succ(r0),
                        r0,
                        rx,
                        _app(mat_set_row(A, m0, N.succ(r0), rx), N.succ(r0)),
                        hsr_ne,
                    ),
                    (Var("_f", VA), _app(Var("_f", VA), c0)),
                )
            )
            ctx.rewrite(
                ctx.congr(
                    LA._ite_eq(
                        ctx,
                        VA,
                        N.succ(r0),
                        N.succ(r0),
                        rx,
                        _app(m0, N.succ(r0)),
                        ctx.refl(N.succ(r0)),
                    ),
                    (Var("_f", VA), _app(Var("_f", VA), c0)),
                )
            )
            ctx.rfl()
        return h

    # _pair_mat(u0, v0) agrees with m0; _pair_mat(v0, u0) agrees with mat_swap_rows(m0, r0, S(r0))
    huv_eq = ctx.have(mat_eq_on(n0, n0, _pair_mat(u0, v0), m0))
    with ctx.focus():
        ri, ci = ctx.intro(), ctx.intro()
        ctx.intro()
        ctx.intro()
        he1, hne1 = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, r0)}))
        with ctx.focus():
            ctx.rewrite(
                ctx.congr(
                    LA._ite_eq(
                        ctx, VA, ri, r0, u0, _app(mat_set_row(A, m0, N.succ(r0), v0), ri), he1
                    ),
                    (Var("_f", VA), _app(Var("_f", VA), ci)),
                )
            )
            ctx.rewrite(he1)
            ctx.rfl()
        with ctx.focus():
            ctx.rewrite(
                ctx.congr(
                    LA._ite_ne(
                        ctx, VA, ri, r0, u0, _app(mat_set_row(A, m0, N.succ(r0), v0), ri), hne1
                    ),
                    (Var("_f", VA), _app(Var("_f", VA), ci)),
                )
            )
            he2, hne2 = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, N.succ(r0))}))
            with ctx.focus():
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_eq(ctx, VA, ri, N.succ(r0), v0, _app(m0, ri), he2),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rewrite(he2)
                ctx.rfl()
            with ctx.focus():
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_ne(ctx, VA, ri, N.succ(r0), v0, _app(m0, ri), hne2),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rfl()

    hvu_eq = ctx.have(mat_eq_on(n0, n0, _pair_mat(v0, u0), mat_swap_rows(A, m0, r0, N.succ(r0))))
    with ctx.focus():
        ri, ci = ctx.intro(), ctx.intro()
        ctx.intro()
        ctx.intro()
        he1, hne1 = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, r0)}))
        with ctx.focus():
            ctx.rewrite(
                ctx.congr(
                    LA._ite_eq(
                        ctx, VA, ri, r0, v0, _app(mat_set_row(A, m0, N.succ(r0), u0), ri), he1
                    ),
                    (Var("_f", VA), _app(Var("_f", VA), ci)),
                )
            )
            ctx.rfl()
        with ctx.focus():
            ctx.rewrite(
                ctx.congr(
                    LA._ite_ne(
                        ctx, VA, ri, r0, v0, _app(mat_set_row(A, m0, N.succ(r0), u0), ri), hne1
                    ),
                    (Var("_f", VA), _app(Var("_f", VA), ci)),
                )
            )
            ctx.rfl()

    # Combine all: 0 = det(m_both) = det(u, u) + det(v, u) + det(u, v) + det(v, v) = det(swap) + det(m0)
    hsum0 = chain(
        ctx,
        ctx.symm(hboth0),
        _lin_add(m_base, N.succ(r0), hsr_lt, u0, v0),
        ctx.congr(
            _swap_set_order(uv, u0),
            (
                Var("_x", A),
                s.add(Var("_x", A), det(*_rops(s), n0, mat_set_row(A, m_base, N.succ(r0), v0))),
            ),
        ),
        ctx.congr(
            _swap_set_order(uv, v0),
            (Var("_x", A), s.add(det(*_rops(s), n0, _pair_mat(uv, u0)), Var("_x", A))),
        ),
        ctx.congr(
            _lin_add(mat_set_row(A, m0, N.succ(r0), u0), r0, hr_lt, u0, v0),
            (Var("_x", A), s.add(Var("_x", A), det(*_rops(s), n0, _pair_mat(uv, v0)))),
        ),
        ctx.congr(
            _lin_add(mat_set_row(A, m0, N.succ(r0), v0), r0, hr_lt, u0, v0),
            (
                Var("_x", A),
                s.add(
                    s.add(
                        det(*_rops(s), n0, _pair_mat(u0, u0)), det(*_rops(s), n0, _pair_mat(v0, u0))
                    ),
                    Var("_x", A),
                ),
            ),
        ),
        ctx.congr(
            _same_pair_zero(u0),
            (
                Var("_x", A),
                s.add(
                    s.add(Var("_x", A), det(*_rops(s), n0, _pair_mat(v0, u0))),
                    s.add(
                        det(*_rops(s), n0, _pair_mat(u0, v0)), det(*_rops(s), n0, _pair_mat(v0, v0))
                    ),
                ),
            ),
        ),
        ctx.congr(
            _same_pair_zero(v0),
            (
                Var("_x", A),
                s.add(
                    s.add(s.zero, det(*_rops(s), n0, _pair_mat(v0, u0))),
                    s.add(det(*_rops(s), n0, _pair_mat(u0, v0)), Var("_x", A)),
                ),
            ),
        ),
        ctx.congr(
            ctx.mp(
                s.use(
                    ctx, det_congr, hr, n0, _pair_mat(v0, u0), mat_swap_rows(A, m0, r0, N.succ(r0))
                ),
                hvu_eq,
            ),
            (
                Var("_x", A),
                s.add(
                    s.add(s.zero, Var("_x", A)),
                    s.add(det(*_rops(s), n0, _pair_mat(u0, v0)), s.zero),
                ),
            ),
        ),
        ctx.congr(
            ctx.mp(s.use(ctx, det_congr, hr, n0, _pair_mat(u0, v0), m0), huv_eq),
            (
                Var("_x", A),
                s.add(
                    s.add(s.zero, det(*_rops(s), n0, mat_swap_rows(A, m0, r0, N.succ(r0)))),
                    s.add(Var("_x", A), s.zero),
                ),
            ),
        ),
    )
    ds = det(*_rops(s), n0, mat_swap_rows(A, m0, r0, N.succ(r0)))
    dm = det(*_rops(s), n0, m0)
    ctx.exact(
        chain(
            ctx,
            ctx.ring_eq(
                ds, s.add(s.add(s.add(s.zero, ds), s.add(dm, s.zero)), s.neg(dm)), using=hr
            ),
            ctx.congr(ctx.symm(hsum0), (Var("_x", A), s.add(Var("_x", A), s.neg(dm)))),
            ctx.ring_eq(s.add(s.zero, s.neg(dm)), s.neg(dm), using=hr),
        )
    )


# --- Part 2c: alternating multilinear uniqueness, det_mul, adjugate & invertibility ----


def mat_move_row_to_zero(carrier: Sort, m1: Term, r_t: Term) -> Term:
    """Move row `r_t` to row `0`, keeping other rows in order: `0 ↦ M(r)`, `S(i) ↦ M(skip(r, i))`."""
    mi, mm, ih = Var("_mri", Nat), Var("_mrm", Nat), Var("_mrih", Vec(carrier))
    return Lam(
        mi,
        P._nat_rec_a(Vec(carrier), _app(m1, r_t), Lam([mm, ih], _app(m1, skip_idx(r_t, mm))), mi),
    )


def mat_embed_e0(zero_t: Term, one_t: Term, col_j: Term, sub_m: Term) -> Term:
    """`(n+1)×(n+1)` matrix with row `0` = `e_{col_j}`, column `col_j` = `0` below row `0`,
    and minor `(0, col_j)` equal to `sub_m`."""
    carrier = zero_t.sort
    mi, mj, mm, ih = (
        Var("_ebi", Nat),
        Var("_ebj", Nat),
        Var("_ebm", Nat),
        Var("_ebih", Vec(carrier)),
    )
    row0 = Lam(mj, P._ite_nat(carrier, M.eqb(mj, col_j), one_t, zero_t))
    row_s = Lam(
        mj,
        P._ite_nat(
            carrier,
            M.eqb(mj, col_j),
            zero_t,
            P._ite_nat(
                carrier,
                P._le_b(N.succ(mj), col_j),
                _app(_app(sub_m, mm), mj),
                _app(_app(sub_m, mm), M.pred(mj)),
            ),
        ),
    )
    return Lam(mi, P._nat_rec_a(Vec(carrier), row0, Lam([mm, ih], row_s), mi))


def is_alt_multilin(add_t: Term, mul_t: Term, zero_t: Term, n_t: Term, fn: Term) -> Prop:
    """`fn : Mat(A) → A` is `mat_eq_on`-congruent, row-linear, and zero on adjacent equal rows."""
    carrier = zero_t.sort
    m_a, m_b = Var("_am1", Mat(carrier)), Var("_am2", Mat(carrier))
    rn = Var("_amr", Nat)
    sa, sb = Var("_ama", carrier), Var("_amb", carrier)
    vu, vv = Var("_amu", Vec(carrier)), Var("_amv", Vec(carrier))
    return And(
        ForAll([m_a, m_b], mat_eq_on(n_t, n_t, m_a, m_b) >> Eq(_app(fn, m_a), _app(fn, m_b))),
        And(
            ForAll(
                [rn, m_a, sa, sb, vu, vv],
                NO.lt(rn, n_t)
                >> Eq(
                    _app(
                        fn,
                        mat_set_row(
                            carrier,
                            m_a,
                            rn,
                            vec_add(add_t, vec_smul(mul_t, sa, vu), vec_smul(mul_t, sb, vv)),
                        ),
                    ),
                    _app2(
                        add_t,
                        _app2(mul_t, sa, _app(fn, mat_set_row(carrier, m_a, rn, vu))),
                        _app2(mul_t, sb, _app(fn, mat_set_row(carrier, m_a, rn, vv))),
                    ),
                ),
            ),
            ForAll(
                [rn, m_a],
                NO.lt(N.succ(rn), n_t)
                >> (
                    vec_eq_on(n_t, _app(m_a, rn), _app(m_a, N.succ(rn)))
                    >> Eq(_app(fn, m_a), zero_t)
                ),
            ),
        ),
    )


def cofactor(
    add_t: Term,
    mul_t: Term,
    zero_t: Term,
    one_t: Term,
    neg_t: Term,
    n_t: Term,
    m_t: Term,
    r_t: Term,
    c_t: Term,
) -> Term:
    """`(r, c)`-cofactor `(-1)^(r + c) · det(pred(n), minor(M, r, c))`."""
    return _app2(
        mul_t,
        sign_pow(mul_t, one_t, neg_t, N.add(r_t, c_t)),
        det(add_t, mul_t, zero_t, one_t, neg_t, M.pred(n_t), mat_minor(m_t, r_t, c_t)),
    )


def adjugate(
    add_t: Term, mul_t: Term, zero_t: Term, one_t: Term, neg_t: Term, n_t: Term, m_t: Term
) -> Term:
    """Classical adjugate matrix `adj(M)(i)(j) = cofactor(n, M, j, i)`."""
    mi, mj = Var("_aji", Nat), Var("_ajj", Nat)
    return Lam([mi, mj], cofactor(add_t, mul_t, zero_t, one_t, neg_t, n_t, m_t, mj, mi))


@matrix.theorem
def alt_multilin_swap_adj() -> Prop:
    """Any alternating multilinear `F` negates under adjacent row swap."""
    fn = Var("fn", Fun(MA, A))
    return R.forall(
        ForAll(
            [n, fn],
            is_alt_multilin(R.add, R.mul, R.zero, n, fn)
            >> ForAll(
                [r, M1],
                NO.lt(N.succ(r), n)
                >> Eq(_app(fn, mat_swap_rows(A, M1, r, N.succ(r))), R.neg(_app(fn, M1))),
            ),
        )
    )


@matrix.proof(alt_multilin_swap_adj)
def _prove_alt_multilin_swap_adj(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    n0, f0 = ctx.intro(), ctx.intro()
    ham = ctx.intro()
    hcongr = ctx.and_left(ham)
    hlin = ctx.and_left(ctx.and_right(ham))
    halt = ctx.and_right(ctx.and_right(ham))
    r0, m0 = ctx.intro(), ctx.intro()
    hsr_lt = ctx.intro()
    hr_lt = ctx.mp(
        ctx.mp(_spec(ctx, NO.lt_trans, r0, N.succ(r0), n0), _spec(ctx, NO.lt_succ, r0)), hsr_lt
    )
    u0, v0 = _app(m0, r0), _app(m0, N.succ(r0))
    uv = vec_add(s.add, u0, v0)
    m_base = mat_set_row(A, m0, r0, uv)
    m_both = mat_set_row(A, m_base, N.succ(r0), uv)

    hboth0 = ctx.have(Eq(_app(f0, m_both), s.zero))
    with ctx.focus():
        ctx.apply(ctx.mp(ctx.spec(halt, r0, m_both), hsr_lt))
        c0 = ctx.intro()
        ctx.intro()
        hr_ne = ctx.have(_ne(r0, N.succ(r0)))
        with ctx.focus():
            he = ctx.intro()
            ctx.exact(
                ctx.mp(
                    _spec(ctx, NO.lt_irrefl, r0),
                    ctx.subst(
                        ctx.symm(he),
                        _spec(ctx, NO.lt_succ, r0),
                        (Var("_x", Nat), NO.lt(r0, Var("_x", Nat))),
                    ),
                )
            )
        ctx.rewrite(
            ctx.congr(
                LA._ite_ne(ctx, VA, r0, N.succ(r0), uv, _app(m_base, r0), hr_ne),
                (Var("_f", VA), _app(Var("_f", VA), c0)),
            )
        )
        ctx.rewrite(
            ctx.congr(
                LA._ite_eq(ctx, VA, r0, r0, uv, _app(m0, r0), ctx.refl(r0)),
                (Var("_f", VA), _app(Var("_f", VA), c0)),
            )
        )
        ctx.rewrite(
            ctx.congr(
                LA._ite_eq(
                    ctx,
                    VA,
                    N.succ(r0),
                    N.succ(r0),
                    uv,
                    _app(m_base, N.succ(r0)),
                    ctx.refl(N.succ(r0)),
                ),
                (Var("_f", VA), _app(Var("_f", VA), c0)),
            )
        )
        ctx.rfl()

    def _lin_add(mat_x: Term, row_idx: Term, hlt_idx: Fact, rx: Term, ry: Term) -> Fact:
        h1 = ctx.mp(ctx.spec(hlin, row_idx, mat_x, s.one, s.one, rx, ry), hlt_idx)
        m_a = mat_set_row(A, mat_x, row_idx, vec_add(s.add, rx, ry))
        m_b = mat_set_row(
            A,
            mat_x,
            row_idx,
            vec_add(s.add, vec_smul(s.mul, s.one, rx), vec_smul(s.mul, s.one, ry)),
        )
        h2 = ctx.have(mat_eq_on(n0, n0, m_a, m_b))
        with ctx.focus():
            ri, ci = ctx.intro(), ctx.intro()
            ctx.intro()
            ctx.intro()
            heq, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, row_idx)}))
            with ctx.focus():
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_eq(
                            ctx, VA, ri, row_idx, vec_add(s.add, rx, ry), _app(mat_x, ri), heq
                        ),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_eq(
                            ctx,
                            VA,
                            ri,
                            row_idx,
                            vec_add(s.add, vec_smul(s.mul, s.one, rx), vec_smul(s.mul, s.one, ry)),
                            _app(mat_x, ri),
                            heq,
                        ),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.ring(using=hr)
            with ctx.focus():
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_ne(
                            ctx, VA, ri, row_idx, vec_add(s.add, rx, ry), _app(mat_x, ri), hne
                        ),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_ne(
                            ctx,
                            VA,
                            ri,
                            row_idx,
                            vec_add(s.add, vec_smul(s.mul, s.one, rx), vec_smul(s.mul, s.one, ry)),
                            _app(mat_x, ri),
                            hne,
                        ),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rfl()
        return chain(
            ctx,
            ctx.mp(ctx.spec(hcongr, m_a, m_b), h2),
            h1,
            ctx.ring_eq(
                s.add(
                    s.mul(s.one, _app(f0, mat_set_row(A, mat_x, row_idx, rx))),
                    s.mul(s.one, _app(f0, mat_set_row(A, mat_x, row_idx, ry))),
                ),
                s.add(
                    _app(f0, mat_set_row(A, mat_x, row_idx, rx)),
                    _app(f0, mat_set_row(A, mat_x, row_idx, ry)),
                ),
                using=hr,
            ),
        )

    def _pair_mat(rx: Term, ry: Term) -> Term:
        return mat_set_row(A, mat_set_row(A, m0, N.succ(r0), ry), r0, rx)

    def _swap_set_order(rx: Term, ry: Term) -> Fact:
        m_a = mat_set_row(A, mat_set_row(A, m0, r0, rx), N.succ(r0), ry)
        m_b = _pair_mat(rx, ry)
        h = ctx.have(mat_eq_on(n0, n0, m_a, m_b))
        with ctx.focus():
            ri, ci = ctx.intro(), ctx.intro()
            ctx.intro()
            ctx.intro()
            he1, hne1 = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, N.succ(r0))}))
            with ctx.focus():
                hne_r = ctx.have(_ne(ri, r0))
                with ctx.focus():
                    he = ctx.intro()
                    hbad = ctx.trans(ctx.symm(he), he1)
                    ctx.exact(
                        ctx.mp(
                            _spec(ctx, NO.lt_irrefl, r0),
                            ctx.subst(
                                ctx.symm(hbad),
                                _spec(ctx, NO.lt_succ, r0),
                                (Var("_x", Nat), NO.lt(r0, Var("_x", Nat))),
                            ),
                        )
                    )
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_eq(
                            ctx, VA, ri, N.succ(r0), ry, _app(mat_set_row(A, m0, r0, rx), ri), he1
                        ),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_ne(
                            ctx, VA, ri, r0, rx, _app(mat_set_row(A, m0, N.succ(r0), ry), ri), hne_r
                        ),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_eq(ctx, VA, ri, N.succ(r0), ry, _app(m0, ri), he1),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rfl()
            with ctx.focus():
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_ne(
                            ctx, VA, ri, N.succ(r0), ry, _app(mat_set_row(A, m0, r0, rx), ri), hne1
                        ),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                he2, hne2 = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, r0)}))
                with ctx.focus():
                    ctx.rewrite(
                        ctx.congr(
                            LA._ite_eq(ctx, VA, ri, r0, rx, _app(m0, ri), he2),
                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                        )
                    )
                    ctx.rewrite(
                        ctx.congr(
                            LA._ite_eq(
                                ctx,
                                VA,
                                ri,
                                r0,
                                rx,
                                _app(mat_set_row(A, m0, N.succ(r0), ry), ri),
                                he2,
                            ),
                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                        )
                    )
                    ctx.rfl()
                with ctx.focus():
                    ctx.rewrite(
                        ctx.congr(
                            LA._ite_ne(ctx, VA, ri, r0, rx, _app(m0, ri), hne2),
                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                        )
                    )
                    ctx.rewrite(
                        ctx.congr(
                            LA._ite_ne(
                                ctx,
                                VA,
                                ri,
                                r0,
                                rx,
                                _app(mat_set_row(A, m0, N.succ(r0), ry), ri),
                                hne2,
                            ),
                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                        )
                    )
                    ctx.rewrite(
                        ctx.congr(
                            LA._ite_ne(ctx, VA, ri, N.succ(r0), ry, _app(m0, ri), hne1),
                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                        )
                    )
                    ctx.rfl()
        return ctx.mp(ctx.spec(hcongr, m_a, m_b), h)

    def _same_pair_zero(rx: Term) -> Fact:
        m_xx = _pair_mat(rx, rx)
        h = ctx.have(Eq(_app(f0, m_xx), s.zero))
        with ctx.focus():
            ctx.apply(ctx.mp(ctx.spec(halt, r0, m_xx), hsr_lt))
            c0 = ctx.intro()
            ctx.intro()
            hsr_ne = ctx.have(_ne(N.succ(r0), r0))
            with ctx.focus():
                he = ctx.intro()
                ctx.exact(
                    ctx.mp(
                        _spec(ctx, NO.lt_irrefl, r0),
                        ctx.subst(
                            he,
                            _spec(ctx, NO.lt_succ, r0),
                            (Var("_x", Nat), NO.lt(r0, Var("_x", Nat))),
                        ),
                    )
                )
            ctx.rewrite(
                ctx.congr(
                    LA._ite_eq(
                        ctx,
                        VA,
                        r0,
                        r0,
                        rx,
                        _app(mat_set_row(A, m0, N.succ(r0), rx), r0),
                        ctx.refl(r0),
                    ),
                    (Var("_f", VA), _app(Var("_f", VA), c0)),
                )
            )
            ctx.rewrite(
                ctx.congr(
                    LA._ite_ne(
                        ctx,
                        VA,
                        N.succ(r0),
                        r0,
                        rx,
                        _app(mat_set_row(A, m0, N.succ(r0), rx), N.succ(r0)),
                        hsr_ne,
                    ),
                    (Var("_f", VA), _app(Var("_f", VA), c0)),
                )
            )
            ctx.rewrite(
                ctx.congr(
                    LA._ite_eq(
                        ctx,
                        VA,
                        N.succ(r0),
                        N.succ(r0),
                        rx,
                        _app(m0, N.succ(r0)),
                        ctx.refl(N.succ(r0)),
                    ),
                    (Var("_f", VA), _app(Var("_f", VA), c0)),
                )
            )
            ctx.rfl()
        return h

    huv_eq = ctx.have(mat_eq_on(n0, n0, _pair_mat(u0, v0), m0))
    with ctx.focus():
        ri, ci = ctx.intro(), ctx.intro()
        ctx.intro()
        ctx.intro()
        he1, hne1 = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, r0)}))
        with ctx.focus():
            ctx.rewrite(
                ctx.congr(
                    LA._ite_eq(
                        ctx, VA, ri, r0, u0, _app(mat_set_row(A, m0, N.succ(r0), v0), ri), he1
                    ),
                    (Var("_f", VA), _app(Var("_f", VA), ci)),
                )
            )
            ctx.rewrite(he1)
            ctx.rfl()
        with ctx.focus():
            ctx.rewrite(
                ctx.congr(
                    LA._ite_ne(
                        ctx, VA, ri, r0, u0, _app(mat_set_row(A, m0, N.succ(r0), v0), ri), hne1
                    ),
                    (Var("_f", VA), _app(Var("_f", VA), ci)),
                )
            )
            he2, hne2 = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, N.succ(r0))}))
            with ctx.focus():
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_eq(ctx, VA, ri, N.succ(r0), v0, _app(m0, ri), he2),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rewrite(he2)
                ctx.rfl()
            with ctx.focus():
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_ne(ctx, VA, ri, N.succ(r0), v0, _app(m0, ri), hne2),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rfl()

    hvu_eq = ctx.have(mat_eq_on(n0, n0, _pair_mat(v0, u0), mat_swap_rows(A, m0, r0, N.succ(r0))))
    with ctx.focus():
        ri, ci = ctx.intro(), ctx.intro()
        ctx.intro()
        ctx.intro()
        he1, hne1 = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, r0)}))
        with ctx.focus():
            ctx.rewrite(
                ctx.congr(
                    LA._ite_eq(
                        ctx, VA, ri, r0, v0, _app(mat_set_row(A, m0, N.succ(r0), u0), ri), he1
                    ),
                    (Var("_f", VA), _app(Var("_f", VA), ci)),
                )
            )
            ctx.rfl()
        with ctx.focus():
            ctx.rewrite(
                ctx.congr(
                    LA._ite_ne(
                        ctx, VA, ri, r0, v0, _app(mat_set_row(A, m0, N.succ(r0), u0), ri), hne1
                    ),
                    (Var("_f", VA), _app(Var("_f", VA), ci)),
                )
            )
            ctx.rfl()

    hsum0 = chain(
        ctx,
        ctx.symm(hboth0),
        _lin_add(m_base, N.succ(r0), hsr_lt, u0, v0),
        ctx.congr(
            _swap_set_order(uv, u0),
            (Var("_x", A), s.add(Var("_x", A), _app(f0, mat_set_row(A, m_base, N.succ(r0), v0)))),
        ),
        ctx.congr(
            _swap_set_order(uv, v0),
            (Var("_x", A), s.add(_app(f0, _pair_mat(uv, u0)), Var("_x", A))),
        ),
        ctx.congr(
            _lin_add(mat_set_row(A, m0, N.succ(r0), u0), r0, hr_lt, u0, v0),
            (Var("_x", A), s.add(Var("_x", A), _app(f0, _pair_mat(uv, v0)))),
        ),
        ctx.congr(
            _lin_add(mat_set_row(A, m0, N.succ(r0), v0), r0, hr_lt, u0, v0),
            (
                Var("_x", A),
                s.add(
                    s.add(_app(f0, _pair_mat(u0, u0)), _app(f0, _pair_mat(v0, u0))), Var("_x", A)
                ),
            ),
        ),
        ctx.congr(
            _same_pair_zero(u0),
            (
                Var("_x", A),
                s.add(
                    s.add(Var("_x", A), _app(f0, _pair_mat(v0, u0))),
                    s.add(_app(f0, _pair_mat(u0, v0)), _app(f0, _pair_mat(v0, v0))),
                ),
            ),
        ),
        ctx.congr(
            _same_pair_zero(v0),
            (
                Var("_x", A),
                s.add(
                    s.add(s.zero, _app(f0, _pair_mat(v0, u0))),
                    s.add(_app(f0, _pair_mat(u0, v0)), Var("_x", A)),
                ),
            ),
        ),
        ctx.congr(
            ctx.mp(
                ctx.spec(hcongr, _pair_mat(v0, u0), mat_swap_rows(A, m0, r0, N.succ(r0))), hvu_eq
            ),
            (
                Var("_x", A),
                s.add(s.add(s.zero, Var("_x", A)), s.add(_app(f0, _pair_mat(u0, v0)), s.zero)),
            ),
        ),
        ctx.congr(
            ctx.mp(ctx.spec(hcongr, _pair_mat(u0, v0), m0), huv_eq),
            (
                Var("_x", A),
                s.add(
                    s.add(s.zero, _app(f0, mat_swap_rows(A, m0, r0, N.succ(r0)))),
                    s.add(Var("_x", A), s.zero),
                ),
            ),
        ),
    )
    ds = _app(f0, mat_swap_rows(A, m0, r0, N.succ(r0)))
    dm = _app(f0, m0)
    ctx.exact(
        chain(
            ctx,
            ctx.ring_eq(
                ds, s.add(s.add(s.add(s.zero, ds), s.add(dm, s.zero)), s.neg(dm)), using=hr
            ),
            ctx.congr(ctx.symm(hsum0), (Var("_x", A), s.add(Var("_x", A), s.neg(dm)))),
            ctx.ring_eq(s.add(s.zero, s.neg(dm)), s.neg(dm), using=hr),
        )
    )


@matrix.theorem
def alt_multilin_move_row_zero() -> Prop:
    """Moving row `r < n` to row `0` multiplies any alternating multilinear `F` by `(-1)^r`."""
    fn = Var("fn", Fun(MA, A))
    return R.forall(
        ForAll(
            [n, fn],
            is_alt_multilin(R.add, R.mul, R.zero, n, fn)
            >> ForAll(
                [r, M1],
                NO.lt(r, n)
                >> Eq(
                    _app(fn, mat_move_row_to_zero(A, M1, r)),
                    R.mul(sign_pow(R.mul, R.one, R.neg, r), _app(fn, M1)),
                ),
            ),
        )
    )


@matrix.proof(alt_multilin_move_row_zero)
def _prove_alt_multilin_move_row_zero(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    n0, f0 = ctx.intro(), ctx.intro()
    ham = ctx.intro()
    hcongr = ctx.and_left(ham)
    hswap = ctx.mp(s.use(ctx, alt_multilin_swap_adj, hr, n0, f0), ham)
    _mrm, _mrih = Var("_mrm", Nat), Var("_mrih", VA)
    ctx.induction()
    with ctx.focus():  # r = 0
        m0 = ctx.intro()
        ctx.intro()
        ctx.rewrite(_spec(ctx, BN.cpow_zero, s.mul, s.one, s.neg(s.one), sorts={"A": A}))
        heq = ctx.have(mat_eq_on(n0, n0, mat_move_row_to_zero(A, m0, N.zero), m0))
        with ctx.focus():
            ri, ci = ctx.intro(), ctx.intro()
            ctx.intro()
            ctx.intro()
            step = Lam([_mrm, _mrih], _app(m0, skip_idx(N.zero, _mrm)))
            heq0, hne0 = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, N.zero)}))
            with ctx.focus():
                ctx.rewrite(heq0)
                ctx.rewrite(
                    ctx.congr(
                        _spec(ctx, _nat_rec_zero, _app(m0, N.zero), step, sorts={"R": VA}),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rfl()
            with ctx.focus():
                rp, hrp = M.succ_of_ne_zero(ctx, ri, hne0)
                ctx.rewrite(hrp)
                ctx.rewrite(
                    ctx.congr(
                        _spec(ctx, _nat_rec_succ, _app(m0, N.zero), step, rp, sorts={"R": VA}),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rewrite(_spec(ctx, skip_zero, rp))
                ctx.rfl()
        ctx.rewrite(ctx.mp(ctx.spec(hcongr, mat_move_row_to_zero(A, m0, N.zero), m0), heq))
        ctx.ring(using=hr)
    with ctx.focus():  # r = S(r0)
        r0, ih = ctx.intro(), ctx.intro()
        m0 = ctx.intro()
        hsr_lt = ctx.intro()
        hr_lt = ctx.mp(
            ctx.mp(_spec(ctx, NO.lt_trans, r0, N.succ(r0), n0), _spec(ctx, NO.lt_succ, r0)), hsr_lt
        )
        ms = mat_swap_rows(A, m0, r0, N.succ(r0))
        # mat_move_row_to_zero(m0, S(r0)) agrees with mat_move_row_to_zero(ms, r0)
        heq = ctx.have(
            mat_eq_on(
                n0, n0, mat_move_row_to_zero(A, m0, N.succ(r0)), mat_move_row_to_zero(A, ms, r0)
            )
        )
        with ctx.focus():
            ri, ci = ctx.intro(), ctx.intro()
            ctx.intro()
            ctx.intro()
            step1 = Lam([_mrm, _mrih], _app(m0, skip_idx(N.succ(r0), _mrm)))
            step2 = Lam([_mrm, _mrih], _app(ms, skip_idx(r0, _mrm)))
            heq0, hne0 = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, N.zero)}))
            with ctx.focus():
                ctx.rewrite(heq0)
                ctx.rewrite(
                    ctx.congr(
                        _spec(ctx, _nat_rec_zero, _app(m0, N.succ(r0)), step1, sorts={"R": VA}),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rewrite(
                    ctx.congr(
                        _spec(ctx, _nat_rec_zero, _app(ms, r0), step2, sorts={"R": VA}),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_eq(
                            ctx,
                            VA,
                            r0,
                            r0,
                            _app(m0, N.succ(r0)),
                            LA._ite_sort(VA, M.eqb(r0, N.succ(r0)), _app(m0, r0), _app(m0, r0)),
                            ctx.refl(r0),
                        ),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rfl()
            with ctx.focus():
                rp, hrp = M.succ_of_ne_zero(ctx, ri, hne0)
                ctx.rewrite(hrp)
                ctx.rewrite(
                    ctx.congr(
                        _spec(ctx, _nat_rec_succ, _app(m0, N.succ(r0)), step1, rp, sorts={"R": VA}),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rewrite(
                    ctx.congr(
                        _spec(ctx, _nat_rec_succ, _app(ms, r0), step2, rp, sorts={"R": VA}),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                h1, h2 = ctx.cases(_spec(ctx, NO.le_total, r0, rp))
                with ctx.focus():  # r0 ≤ rp
                    hlt_r, heq_r = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, r0, rp), h1))
                    with (
                        ctx.focus()
                    ):  # S(r0) ≤ rp → skip(S(r0), rp) = S(rp) = skip(r0, rp), and S(rp) ≠ r0, S(r0)
                        ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, N.succ(r0), rp), hlt_r))
                        ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, r0, rp), h1))
                        hne_a = ctx.have(_ne(N.succ(rp), r0))
                        with ctx.focus():
                            he = ctx.intro()
                            hbad = ctx.mp(
                                ctx.mp(_spec(ctx, NO.le_trans, N.succ(r0), rp, N.succ(rp)), hlt_r),
                                LA._le_succ(ctx, rp),
                            )
                            ctx.exact(
                                ctx.mp(
                                    _spec(ctx, NO.lt_irrefl, r0),
                                    ctx.subst(
                                        he, hbad, (Var("_x", Nat), NO.lt(r0, Var("_x", Nat)))
                                    ),
                                )
                            )
                        hne_b = ctx.have(_ne(N.succ(rp), N.succ(r0)))
                        with ctx.focus():
                            he = ctx.intro()
                            hbad = ctx.mp(_spec(ctx, N.succ_inj, rp, r0), he)
                            ctx.exact(
                                ctx.mp(
                                    _spec(ctx, NO.lt_irrefl, r0),
                                    ctx.subst(
                                        hbad, hlt_r, (Var("_x", Nat), NO.lt(r0, Var("_x", Nat)))
                                    ),
                                )
                            )
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_ne(
                                    ctx,
                                    VA,
                                    N.succ(rp),
                                    r0,
                                    _app(m0, N.succ(r0)),
                                    LA._ite_sort(
                                        VA,
                                        M.eqb(N.succ(rp), N.succ(r0)),
                                        _app(m0, r0),
                                        _app(m0, N.succ(rp)),
                                    ),
                                    hne_a,
                                ),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_ne(
                                    ctx,
                                    VA,
                                    N.succ(rp),
                                    N.succ(r0),
                                    _app(m0, r0),
                                    _app(m0, N.succ(rp)),
                                    hne_b,
                                ),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rfl()
                    with (
                        ctx.focus()
                    ):  # r0 = rp → skip(S(r0), r0) = r0, skip(r0, r0) = S(r0), ms(S(r0)) = m0(r0)
                        ctx.rewrite(heq_r, reverse=True)
                        ctx.rewrite(
                            ctx.mp(_spec(ctx, skip_lt, N.succ(r0), r0), _spec(ctx, NO.lt_succ, r0))
                        )
                        ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, r0, r0), _spec(ctx, NO.le_refl, r0)))
                        hne_sr = ctx.have(_ne(N.succ(r0), r0))
                        with ctx.focus():
                            he = ctx.intro()
                            ctx.exact(
                                ctx.mp(
                                    _spec(ctx, NO.lt_irrefl, r0),
                                    ctx.subst(
                                        he,
                                        _spec(ctx, NO.lt_succ, r0),
                                        (Var("_x", Nat), NO.lt(r0, Var("_x", Nat))),
                                    ),
                                )
                            )
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_ne(
                                    ctx,
                                    VA,
                                    N.succ(r0),
                                    r0,
                                    _app(m0, N.succ(r0)),
                                    LA._ite_sort(
                                        VA,
                                        M.eqb(N.succ(r0), N.succ(r0)),
                                        _app(m0, r0),
                                        _app(m0, N.succ(r0)),
                                    ),
                                    hne_sr,
                                ),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_eq(
                                    ctx,
                                    VA,
                                    N.succ(r0),
                                    N.succ(r0),
                                    _app(m0, r0),
                                    _app(m0, N.succ(r0)),
                                    ctx.refl(N.succ(r0)),
                                ),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rfl()
                with ctx.focus():  # rp ≤ r0
                    hlt_p, heq_p = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, rp, r0), h2))
                    with ctx.focus():  # rp < r0 < S(r0)
                        hp_lt_sr = ctx.mp(
                            ctx.mp(_spec(ctx, NO.lt_trans, rp, r0, N.succ(r0)), hlt_p),
                            _spec(ctx, NO.lt_succ, r0),
                        )
                        ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, N.succ(r0), rp), hp_lt_sr))
                        ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, r0, rp), hlt_p))
                        hne_a = ctx.have(_ne(rp, r0))
                        with ctx.focus():
                            he = ctx.intro()
                            ctx.exact(
                                ctx.mp(
                                    _spec(ctx, NO.lt_irrefl, r0),
                                    ctx.subst(
                                        he, hlt_p, (Var("_x", Nat), NO.lt(Var("_x", Nat), r0))
                                    ),
                                )
                            )
                        hne_b = ctx.have(_ne(rp, N.succ(r0)))
                        with ctx.focus():
                            he = ctx.intro()
                            ctx.exact(
                                ctx.mp(
                                    _spec(ctx, NO.lt_irrefl, N.succ(r0)),
                                    ctx.subst(
                                        he,
                                        hp_lt_sr,
                                        (Var("_x", Nat), NO.lt(Var("_x", Nat), N.succ(r0))),
                                    ),
                                )
                            )
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_ne(
                                    ctx,
                                    VA,
                                    rp,
                                    r0,
                                    _app(m0, N.succ(r0)),
                                    LA._ite_sort(
                                        VA, M.eqb(rp, N.succ(r0)), _app(m0, r0), _app(m0, rp)
                                    ),
                                    hne_a,
                                ),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_ne(
                                    ctx, VA, rp, N.succ(r0), _app(m0, r0), _app(m0, rp), hne_b
                                ),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rfl()
                    with ctx.focus():  # rp = r0
                        ctx.rewrite(heq_p)
                        ctx.rewrite(
                            ctx.mp(_spec(ctx, skip_lt, N.succ(r0), r0), _spec(ctx, NO.lt_succ, r0))
                        )
                        ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, r0, r0), _spec(ctx, NO.le_refl, r0)))
                        hne_sr = ctx.have(_ne(N.succ(r0), r0))
                        with ctx.focus():
                            he = ctx.intro()
                            ctx.exact(
                                ctx.mp(
                                    _spec(ctx, NO.lt_irrefl, r0),
                                    ctx.subst(
                                        he,
                                        _spec(ctx, NO.lt_succ, r0),
                                        (Var("_x", Nat), NO.lt(r0, Var("_x", Nat))),
                                    ),
                                )
                            )
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_ne(
                                    ctx,
                                    VA,
                                    N.succ(r0),
                                    r0,
                                    _app(m0, N.succ(r0)),
                                    LA._ite_sort(
                                        VA,
                                        M.eqb(N.succ(r0), N.succ(r0)),
                                        _app(m0, r0),
                                        _app(m0, N.succ(r0)),
                                    ),
                                    hne_sr,
                                ),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_eq(
                                    ctx,
                                    VA,
                                    N.succ(r0),
                                    N.succ(r0),
                                    _app(m0, r0),
                                    _app(m0, N.succ(r0)),
                                    ctx.refl(N.succ(r0)),
                                ),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rfl()
        ctx.rewrite(
            ctx.mp(
                ctx.spec(
                    hcongr, mat_move_row_to_zero(A, m0, N.succ(r0)), mat_move_row_to_zero(A, ms, r0)
                ),
                heq,
            )
        )
        ctx.rewrite(ctx.mp(ctx.spec(ih, ms), hr_lt))
        ctx.rewrite(ctx.mp(ctx.spec(hswap, r0, m0), hsr_lt))
        ctx.rewrite(_spec(ctx, BN.cpow_succ, s.mul, s.one, s.neg(s.one), r0, sorts={"A": A}))
        ctx.ring(using=hr)


@matrix.theorem
def alt_multilin_alt() -> Prop:
    """Any alternating multilinear `F` vanishes if two distinct rows `r1 < r2 < n` are equal."""
    fn = Var("fn", Fun(MA, A))
    return R.forall(
        ForAll(
            [n, fn],
            is_alt_multilin(R.add, R.mul, R.zero, n, fn)
            >> ForAll(
                [r1, r2, M1],
                NO.lt(r1, r2)
                >> (
                    NO.lt(r2, n)
                    >> (vec_eq_on(n, _app(M1, r1), _app(M1, r2)) >> Eq(_app(fn, M1), R.zero))
                ),
            ),
        )
    )


@matrix.proof(alt_multilin_alt)
def _prove_alt_multilin_alt(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    n0, f0 = ctx.intro(), ctx.intro()
    ham = ctx.intro()
    halt = ctx.and_right(ctx.and_right(ham))
    hswap = ctx.mp(s.use(ctx, alt_multilin_swap_adj, hr, n0, f0), ham)
    # Induce on gap d where S(r1) + d = r2
    hgap = ctx.have(
        ForAll(
            [m, r1, M1],
            NO.lt(N.add(N.succ(r1), m), n0)
            >> (
                vec_eq_on(n0, _app(M1, r1), _app(M1, N.add(N.succ(r1), m)))
                >> Eq(_app(f0, M1), s.zero)
            ),
        )
    )
    with ctx.focus():
        ctx.induction()
        with ctx.focus():  # d = 0 → adjacent rows r1, S(r1)
            r1_0, m0 = ctx.intro(), ctx.intro()
            hlt, heq = ctx.intro(), ctx.intro()
            hlt2 = ctx.subst(
                _spec(ctx, N.add_zero, N.succ(r1_0)),
                hlt,
                (Var("_x", Nat), NO.lt(Var("_x", Nat), n0)),
            )
            heq2 = ctx.subst(
                _spec(ctx, N.add_zero, N.succ(r1_0)),
                heq,
                (Var("_x", Nat), vec_eq_on(n0, _app(m0, r1_0), _app(m0, Var("_x", Nat)))),
            )
            ctx.exact(ctx.mp(ctx.mp(ctx.spec(halt, r1_0, m0), hlt2), heq2))
        with ctx.focus():  # d = S(d0) → swap rows (S(r1)+d0) and S(S(r1)+d0)
            d0, ih = ctx.intro(), ctx.intro()
            r1_0, m0 = ctx.intro(), ctx.intro()
            hlt, heq = ctx.intro(), ctx.intro()
            idx = N.add(N.succ(r1_0), d0)
            hlt_s = ctx.subst(
                _spec(ctx, N.add_succ, N.succ(r1_0), d0),
                hlt,
                (Var("_x", Nat), NO.lt(Var("_x", Nat), n0)),
            )
            heq_s = ctx.subst(
                _spec(ctx, N.add_succ, N.succ(r1_0), d0),
                heq,
                (Var("_x", Nat), vec_eq_on(n0, _app(m0, r1_0), _app(m0, Var("_x", Nat)))),
            )
            ms = mat_swap_rows(A, m0, idx, N.succ(idx))
            # ms(r1_0) = m0(r1_0) = m0(S(idx)) = ms(idx)
            hne_a = ctx.have(_ne(r1_0, idx))
            with ctx.focus():
                he = ctx.intro()
                hr_lt_idx = ctx.have(NO.lt(r1_0, idx))
                with ctx.focus():
                    ctx.exists(d0)
                    ctx.rfl()
                ctx.exact(
                    ctx.mp(
                        _spec(ctx, NO.lt_irrefl, idx),
                        ctx.subst(he, hr_lt_idx, (Var("_x", Nat), NO.lt(Var("_x", Nat), idx))),
                    )
                )
            hne_b = ctx.have(_ne(r1_0, N.succ(idx)))
            with ctx.focus():
                he = ctx.intro()
                hr_lt_sidx = ctx.have(NO.lt(r1_0, N.succ(idx)))
                with ctx.focus():
                    ctx.exists(N.succ(d0))
                    ctx.exact(_spec(ctx, N.add_succ, N.succ(r1_0), d0))
                ctx.exact(
                    ctx.mp(
                        _spec(ctx, NO.lt_irrefl, N.succ(idx)),
                        ctx.subst(
                            he, hr_lt_sidx, (Var("_x", Nat), NO.lt(Var("_x", Nat), N.succ(idx)))
                        ),
                    )
                )
            hms_eq = ctx.have(vec_eq_on(n0, _app(ms, r1_0), _app(ms, idx)))
            with ctx.focus():
                c0 = ctx.intro()
                hc_lt = ctx.intro()
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_ne(
                            ctx,
                            VA,
                            r1_0,
                            idx,
                            _app(m0, N.succ(idx)),
                            LA._ite_sort(
                                VA, M.eqb(r1_0, N.succ(idx)), _app(m0, idx), _app(m0, r1_0)
                            ),
                            hne_a,
                        ),
                        (Var("_f", VA), _app(Var("_f", VA), c0)),
                    )
                )
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_ne(
                            ctx, VA, r1_0, N.succ(idx), _app(m0, idx), _app(m0, r1_0), hne_b
                        ),
                        (Var("_f", VA), _app(Var("_f", VA), c0)),
                    )
                )
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_eq(
                            ctx,
                            VA,
                            idx,
                            idx,
                            _app(m0, N.succ(idx)),
                            LA._ite_sort(VA, M.eqb(idx, N.succ(idx)), _app(m0, idx), _app(m0, idx)),
                            ctx.refl(idx),
                        ),
                        (Var("_f", VA), _app(Var("_f", VA), c0)),
                    )
                )
                ctx.exact(ctx.mp(ctx.spec(heq_s, c0), hc_lt))
            hidx_lt = ctx.mp(
                ctx.mp(_spec(ctx, NO.lt_trans, idx, N.succ(idx), n0), _spec(ctx, NO.lt_succ, idx)),
                hlt_s,
            )
            hms0 = ctx.mp(ctx.mp(ctx.spec(ih, r1_0, ms), hidx_lt), hms_eq)
            hsw = ctx.mp(ctx.spec(hswap, idx, m0), hlt_s)
            # -f0(m0) = f0(ms) = 0 → f0(m0) = 0
            ctx.exact(
                chain(
                    ctx,
                    ctx.ring_eq(_app(f0, m0), s.neg(s.neg(_app(f0, m0))), using=hr),
                    ctx.congr(ctx.symm(hsw), (Var("_x", A), s.neg(Var("_x", A)))),
                    ctx.congr(hms0, (Var("_x", A), s.neg(Var("_x", A)))),
                    ctx.ring_eq(s.neg(s.zero), s.zero, using=hr),
                )
            )
    r1_0, _r2_0, m0 = ctx.intro(), ctx.intro(), ctx.intro()
    hlt12, hlt2n, heq12 = ctx.intro(), ctx.intro(), ctx.intro()
    d0, hd0 = ctx.obtain(hlt12)
    ctx.exact(
        ctx.mp(
            ctx.mp(
                ctx.spec(hgap, d0, r1_0, m0),
                ctx.subst(ctx.symm(hd0), hlt2n, (Var("_x", Nat), NO.lt(Var("_x", Nat), n0))),
            ),
            ctx.subst(
                ctx.symm(hd0),
                heq12,
                (Var("_x", Nat), vec_eq_on(n0, _app(m0, r1_0), _app(m0, Var("_x", Nat)))),
            ),
        )
    )


@matrix.theorem
def alt_multilin_unique() -> Prop:
    """Uniqueness of alternating multilinear forms: `is_alt_multilin(n, F) → F(M) = F(I) · det(n, M)`."""
    fn = Var("fn", Fun(MA, A))
    return R.forall(
        ForAll(
            [n, fn],
            is_alt_multilin(R.add, R.mul, R.zero, n, fn)
            >> ForAll(
                M1, Eq(_app(fn, M1), R.mul(_app(fn, mat_id(R.zero, R.one)), det(*_rops(R), n, M1)))
            ),
        )
    )


@matrix.proof(alt_multilin_unique)
def _prove_alt_multilin_unique(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    hcm = P._add_cm(ctx, hr)
    hmon = ctx.and_left(hcm)
    hcs = P._comm_semiring_of(ctx, s, hr)
    b_succ = ctx.mp(_spec(ctx, bigop_range_succ, s.add, s.zero, sorts={"C": A}), hmon)
    id_m = mat_id(s.zero, s.one)
    _im, _iih = Var("_im", Nat), Var("_iih", A)
    _ebm, _ebih = Var("_ebm", Nat), Var("_ebih", VA)

    ctx.induction()
    with ctx.focus():  # n = 0
        f0 = ctx.intro()
        ham = ctx.intro()
        hcongr = ctx.and_left(ham)
        m0 = ctx.intro()
        ctx.rewrite(s.use(ctx, det_zero, hr, m0))
        heq0 = ctx.have(mat_eq_on(N.zero, N.zero, m0, id_m))
        with ctx.focus():
            ri, ci = ctx.intro(), ctx.intro()
            hlt = ctx.intro()
            ctx.intro()
            ctx.exact(
                ctx.absurd(
                    ctx.mp(_spec(ctx, NO.not_lt_zero, ri), hlt),
                    Eq(_app(_app(m0, ri), ci), _app(_app(id_m, ri), ci)),
                )
            )
        ctx.rewrite(ctx.mp(ctx.spec(hcongr, m0, id_m), heq0))
        ctx.ring(using=hr)
    with ctx.focus():  # n = S(n0)
        n0, ih = ctx.intro(), ctx.intro()
        f0 = ctx.intro()
        ham = ctx.intro()
        hcongr = ctx.and_left(ham)
        hlin = ctx.and_left(ctx.and_right(ham))
        halt_adj = ctx.and_right(ctx.and_right(ham))
        halt = ctx.mp(s.use(ctx, alt_multilin_alt, hr, N.succ(n0), f0), ham)
        hmove = ctx.mp(s.use(ctx, alt_multilin_move_row_zero, hr, N.succ(n0), f0), ham)
        m0 = ctx.intro()
        sn0 = N.succ(n0)
        rsn = range_list(sn0)

        # Helper 1: standard basis row e_j
        def e_row(jv: Term) -> Term:
            return Lam(Var("_ej", Nat), P._ite_nat(A, M.eqb(Var("_ej", Nat), jv), s.one, s.zero))

        # Helper 2: F(mat_set_row(m0, 0, Σ_{j < k} m0(0,j)·e_j)) = Σ_{j < k} m0(0,j)·F(mat_set_row(m0, 0, e_j))
        # Prove by induction on k ≤ S(n0)
        h0_lt = ctx.have(NO.lt(N.zero, sn0))
        with ctx.focus():
            ctx.exists(n0)
            ctx.ring()
        hrow0_exp = ctx.have(
            ForAll(
                k,
                Eq(
                    _app(
                        f0,
                        mat_set_row(
                            A,
                            m0,
                            N.zero,
                            Lam(
                                i,
                                bigop[Nat, A](
                                    s.add,
                                    s.zero,
                                    Lam(j, s.mul(_app(_app(m0, N.zero), j), _app(e_row(j), i))),
                                    range_list(k),
                                ),
                            ),
                        ),
                    ),
                    bigop[Nat, A](
                        s.add,
                        s.zero,
                        Lam(
                            j,
                            s.mul(
                                _app(_app(m0, N.zero), j),
                                _app(f0, mat_set_row(A, m0, N.zero, e_row(j))),
                            ),
                        ),
                        range_list(k),
                    ),
                ),
            )
        )
        with ctx.focus():
            ctx.induction()
            with ctx.focus():  # k = 0: row 0 is 0 = 0·e_0 + 0·e_0 → F = 0
                ctx.rewrite(
                    _spec(
                        ctx,
                        bigop_range_zero,
                        s.add,
                        s.zero,
                        Lam(
                            j,
                            s.mul(
                                _app(_app(m0, N.zero), j),
                                _app(f0, mat_set_row(A, m0, N.zero, e_row(j))),
                            ),
                        ),
                        sorts={"C": A},
                    )
                )
                r_z = Lam(
                    i,
                    bigop[Nat, A](
                        s.add,
                        s.zero,
                        Lam(j, s.mul(_app(_app(m0, N.zero), j), _app(e_row(j), i))),
                        range_list(N.zero),
                    ),
                )
                r_zz = vec_add(
                    s.add,
                    vec_smul(s.mul, s.zero, e_row(N.zero)),
                    vec_smul(s.mul, s.zero, e_row(N.zero)),
                )
                hz_eq = ctx.have(
                    mat_eq_on(
                        sn0, sn0, mat_set_row(A, m0, N.zero, r_z), mat_set_row(A, m0, N.zero, r_zz)
                    )
                )
                with ctx.focus():
                    ri, ci = ctx.intro(), ctx.intro()
                    ctx.intro()
                    ctx.intro()
                    heq, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, N.zero)}))
                    with ctx.focus():
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_eq(ctx, VA, ri, N.zero, r_z, _app(m0, ri), heq),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_eq(ctx, VA, ri, N.zero, r_zz, _app(m0, ri), heq),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rewrite(
                            _spec(
                                ctx,
                                bigop_range_zero,
                                s.add,
                                s.zero,
                                Lam(j, s.mul(_app(_app(m0, N.zero), j), _app(e_row(j), ci))),
                                sorts={"C": A},
                            )
                        )
                        ctx.ring(using=hr)
                    with ctx.focus():
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_ne(ctx, VA, ri, N.zero, r_z, _app(m0, ri), hne),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_ne(ctx, VA, ri, N.zero, r_zz, _app(m0, ri), hne),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rfl()
                ctx.rewrite(
                    ctx.mp(
                        ctx.spec(
                            hcongr,
                            mat_set_row(A, m0, N.zero, r_z),
                            mat_set_row(A, m0, N.zero, r_zz),
                        ),
                        hz_eq,
                    )
                )
                ctx.rewrite(
                    ctx.mp(
                        ctx.spec(hlin, N.zero, m0, s.zero, s.zero, e_row(N.zero), e_row(N.zero)),
                        h0_lt,
                    )
                )
                ctx.ring(using=hr)
            with ctx.focus():  # k = S(k0)
                k0, ihk = ctx.intro(), ctx.intro()
                ctx.rewrite(
                    ctx.spec(
                        b_succ,
                        Lam(
                            j,
                            s.mul(
                                _app(_app(m0, N.zero), j),
                                _app(f0, mat_set_row(A, m0, N.zero, e_row(j))),
                            ),
                        ),
                        k0,
                    )
                )
                r_sk = Lam(
                    i,
                    bigop[Nat, A](
                        s.add,
                        s.zero,
                        Lam(j, s.mul(_app(_app(m0, N.zero), j), _app(e_row(j), i))),
                        range_list(N.succ(k0)),
                    ),
                )
                r_k = Lam(
                    i,
                    bigop[Nat, A](
                        s.add,
                        s.zero,
                        Lam(j, s.mul(_app(_app(m0, N.zero), j), _app(e_row(j), i))),
                        range_list(k0),
                    ),
                )
                r_comb = vec_add(
                    s.add,
                    vec_smul(s.mul, s.one, r_k),
                    vec_smul(s.mul, _app(_app(m0, N.zero), k0), e_row(k0)),
                )
                hsk_eq = ctx.have(
                    mat_eq_on(
                        sn0,
                        sn0,
                        mat_set_row(A, m0, N.zero, r_sk),
                        mat_set_row(A, m0, N.zero, r_comb),
                    )
                )
                with ctx.focus():
                    ri, ci = ctx.intro(), ctx.intro()
                    ctx.intro()
                    ctx.intro()
                    heq, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, N.zero)}))
                    with ctx.focus():
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_eq(ctx, VA, ri, N.zero, r_sk, _app(m0, ri), heq),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_eq(ctx, VA, ri, N.zero, r_comb, _app(m0, ri), heq),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rewrite(
                            ctx.spec(
                                b_succ,
                                Lam(j, s.mul(_app(_app(m0, N.zero), j), _app(e_row(j), ci))),
                                k0,
                            )
                        )
                        ctx.ring(using=hr)
                    with ctx.focus():
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_ne(ctx, VA, ri, N.zero, r_sk, _app(m0, ri), hne),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_ne(ctx, VA, ri, N.zero, r_comb, _app(m0, ri), hne),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rfl()
                ctx.rewrite(
                    ctx.mp(
                        ctx.spec(
                            hcongr,
                            mat_set_row(A, m0, N.zero, r_sk),
                            mat_set_row(A, m0, N.zero, r_comb),
                        ),
                        hsk_eq,
                    )
                )
                ctx.rewrite(
                    ctx.mp(
                        ctx.spec(
                            hlin, N.zero, m0, s.one, _app(_app(m0, N.zero), k0), r_k, e_row(k0)
                        ),
                        h0_lt,
                    )
                )
                ctx.rewrite(ihk)
                ctx.ring(using=hr)

        # Row 0 of m0 equals Σ_{j < sn0} m0(0,j)·e_j on ci < sn0
        r_full = Lam(
            i,
            bigop[Nat, A](
                s.add,
                s.zero,
                Lam(j, s.mul(_app(_app(m0, N.zero), j), _app(e_row(j), i))),
                rsn,
            ),
        )
        hm0_eq = ctx.have(mat_eq_on(sn0, sn0, m0, mat_set_row(A, m0, N.zero, r_full)))
        with ctx.focus():
            ri, ci = ctx.intro(), ctx.intro()
            _hri, hci = ctx.intro(), ctx.intro()
            heq, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, N.zero)}))
            with ctx.focus():
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_eq(ctx, VA, ri, N.zero, r_full, _app(m0, ri), heq),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rewrite(heq)
                fe = Lam(j, s.mul(_app(_app(m0, N.zero), j), _app(e_row(j), ci)))
                hsg = ctx.have(Eq(bigop[Nat, A](s.add, s.zero, fe, rsn), _app(fe, ci)))
                with ctx.focus():
                    ctx.apply(
                        ctx.mp(
                            ctx.spec(
                                ctx.mp(
                                    _spec(
                                        ctx, PF.bigop_range_single, s.add, s.zero, sorts={"A": A}
                                    ),
                                    hcm,
                                ),
                                ci,
                                sn0,
                                fe,
                            ),
                            hci,
                        )
                    )
                    j1 = ctx.intro()
                    ctx.intro()
                    hj1_ne = ctx.intro()
                    hci_ne = ctx.have(_ne(ci, j1))
                    with ctx.focus():
                        he = ctx.intro()
                        ctx.exact(ctx.mp(hj1_ne, ctx.symm(he)))
                    ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, ci, j1), hci_ne))
                    ctx.rewrite(
                        _spec(ctx, _nat_rec_zero, s.zero, Lam([_im, _iih], s.one), sorts={"R": A})
                    )
                    ctx.ring(using=hr)
                ctx.rewrite(hsg)
                ctx.rewrite(_spec(ctx, M.eqb_self, ci))
                ctx.rewrite(
                    _spec(
                        ctx, _nat_rec_succ, s.zero, Lam([_im, _iih], s.one), N.zero, sorts={"R": A}
                    )
                )
                ctx.ring(using=hr)
            with ctx.focus():
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_ne(ctx, VA, ri, N.zero, r_full, _app(m0, ri), hne),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rfl()

        # Now prove F(m0) = F(id_m) · det(sn0, m0)!
        ctx.rewrite(ctx.mp(ctx.spec(hcongr, m0, mat_set_row(A, m0, N.zero, r_full)), hm0_eq))
        ctx.rewrite(ctx.spec(hrow0_exp, sn0))
        ctx.rewrite(s.use(ctx, det_succ, hr, n0, m0))
        f_det = Lam(
            j,
            s.mul(
                sign_pow(s.mul, s.one, s.neg, j),
                s.mul(_app(_app(m0, N.zero), j), det(*_rops(s), n0, mat_minor(m0, N.zero, j))),
            ),
        )
        ctx.rewrite(
            ctx.spec(
                ctx.mp(_spec(ctx, BN.bigop_mul_left, *s.ops[:4], sorts={"A": A}), hcs),
                _app(f0, id_m),
                f_det,
                rsn,
            )
        )
        ctx.apply(
            _spec(
                ctx,
                bigop_congr,
                s.add,
                s.zero,
                Lam(
                    j,
                    s.mul(
                        _app(_app(m0, N.zero), j), _app(f0, mat_set_row(A, m0, N.zero, e_row(j)))
                    ),
                ),
                Lam(j, s.mul(_app(f0, id_m), _app(f_det, j))),
                rsn,
                sorts={"A": Nat, "B": A},
            )
        )
        j0 = ctx.intro()
        hj_mem = ctx.intro()
        hj_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, sn0, j0)), hj_mem)

        # Show F(mat_set_row(m0, 0, e_{j0})) = F(mat_embed_e0(j0, minor(m0, 0, j0)))
        # by zeroing column j0 in rows 1..k for k = 0..n0 via induction on k!
        mj_start = mat_set_row(A, m0, N.zero, e_row(j0))
        mj_emb = mat_embed_e0(s.zero, s.one, j0, mat_minor(m0, N.zero, j0))

        # Matrix that has column j0 zeroed in rows 1..k (i.e. for 0 < i ≤ k, entry (i, j0) = 0)
        def zero_col_upto(k_t: Term) -> Term:
            mi, mj = Var("_zci", Nat), Var("_zcj", Nat)
            return Lam(
                [mi, mj],
                P._ite_nat(
                    A,
                    M.eqb(mi, N.zero),
                    _app(e_row(j0), mj),
                    P._ite_nat(
                        A,
                        P._le_b(mi, k_t),
                        P._ite_nat(A, M.eqb(mj, j0), s.zero, _app(_app(m0, mi), mj)),
                        _app(_app(m0, mi), mj),
                    ),
                ),
            )

        hzero_col = ctx.have(
            ForAll(
                k,
                NO.le(k, n0) >> Eq(_app(f0, mj_start), _app(f0, zero_col_upto(k))),
            )
        )
        with ctx.focus():
            ctx.induction()
            with ctx.focus():  # k = 0: zero_col_upto(0) agrees with mj_start
                ctx.intro()
                heq_z0 = ctx.have(mat_eq_on(sn0, sn0, mj_start, zero_col_upto(N.zero)))
                with ctx.focus():
                    ri, ci = ctx.intro(), ctx.intro()
                    ctx.intro()
                    ctx.intro()
                    he0, hne0 = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, N.zero)}))
                    with ctx.focus():
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_eq(ctx, VA, ri, N.zero, e_row(j0), _app(m0, ri), he0),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_eq, ri, N.zero), he0))
                        ctx.rewrite(
                            _spec(
                                ctx,
                                _nat_rec_succ,
                                P._ite_nat(
                                    A,
                                    P._le_b(ri, N.zero),
                                    P._ite_nat(A, M.eqb(ci, j0), s.zero, _app(_app(m0, ri), ci)),
                                    _app(_app(m0, ri), ci),
                                ),
                                Lam([_im, _iih], _app(e_row(j0), ci)),
                                N.zero,
                                sorts={"R": A},
                            )
                        )
                        ctx.rfl()
                    with ctx.focus():
                        rp, hrp = M.succ_of_ne_zero(ctx, ri, hne0)
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_ne(ctx, VA, ri, N.zero, e_row(j0), _app(m0, ri), hne0),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, ri, N.zero), hne0))
                        h0_lt_r = ctx.have(NO.lt(N.zero, ri))
                        with ctx.focus():
                            ctx.exists(rp)
                            ctx.rewrite(hrp)
                            ctx.ring()
                        ctx.rewrite(
                            ctx.mp(
                                _spec(
                                    ctx,
                                    P.ite_nat_le_false,
                                    ri,
                                    N.zero,
                                    P._ite_nat(A, M.eqb(ci, j0), s.zero, _app(_app(m0, ri), ci)),
                                    _app(_app(m0, ri), ci),
                                    sorts={"A": A},
                                ),
                                h0_lt_r,
                            )
                        )
                        ctx.rewrite(
                            _spec(
                                ctx,
                                _nat_rec_zero,
                                _app(_app(m0, ri), ci),
                                Lam([_im, _iih], _app(e_row(j0), ci)),
                                sorts={"R": A},
                            )
                        )
                        ctx.rfl()
                ctx.exact(ctx.mp(ctx.spec(hcongr, mj_start, zero_col_upto(N.zero)), heq_z0))
            with (
                ctx.focus()
            ):  # k = S(k0): zero_col_upto(S(k0)) subtracts m0(S(k0), j0) · e_{j0} from row S(k0)
                k0, ihk = ctx.intro(), ctx.intro()
                hsk_le = ctx.intro()  # S(k0) ≤ n0 → S(k0) < S(n0) and k0 ≤ n0
                hk_le = ctx.mp(
                    ctx.mp(_spec(ctx, NO.le_trans, k0, N.succ(k0), n0), LA._le_succ(ctx, k0)),
                    hsk_le,
                )
                hsk_lt = ctx.mp(_spec(ctx, NO.succ_le_succ, N.succ(k0), n0), hsk_le)
                ctx.rewrite(ctx.mp(ihk, hk_le))
                zk = zero_col_upto(k0)
                zsk = zero_col_upto(N.succ(k0))
                # Row S(k0) of zsk is 1 · row(zk, S(k0)) + (-m0(S(k0), j0)) · e_{j0}
                r_comb = vec_add(
                    s.add,
                    vec_smul(s.mul, s.one, _app(zk, N.succ(k0))),
                    vec_smul(s.mul, s.neg(_app(_app(m0, N.succ(k0)), j0)), e_row(j0)),
                )
                hz_step = ctx.have(mat_eq_on(sn0, sn0, zsk, mat_set_row(A, zk, N.succ(k0), r_comb)))
                with ctx.focus():
                    ri, ci = ctx.intro(), ctx.intro()
                    ctx.intro()
                    ctx.intro()
                    heq, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, N.succ(k0))}))
                    with ctx.focus():
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_eq(ctx, VA, ri, N.succ(k0), r_comb, _app(zk, ri), heq),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rewrite(heq)
                        hsk_ne0 = _spec(ctx, N.succ_ne_zero, k0)
                        ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, N.succ(k0), N.zero), hsk_ne0))
                        ctx.rewrite(
                            ctx.mp(
                                _spec(
                                    ctx,
                                    P.ite_nat_le_true,
                                    N.succ(k0),
                                    N.succ(k0),
                                    P._ite_nat(
                                        A, M.eqb(ci, j0), s.zero, _app(_app(m0, N.succ(k0)), ci)
                                    ),
                                    _app(_app(m0, N.succ(k0)), ci),
                                    sorts={"A": A},
                                ),
                                _spec(ctx, NO.le_refl, N.succ(k0)),
                            )
                        )
                        ctx.rewrite(
                            ctx.mp(
                                _spec(
                                    ctx,
                                    P.ite_nat_le_false,
                                    N.succ(k0),
                                    k0,
                                    P._ite_nat(
                                        A, M.eqb(ci, j0), s.zero, _app(_app(m0, N.succ(k0)), ci)
                                    ),
                                    _app(_app(m0, N.succ(k0)), ci),
                                    sorts={"A": A},
                                ),
                                _spec(ctx, NO.lt_succ, k0),
                            )
                        )
                        ctx.rewrite(
                            _spec(
                                ctx,
                                _nat_rec_zero,
                                P._ite_nat(
                                    A, M.eqb(ci, j0), s.zero, _app(_app(m0, N.succ(k0)), ci)
                                ),
                                Lam([_im, _iih], _app(e_row(j0), ci)),
                                sorts={"R": A},
                            )
                        )
                        ctx.rewrite(
                            _spec(
                                ctx,
                                _nat_rec_zero,
                                _app(_app(m0, N.succ(k0)), ci),
                                Lam([_im, _iih], _app(e_row(j0), ci)),
                                sorts={"R": A},
                            )
                        )
                        hcj_eq, hcj_ne = ctx.cases(ctx.thm(em, {EM_P: Eq(ci, j0)}))
                        with ctx.focus():
                            ctx.rewrite(hcj_eq)
                            ctx.rewrite(_spec(ctx, M.eqb_self, j0))
                            ctx.rewrite(
                                _spec(
                                    ctx,
                                    _nat_rec_succ,
                                    _app(_app(m0, N.succ(k0)), j0),
                                    Lam([_im, _iih], s.zero),
                                    N.zero,
                                    sorts={"R": A},
                                )
                            )
                            ctx.rewrite(
                                _spec(
                                    ctx,
                                    _nat_rec_succ,
                                    s.zero,
                                    Lam([_im, _iih], s.one),
                                    N.zero,
                                    sorts={"R": A},
                                )
                            )
                            ctx.ring(using=hr)
                        with ctx.focus():
                            ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, ci, j0), hcj_ne))
                            ctx.rewrite(
                                _spec(
                                    ctx,
                                    _nat_rec_zero,
                                    _app(_app(m0, N.succ(k0)), ci),
                                    Lam([_im, _iih], s.zero),
                                    sorts={"R": A},
                                )
                            )
                            ctx.rewrite(
                                _spec(
                                    ctx,
                                    _nat_rec_zero,
                                    s.zero,
                                    Lam([_im, _iih], s.one),
                                    sorts={"R": A},
                                )
                            )
                            ctx.ring(using=hr)
                    with ctx.focus():
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_ne(ctx, VA, ri, N.succ(k0), r_comb, _app(zk, ri), hne),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        # For ri ≠ S(k0), ri ≤ S(k0) ↔ ri ≤ k0!
                        h1, h2 = ctx.cases(_spec(ctx, NO.le_total, ri, k0))
                        with ctx.focus():  # ri ≤ k0 → ri ≤ S(k0)
                            hr_le_sk = ctx.mp(
                                ctx.mp(_spec(ctx, NO.le_trans, ri, k0, N.succ(k0)), h1),
                                LA._le_succ(ctx, k0),
                            )
                            ctx.rewrite(
                                ctx.mp(
                                    _spec(
                                        ctx,
                                        P.ite_nat_le_true,
                                        ri,
                                        N.succ(k0),
                                        P._ite_nat(
                                            A, M.eqb(ci, j0), s.zero, _app(_app(m0, ri), ci)
                                        ),
                                        _app(_app(m0, ri), ci),
                                        sorts={"A": A},
                                    ),
                                    hr_le_sk,
                                )
                            )
                            ctx.rewrite(
                                ctx.mp(
                                    _spec(
                                        ctx,
                                        P.ite_nat_le_true,
                                        ri,
                                        k0,
                                        P._ite_nat(
                                            A, M.eqb(ci, j0), s.zero, _app(_app(m0, ri), ci)
                                        ),
                                        _app(_app(m0, ri), ci),
                                        sorts={"A": A},
                                    ),
                                    h1,
                                )
                            )
                            ctx.rfl()
                        with ctx.focus():  # k0 ≤ ri
                            hlt_r, heq_r = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, k0, ri), h2))
                            with ctx.focus():  # S(k0) ≤ ri and ri ≠ S(k0) → S(k0) < ri
                                hlt_sk, heq_sk = ctx.cases(
                                    ctx.mp(_spec(ctx, NO.le_lt_or_eq, N.succ(k0), ri), hlt_r)
                                )
                                with ctx.focus():
                                    ctx.rewrite(
                                        ctx.mp(
                                            _spec(
                                                ctx,
                                                P.ite_nat_le_false,
                                                ri,
                                                N.succ(k0),
                                                P._ite_nat(
                                                    A, M.eqb(ci, j0), s.zero, _app(_app(m0, ri), ci)
                                                ),
                                                _app(_app(m0, ri), ci),
                                                sorts={"A": A},
                                            ),
                                            hlt_sk,
                                        )
                                    )
                                    ctx.rewrite(
                                        ctx.mp(
                                            _spec(
                                                ctx,
                                                P.ite_nat_le_false,
                                                ri,
                                                k0,
                                                P._ite_nat(
                                                    A, M.eqb(ci, j0), s.zero, _app(_app(m0, ri), ci)
                                                ),
                                                _app(_app(m0, ri), ci),
                                                sorts={"A": A},
                                            ),
                                            hlt_r,
                                        )
                                    )
                                    ctx.rfl()
                                with ctx.focus():
                                    ctx.exact(
                                        ctx.absurd(
                                            ctx.mp(hne, ctx.symm(heq_sk)), ctx.goals[0].target
                                        )
                                    )
                            with ctx.focus():  # k0 = ri → ri ≤ k0
                                hr_le = ctx.have(NO.le(ri, k0))
                                with ctx.focus():
                                    ctx.exists(N.zero)
                                    ctx.exact(
                                        ctx.trans(_spec(ctx, N.add_zero, ri), ctx.symm(heq_r))
                                    )
                                hr_le_sk = ctx.mp(
                                    ctx.mp(_spec(ctx, NO.le_trans, ri, k0, N.succ(k0)), hr_le),
                                    LA._le_succ(ctx, k0),
                                )
                                ctx.rewrite(
                                    ctx.mp(
                                        _spec(
                                            ctx,
                                            P.ite_nat_le_true,
                                            ri,
                                            N.succ(k0),
                                            P._ite_nat(
                                                A, M.eqb(ci, j0), s.zero, _app(_app(m0, ri), ci)
                                            ),
                                            _app(_app(m0, ri), ci),
                                            sorts={"A": A},
                                        ),
                                        hr_le_sk,
                                    )
                                )
                                ctx.rewrite(
                                    ctx.mp(
                                        _spec(
                                            ctx,
                                            P.ite_nat_le_true,
                                            ri,
                                            k0,
                                            P._ite_nat(
                                                A, M.eqb(ci, j0), s.zero, _app(_app(m0, ri), ci)
                                            ),
                                            _app(_app(m0, ri), ci),
                                            sorts={"A": A},
                                        ),
                                        hr_le,
                                    )
                                )
                                ctx.rfl()
                # Also mat_set_row(zk, S(k0), e_{j0}) has row 0 = row S(k0) = e_{j0} → F = 0 by halt!
                hdup0 = ctx.have(Eq(_app(f0, mat_set_row(A, zk, N.succ(k0), e_row(j0))), s.zero))
                with ctx.focus():
                    h0_lt_sk = ctx.have(NO.lt(N.zero, N.succ(k0)))
                    with ctx.focus():
                        ctx.exists(k0)
                        ctx.ring()
                    ctx.apply(
                        ctx.mp(
                            ctx.mp(
                                ctx.spec(
                                    halt,
                                    N.zero,
                                    N.succ(k0),
                                    mat_set_row(A, zk, N.succ(k0), e_row(j0)),
                                ),
                                h0_lt_sk,
                            ),
                            hsk_lt,
                        )
                    )
                    ci = ctx.intro()
                    ctx.intro()
                    h0_ne_sk = ctx.have(_ne(N.zero, N.succ(k0)))
                    with ctx.focus():
                        he = ctx.intro()
                        ctx.exact(ctx.mp(_spec(ctx, N.succ_ne_zero, k0), ctx.symm(he)))
                    ctx.rewrite(
                        ctx.congr(
                            LA._ite_ne(
                                ctx, VA, N.zero, N.succ(k0), e_row(j0), _app(zk, N.zero), h0_ne_sk
                            ),
                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                        )
                    )
                    ctx.rewrite(
                        ctx.congr(
                            LA._ite_eq(
                                ctx,
                                VA,
                                N.succ(k0),
                                N.succ(k0),
                                e_row(j0),
                                _app(zk, N.succ(k0)),
                                ctx.refl(N.succ(k0)),
                            ),
                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                        )
                    )
                    ctx.rewrite(_spec(ctx, M.eqb_self, N.zero))
                    ctx.rewrite(
                        _spec(
                            ctx,
                            _nat_rec_succ,
                            P._ite_nat(
                                A,
                                P._le_b(N.zero, k0),
                                P._ite_nat(A, M.eqb(ci, j0), s.zero, _app(_app(m0, N.zero), ci)),
                                _app(_app(m0, N.zero), ci),
                            ),
                            Lam([_im, _iih], _app(e_row(j0), ci)),
                            N.zero,
                            sorts={"R": A},
                        )
                    )
                    ctx.rfl()
                # Also mat_set_row(zk, S(k0), zk(S(k0))) agrees with zk
                hself_eq = ctx.have(
                    mat_eq_on(sn0, sn0, mat_set_row(A, zk, N.succ(k0), _app(zk, N.succ(k0))), zk)
                )
                with ctx.focus():
                    ri, ci = ctx.intro(), ctx.intro()
                    ctx.intro()
                    ctx.intro()
                    he, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, N.succ(k0))}))
                    with ctx.focus():
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_eq(
                                    ctx, VA, ri, N.succ(k0), _app(zk, N.succ(k0)), _app(zk, ri), he
                                ),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rewrite(he)
                        ctx.rfl()
                    with ctx.focus():
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_ne(
                                    ctx, VA, ri, N.succ(k0), _app(zk, N.succ(k0)), _app(zk, ri), hne
                                ),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rfl()
                ctx.rewrite(
                    ctx.mp(ctx.spec(hcongr, zsk, mat_set_row(A, zk, N.succ(k0), r_comb)), hz_step)
                )
                ctx.rewrite(
                    ctx.mp(
                        ctx.spec(
                            hlin,
                            N.succ(k0),
                            zk,
                            s.one,
                            s.neg(_app(_app(m0, N.succ(k0)), j0)),
                            _app(zk, N.succ(k0)),
                            e_row(j0),
                        ),
                        hsk_lt,
                    )
                )
                ctx.rewrite(
                    ctx.mp(
                        ctx.spec(hcongr, mat_set_row(A, zk, N.succ(k0), _app(zk, N.succ(k0))), zk),
                        hself_eq,
                    )
                )
                ctx.rewrite(hdup0)
                ctx.ring(using=hr)

        # zero_col_upto(n0) agrees with mj_emb on sn0 × sn0!
        hz_emb = ctx.have(mat_eq_on(sn0, sn0, zero_col_upto(n0), mj_emb))
        with ctx.focus():
            ri, ci = ctx.intro(), ctx.intro()
            hri, _hci = ctx.intro(), ctx.intro()
            row0_e = Lam(
                Var("_ebj", Nat), P._ite_nat(A, M.eqb(Var("_ebj", Nat), j0), s.one, s.zero)
            )
            row_s_e = Lam(
                Var("_ebj", Nat),
                P._ite_nat(
                    A,
                    M.eqb(Var("_ebj", Nat), j0),
                    s.zero,
                    P._ite_nat(
                        A,
                        P._le_b(N.succ(Var("_ebj", Nat)), j0),
                        _app(_app(mat_minor(m0, N.zero, j0), _ebm), Var("_ebj", Nat)),
                        _app(_app(mat_minor(m0, N.zero, j0), _ebm), M.pred(Var("_ebj", Nat))),
                    ),
                ),
            )
            step_e = Lam([_ebm, _ebih], row_s_e)
            he0, hne0 = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, N.zero)}))
            with ctx.focus():
                ctx.rewrite(he0)
                ctx.rewrite(_spec(ctx, M.eqb_self, N.zero))
                ctx.rewrite(
                    _spec(
                        ctx,
                        _nat_rec_succ,
                        P._ite_nat(
                            A,
                            P._le_b(N.zero, n0),
                            P._ite_nat(A, M.eqb(ci, j0), s.zero, _app(_app(m0, N.zero), ci)),
                            _app(_app(m0, N.zero), ci),
                        ),
                        Lam([_im, _iih], _app(e_row(j0), ci)),
                        N.zero,
                        sorts={"R": A},
                    )
                )
                ctx.rewrite(
                    ctx.congr(
                        _spec(ctx, _nat_rec_zero, row0_e, step_e, sorts={"R": VA}),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rfl()
            with ctx.focus():
                rp, hrp = M.succ_of_ne_zero(ctx, ri, hne0)
                hri_le = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, ri, n0), hri)
                ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, ri, N.zero), hne0))
                ctx.rewrite(
                    ctx.mp(
                        _spec(
                            ctx,
                            P.ite_nat_le_true,
                            ri,
                            n0,
                            P._ite_nat(A, M.eqb(ci, j0), s.zero, _app(_app(m0, ri), ci)),
                            _app(_app(m0, ri), ci),
                            sorts={"A": A},
                        ),
                        hri_le,
                    )
                )
                ctx.rewrite(
                    _spec(
                        ctx,
                        _nat_rec_zero,
                        P._ite_nat(A, M.eqb(ci, j0), s.zero, _app(_app(m0, ri), ci)),
                        Lam([_im, _iih], _app(e_row(j0), ci)),
                        sorts={"R": A},
                    )
                )
                ctx.rewrite(hrp)
                ctx.rewrite(
                    ctx.congr(
                        _spec(ctx, _nat_rec_succ, row0_e, step_e, rp, sorts={"R": VA}),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rewrite(_spec(ctx, skip_zero, rp))
                hcj_eq, hcj_ne = ctx.cases(ctx.thm(em, {EM_P: Eq(ci, j0)}))
                with ctx.focus():
                    ctx.rewrite(hcj_eq)
                    ctx.rewrite(_spec(ctx, M.eqb_self, j0))
                    ctx.rewrite(
                        _spec(
                            ctx,
                            _nat_rec_succ,
                            _app(_app(m0, N.succ(rp)), j0),
                            Lam([_im, _iih], s.zero),
                            N.zero,
                            sorts={"R": A},
                        )
                    )
                    ctx.rewrite(
                        _spec(
                            ctx,
                            _nat_rec_succ,
                            P._ite_nat(
                                A,
                                P._le_b(N.succ(j0), j0),
                                _app(_app(m0, N.succ(rp)), skip_idx(j0, j0)),
                                _app(_app(m0, N.succ(rp)), skip_idx(j0, M.pred(j0))),
                            ),
                            Lam([_im, _iih], s.zero),
                            N.zero,
                            sorts={"R": A},
                        )
                    )
                    ctx.rfl()
                with ctx.focus():
                    ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, ci, j0), hcj_ne))
                    ctx.rewrite(
                        _spec(
                            ctx,
                            _nat_rec_zero,
                            _app(_app(m0, N.succ(rp)), ci),
                            Lam([_im, _iih], s.zero),
                            sorts={"R": A},
                        )
                    )
                    ctx.rewrite(
                        _spec(
                            ctx,
                            _nat_rec_zero,
                            P._ite_nat(
                                A,
                                P._le_b(N.succ(ci), j0),
                                _app(_app(m0, N.succ(rp)), skip_idx(j0, ci)),
                                _app(_app(m0, N.succ(rp)), skip_idx(j0, M.pred(ci))),
                            ),
                            Lam([_im, _iih], s.zero),
                            sorts={"R": A},
                        )
                    )
                    h1, h2 = ctx.cases(_spec(ctx, NO.le_total, N.succ(ci), j0))
                    with ctx.focus():  # ci < j0
                        ctx.rewrite(
                            ctx.mp(
                                _spec(
                                    ctx,
                                    P.ite_nat_le_true,
                                    N.succ(ci),
                                    j0,
                                    _app(_app(m0, N.succ(rp)), skip_idx(j0, ci)),
                                    _app(_app(m0, N.succ(rp)), skip_idx(j0, M.pred(ci))),
                                    sorts={"A": A},
                                ),
                                h1,
                            )
                        )
                        ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, j0, ci), h1))
                        ctx.rfl()
                    with ctx.focus():  # j0 ≤ S(ci) → since ci ≠ j0, j0 < ci, so j0 ≤ pred(ci) and S(pred(ci)) = ci!
                        hlt_j, heq_j = ctx.cases(
                            ctx.mp(_spec(ctx, NO.le_lt_or_eq, j0, N.succ(ci)), h2)
                        )
                        with ctx.focus():  # j0 ≤ ci and ci ≠ j0 → j0 < ci
                            hj_le_c = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, j0, ci), hlt_j)
                            hj_lt_c, hj_eq_c = ctx.cases(
                                ctx.mp(_spec(ctx, NO.le_lt_or_eq, j0, ci), hj_le_c)
                            )
                            with ctx.focus():  # S(j0) ≤ ci
                                hci_ne0 = ctx.have(_ne(ci, N.zero))
                                with ctx.focus():
                                    hz = ctx.intro()
                                    ctx.exact(
                                        ctx.mp(
                                            _spec(ctx, NO.not_lt_zero, j0),
                                            ctx.subst(
                                                hz,
                                                hj_lt_c,
                                                (Var("_x", Nat), NO.lt(j0, Var("_x", Nat))),
                                            ),
                                        )
                                    )
                                cp, hcp = M.succ_of_ne_zero(ctx, ci, hci_ne0)
                                hj_le_cp = ctx.mp(
                                    _spec(ctx, NO.le_of_succ_le_succ, j0, cp),
                                    ctx.subst(
                                        hcp, hj_lt_c, (Var("_x", Nat), NO.lt(j0, Var("_x", Nat)))
                                    ),
                                )
                                ctx.rewrite(
                                    ctx.mp(
                                        _spec(
                                            ctx,
                                            P.ite_nat_le_false,
                                            N.succ(ci),
                                            j0,
                                            _app(_app(m0, N.succ(rp)), skip_idx(j0, ci)),
                                            _app(_app(m0, N.succ(rp)), skip_idx(j0, M.pred(ci))),
                                            sorts={"A": A},
                                        ),
                                        hlt_j,
                                    )
                                )
                                ctx.rewrite(hcp)
                                ctx.rewrite(_spec(ctx, M.pred_succ, cp))
                                ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, j0, cp), hj_le_cp))
                                ctx.rfl()
                            with ctx.focus():
                                ctx.exact(
                                    ctx.absurd(
                                        ctx.mp(hcj_ne, ctx.symm(hj_eq_c)), ctx.goals[0].target
                                    )
                                )
                        with ctx.focus():  # j0 = S(ci) → ci < j0
                            hc_lt_j = ctx.have(NO.lt(ci, j0))
                            with ctx.focus():
                                ctx.exists(N.zero)
                                ctx.exact(
                                    ctx.trans(_spec(ctx, N.add_zero, N.succ(ci)), ctx.symm(heq_j))
                                )
                            ctx.rewrite(
                                ctx.mp(
                                    _spec(
                                        ctx,
                                        P.ite_nat_le_true,
                                        N.succ(ci),
                                        j0,
                                        _app(_app(m0, N.succ(rp)), skip_idx(j0, ci)),
                                        _app(_app(m0, N.succ(rp)), skip_idx(j0, M.pred(ci))),
                                        sorts={"A": A},
                                    ),
                                    hc_lt_j,
                                )
                            )
                            ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, j0, ci), hc_lt_j))
                            ctx.rfl()

        # Define G_j(N) = f0(mat_embed_e0(j0, N)) and apply IH!
        g_j = Lam(M1, _app(f0, mat_embed_e0(s.zero, s.one, j0, M1)))
        hgj_am = ctx.have(is_alt_multilin(s.add, s.mul, s.zero, n0, g_j))
        with ctx.focus():
            ctx.split()
            with ctx.focus():  # congr
                ma, mb = ctx.intro(), ctx.intro()
                heq_ab = ctx.intro()
                ctx.apply(
                    ctx.spec(
                        hcongr,
                        mat_embed_e0(s.zero, s.one, j0, ma),
                        mat_embed_e0(s.zero, s.one, j0, mb),
                    )
                )
                ri, ci = ctx.intro(), ctx.intro()
                hri, hci = ctx.intro(), ctx.intro()

                def _emb_step(mm_t: Term) -> Term:
                    Lam(Var("_ebj", Nat), P._ite_nat(A, M.eqb(Var("_ebj", Nat), j0), s.one, s.zero))
                    rs_e = Lam(
                        Var("_ebj", Nat),
                        P._ite_nat(
                            A,
                            M.eqb(Var("_ebj", Nat), j0),
                            s.zero,
                            P._ite_nat(
                                A,
                                P._le_b(N.succ(Var("_ebj", Nat)), j0),
                                _app(_app(mm_t, _ebm), Var("_ebj", Nat)),
                                _app(_app(mm_t, _ebm), M.pred(Var("_ebj", Nat))),
                            ),
                        ),
                    )
                    return Lam([_ebm, _ebih], rs_e)

                r0_e = Lam(
                    Var("_ebj", Nat), P._ite_nat(A, M.eqb(Var("_ebj", Nat), j0), s.one, s.zero)
                )
                he0, hne0 = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, N.zero)}))
                with ctx.focus():
                    ctx.rewrite(he0)
                    ctx.rewrite(
                        ctx.congr(
                            _spec(ctx, _nat_rec_zero, r0_e, _emb_step(ma), sorts={"R": VA}),
                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                        )
                    )
                    ctx.rewrite(
                        ctx.congr(
                            _spec(ctx, _nat_rec_zero, r0_e, _emb_step(mb), sorts={"R": VA}),
                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                        )
                    )
                    ctx.rfl()
                with ctx.focus():
                    rp, hrp = M.succ_of_ne_zero(ctx, ri, hne0)
                    hrp_lt = ctx.mp(
                        _spec(ctx, NO.le_of_succ_le_succ, N.succ(rp), n0),
                        ctx.subst(hrp, hri, (Var("_x", Nat), NO.lt(Var("_x", Nat), sn0))),
                    )
                    ctx.rewrite(hrp)
                    ctx.rewrite(
                        ctx.congr(
                            _spec(ctx, _nat_rec_succ, r0_e, _emb_step(ma), rp, sorts={"R": VA}),
                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                        )
                    )
                    ctx.rewrite(
                        ctx.congr(
                            _spec(ctx, _nat_rec_succ, r0_e, _emb_step(mb), rp, sorts={"R": VA}),
                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                        )
                    )
                    hcj_eq, hcj_ne = ctx.cases(ctx.thm(em, {EM_P: Eq(ci, j0)}))
                    with ctx.focus():
                        ctx.rewrite(hcj_eq)
                        ctx.rewrite(_spec(ctx, M.eqb_self, j0))
                        ctx.rewrite(
                            _spec(
                                ctx,
                                _nat_rec_succ,
                                P._ite_nat(
                                    A,
                                    P._le_b(N.succ(j0), j0),
                                    _app(_app(ma, rp), j0),
                                    _app(_app(ma, rp), M.pred(j0)),
                                ),
                                Lam([_im, _iih], s.zero),
                                N.zero,
                                sorts={"R": A},
                            )
                        )
                        ctx.rewrite(
                            _spec(
                                ctx,
                                _nat_rec_succ,
                                P._ite_nat(
                                    A,
                                    P._le_b(N.succ(j0), j0),
                                    _app(_app(mb, rp), j0),
                                    _app(_app(mb, rp), M.pred(j0)),
                                ),
                                Lam([_im, _iih], s.zero),
                                N.zero,
                                sorts={"R": A},
                            )
                        )
                        ctx.rfl()
                    with ctx.focus():
                        ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, ci, j0), hcj_ne))
                        ctx.rewrite(
                            _spec(
                                ctx,
                                _nat_rec_zero,
                                P._ite_nat(
                                    A,
                                    P._le_b(N.succ(ci), j0),
                                    _app(_app(ma, rp), ci),
                                    _app(_app(ma, rp), M.pred(ci)),
                                ),
                                Lam([_im, _iih], s.zero),
                                sorts={"R": A},
                            )
                        )
                        ctx.rewrite(
                            _spec(
                                ctx,
                                _nat_rec_zero,
                                P._ite_nat(
                                    A,
                                    P._le_b(N.succ(ci), j0),
                                    _app(_app(mb, rp), ci),
                                    _app(_app(mb, rp), M.pred(ci)),
                                ),
                                Lam([_im, _iih], s.zero),
                                sorts={"R": A},
                            )
                        )
                        h1, h2 = ctx.cases(_spec(ctx, NO.le_total, N.succ(ci), j0))
                        with ctx.focus():
                            ctx.rewrite(
                                ctx.mp(
                                    _spec(
                                        ctx,
                                        P.ite_nat_le_true,
                                        N.succ(ci),
                                        j0,
                                        _app(_app(ma, rp), ci),
                                        _app(_app(ma, rp), M.pred(ci)),
                                        sorts={"A": A},
                                    ),
                                    h1,
                                )
                            )
                            ctx.rewrite(
                                ctx.mp(
                                    _spec(
                                        ctx,
                                        P.ite_nat_le_true,
                                        N.succ(ci),
                                        j0,
                                        _app(_app(mb, rp), ci),
                                        _app(_app(mb, rp), M.pred(ci)),
                                        sorts={"A": A},
                                    ),
                                    h1,
                                )
                            )
                            # ci < j0 < S(n0) → ci < n0
                            hj_le_n = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, j0, n0), hj_lt)
                            hci_lt_n = ctx.mp(
                                ctx.mp(_spec(ctx, NO.le_trans, N.succ(ci), j0, n0), h1), hj_le_n
                            )
                            ctx.exact(ctx.mp(ctx.mp(ctx.spec(heq_ab, rp, ci), hrp_lt), hci_lt_n))
                        with ctx.focus():
                            hlt_j, heq_j = ctx.cases(
                                ctx.mp(_spec(ctx, NO.le_lt_or_eq, j0, N.succ(ci)), h2)
                            )
                            with ctx.focus():
                                hj_le_c = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, j0, ci), hlt_j)
                                hj_lt_c, hj_eq_c = ctx.cases(
                                    ctx.mp(_spec(ctx, NO.le_lt_or_eq, j0, ci), hj_le_c)
                                )
                                with ctx.focus():
                                    ctx.rewrite(
                                        ctx.mp(
                                            _spec(
                                                ctx,
                                                P.ite_nat_le_false,
                                                N.succ(ci),
                                                j0,
                                                _app(_app(ma, rp), ci),
                                                _app(_app(ma, rp), M.pred(ci)),
                                                sorts={"A": A},
                                            ),
                                            hlt_j,
                                        )
                                    )
                                    ctx.rewrite(
                                        ctx.mp(
                                            _spec(
                                                ctx,
                                                P.ite_nat_le_false,
                                                N.succ(ci),
                                                j0,
                                                _app(_app(mb, rp), ci),
                                                _app(_app(mb, rp), M.pred(ci)),
                                                sorts={"A": A},
                                            ),
                                            hlt_j,
                                        )
                                    )
                                    hci_ne0 = ctx.have(_ne(ci, N.zero))
                                    with ctx.focus():
                                        hz = ctx.intro()
                                        ctx.exact(
                                            ctx.mp(
                                                _spec(ctx, NO.not_lt_zero, j0),
                                                ctx.subst(
                                                    hz,
                                                    hj_lt_c,
                                                    (Var("_x", Nat), NO.lt(j0, Var("_x", Nat))),
                                                ),
                                            )
                                        )
                                    cp, hcp = M.succ_of_ne_zero(ctx, ci, hci_ne0)
                                    hcp_lt = ctx.mp(
                                        _spec(ctx, NO.le_of_succ_le_succ, N.succ(cp), n0),
                                        ctx.subst(
                                            hcp, hci, (Var("_x", Nat), NO.lt(Var("_x", Nat), sn0))
                                        ),
                                    )
                                    ctx.rewrite(hcp)
                                    ctx.rewrite(_spec(ctx, M.pred_succ, cp))
                                    ctx.exact(
                                        ctx.mp(ctx.mp(ctx.spec(heq_ab, rp, cp), hrp_lt), hcp_lt)
                                    )
                                with ctx.focus():
                                    ctx.exact(
                                        ctx.absurd(
                                            ctx.mp(hcj_ne, ctx.symm(hj_eq_c)), ctx.goals[0].target
                                        )
                                    )
                            with ctx.focus():
                                hc_lt_j = ctx.have(NO.lt(ci, j0))
                                with ctx.focus():
                                    ctx.exists(N.zero)
                                    ctx.exact(
                                        ctx.trans(
                                            _spec(ctx, N.add_zero, N.succ(ci)), ctx.symm(heq_j)
                                        )
                                    )
                                hj_le_n = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, j0, n0), hj_lt)
                                hci_lt_n = ctx.mp(
                                    ctx.mp(_spec(ctx, NO.le_trans, N.succ(ci), j0, n0), hc_lt_j),
                                    hj_le_n,
                                )
                                ctx.rewrite(
                                    ctx.mp(
                                        _spec(
                                            ctx,
                                            P.ite_nat_le_true,
                                            N.succ(ci),
                                            j0,
                                            _app(_app(ma, rp), ci),
                                            _app(_app(ma, rp), M.pred(ci)),
                                            sorts={"A": A},
                                        ),
                                        hc_lt_j,
                                    )
                                )
                                ctx.rewrite(
                                    ctx.mp(
                                        _spec(
                                            ctx,
                                            P.ite_nat_le_true,
                                            N.succ(ci),
                                            j0,
                                            _app(_app(mb, rp), ci),
                                            _app(_app(mb, rp), M.pred(ci)),
                                            sorts={"A": A},
                                        ),
                                        hc_lt_j,
                                    )
                                )
                                ctx.exact(
                                    ctx.mp(ctx.mp(ctx.spec(heq_ab, rp, ci), hrp_lt), hci_lt_n)
                                )
            with ctx.focus():
                ctx.split()
                with ctx.focus():  # row_linear of g_j at row r1 < n0 → row S(r1) < sn0 of f0
                    r1_0, ma, a1, b1, u1, v1 = [ctx.intro() for _ in range(6)]
                    hr1_lt = ctx.intro()
                    hsr1_lt = ctx.mp(_spec(ctx, NO.succ_le_succ, N.succ(r1_0), n0), hr1_lt)

                    def _emb_row(vec_x: Term) -> Term:
                        return Lam(
                            Var("_ebj", Nat),
                            P._ite_nat(
                                A,
                                M.eqb(Var("_ebj", Nat), j0),
                                s.zero,
                                P._ite_nat(
                                    A,
                                    P._le_b(N.succ(Var("_ebj", Nat)), j0),
                                    _app(vec_x, Var("_ebj", Nat)),
                                    _app(vec_x, M.pred(Var("_ebj", Nat))),
                                ),
                            ),
                        )

                    def _emb_set_eq(vec_x: Term, emb_rx: Term) -> Fact:
                        m_a = mat_embed_e0(s.zero, s.one, j0, mat_set_row(A, ma, r1_0, vec_x))
                        m_b = mat_set_row(
                            A, mat_embed_e0(s.zero, s.one, j0, ma), N.succ(r1_0), emb_rx
                        )
                        h = ctx.have(mat_eq_on(sn0, sn0, m_a, m_b))
                        with ctx.focus():
                            ri, ci = ctx.intro(), ctx.intro()
                            ctx.intro()
                            ctx.intro()
                            r0_e = Lam(
                                Var("_ebj", Nat),
                                P._ite_nat(A, M.eqb(Var("_ebj", Nat), j0), s.one, s.zero),
                            )

                            def _es(mm_t: Term) -> Term:
                                return Lam(
                                    [_ebm, _ebih],
                                    Lam(
                                        Var("_ebj", Nat),
                                        P._ite_nat(
                                            A,
                                            M.eqb(Var("_ebj", Nat), j0),
                                            s.zero,
                                            P._ite_nat(
                                                A,
                                                P._le_b(N.succ(Var("_ebj", Nat)), j0),
                                                _app(_app(mm_t, _ebm), Var("_ebj", Nat)),
                                                _app(_app(mm_t, _ebm), M.pred(Var("_ebj", Nat))),
                                            ),
                                        ),
                                    ),
                                )

                            he0, hne0 = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, N.zero)}))
                            with ctx.focus():
                                ctx.rewrite(he0)
                                h0_ne = ctx.have(_ne(N.zero, N.succ(r1_0)))
                                with ctx.focus():
                                    he = ctx.intro()
                                    ctx.exact(
                                        ctx.mp(_spec(ctx, N.succ_ne_zero, r1_0), ctx.symm(he))
                                    )
                                ctx.rewrite(
                                    ctx.congr(
                                        LA._ite_ne(
                                            ctx,
                                            VA,
                                            N.zero,
                                            N.succ(r1_0),
                                            emb_rx,
                                            _app(mat_embed_e0(s.zero, s.one, j0, ma), N.zero),
                                            h0_ne,
                                        ),
                                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                                    )
                                )
                                ctx.rewrite(
                                    ctx.congr(
                                        _spec(
                                            ctx,
                                            _nat_rec_zero,
                                            r0_e,
                                            _es(mat_set_row(A, ma, r1_0, vec_x)),
                                            sorts={"R": VA},
                                        ),
                                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                                    )
                                )
                                ctx.rewrite(
                                    ctx.congr(
                                        _spec(ctx, _nat_rec_zero, r0_e, _es(ma), sorts={"R": VA}),
                                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                                    )
                                )
                                ctx.rfl()
                            with ctx.focus():
                                rp, hrp = M.succ_of_ne_zero(ctx, ri, hne0)
                                ctx.rewrite(hrp)
                                he_r, hne_r = ctx.cases(ctx.thm(em, {EM_P: Eq(rp, r1_0)}))
                                with ctx.focus():
                                    hs_eq = ctx.congr(
                                        he_r, (Var("_x", Nat), N.succ(Var("_x", Nat)))
                                    )
                                    ctx.rewrite(
                                        ctx.congr(
                                            LA._ite_eq(
                                                ctx,
                                                VA,
                                                N.succ(rp),
                                                N.succ(r1_0),
                                                emb_rx,
                                                _app(
                                                    mat_embed_e0(s.zero, s.one, j0, ma), N.succ(rp)
                                                ),
                                                hs_eq,
                                            ),
                                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                                        )
                                    )
                                    ctx.rewrite(
                                        ctx.congr(
                                            _spec(
                                                ctx,
                                                _nat_rec_succ,
                                                r0_e,
                                                _es(mat_set_row(A, ma, r1_0, vec_x)),
                                                rp,
                                                sorts={"R": VA},
                                            ),
                                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                                        )
                                    )
                                    ctx.rewrite(
                                        ctx.congr(
                                            LA._ite_eq(
                                                ctx, VA, rp, r1_0, vec_x, _app(ma, rp), he_r
                                            ),
                                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                                        )
                                    )
                                    ctx.rewrite(
                                        ctx.congr(
                                            LA._ite_eq(
                                                ctx, VA, rp, r1_0, vec_x, _app(ma, rp), he_r
                                            ),
                                            (Var("_f", VA), _app(Var("_f", VA), M.pred(ci))),
                                        )
                                    )
                                    ctx.rfl()
                                with ctx.focus():
                                    hs_ne = ctx.have(_ne(N.succ(rp), N.succ(r1_0)))
                                    with ctx.focus():
                                        he = ctx.intro()
                                        ctx.exact(
                                            ctx.mp(
                                                hne_r, ctx.mp(_spec(ctx, N.succ_inj, rp, r1_0), he)
                                            )
                                        )
                                    ctx.rewrite(
                                        ctx.congr(
                                            LA._ite_ne(
                                                ctx,
                                                VA,
                                                N.succ(rp),
                                                N.succ(r1_0),
                                                emb_rx,
                                                _app(
                                                    mat_embed_e0(s.zero, s.one, j0, ma), N.succ(rp)
                                                ),
                                                hs_ne,
                                            ),
                                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                                        )
                                    )
                                    ctx.rewrite(
                                        ctx.congr(
                                            _spec(
                                                ctx,
                                                _nat_rec_succ,
                                                r0_e,
                                                _es(mat_set_row(A, ma, r1_0, vec_x)),
                                                rp,
                                                sorts={"R": VA},
                                            ),
                                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                                        )
                                    )
                                    ctx.rewrite(
                                        ctx.congr(
                                            _spec(
                                                ctx,
                                                _nat_rec_succ,
                                                r0_e,
                                                _es(ma),
                                                rp,
                                                sorts={"R": VA},
                                            ),
                                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                                        )
                                    )
                                    ctx.rewrite(
                                        ctx.congr(
                                            LA._ite_ne(
                                                ctx, VA, rp, r1_0, vec_x, _app(ma, rp), hne_r
                                            ),
                                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                                        )
                                    )
                                    ctx.rewrite(
                                        ctx.congr(
                                            LA._ite_ne(
                                                ctx, VA, rp, r1_0, vec_x, _app(ma, rp), hne_r
                                            ),
                                            (Var("_f", VA), _app(Var("_f", VA), M.pred(ci))),
                                        )
                                    )
                                    ctx.rfl()
                        return ctx.mp(ctx.spec(hcongr, m_a, m_b), h)

                    rc_v = vec_add(s.add, vec_smul(s.mul, a1, u1), vec_smul(s.mul, b1, v1))
                    rc_emb = vec_add(
                        s.add, vec_smul(s.mul, a1, _emb_row(u1)), vec_smul(s.mul, b1, _emb_row(v1))
                    )
                    # Note _emb_row(rc_v) agrees with rc_emb pointwise!
                    hcomb_eq = ctx.have(
                        mat_eq_on(
                            sn0,
                            sn0,
                            mat_set_row(
                                A, mat_embed_e0(s.zero, s.one, j0, ma), N.succ(r1_0), _emb_row(rc_v)
                            ),
                            mat_set_row(
                                A, mat_embed_e0(s.zero, s.one, j0, ma), N.succ(r1_0), rc_emb
                            ),
                        )
                    )
                    with ctx.focus():
                        ri, ci = ctx.intro(), ctx.intro()
                        ctx.intro()
                        ctx.intro()
                        he, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, N.succ(r1_0))}))
                        with ctx.focus():
                            ctx.rewrite(
                                ctx.congr(
                                    LA._ite_eq(
                                        ctx,
                                        VA,
                                        ri,
                                        N.succ(r1_0),
                                        _emb_row(rc_v),
                                        _app(mat_embed_e0(s.zero, s.one, j0, ma), ri),
                                        he,
                                    ),
                                    (Var("_f", VA), _app(Var("_f", VA), ci)),
                                )
                            )
                            ctx.rewrite(
                                ctx.congr(
                                    LA._ite_eq(
                                        ctx,
                                        VA,
                                        ri,
                                        N.succ(r1_0),
                                        rc_emb,
                                        _app(mat_embed_e0(s.zero, s.one, j0, ma), ri),
                                        he,
                                    ),
                                    (Var("_f", VA), _app(Var("_f", VA), ci)),
                                )
                            )
                            hcj_eq, hcj_ne = ctx.cases(ctx.thm(em, {EM_P: Eq(ci, j0)}))
                            with ctx.focus():
                                ctx.rewrite(hcj_eq)
                                ctx.rewrite(_spec(ctx, M.eqb_self, j0))
                                ctx.rewrite(
                                    _spec(
                                        ctx,
                                        _nat_rec_succ,
                                        P._ite_nat(
                                            A,
                                            P._le_b(N.succ(j0), j0),
                                            _app(rc_v, j0),
                                            _app(rc_v, M.pred(j0)),
                                        ),
                                        Lam([_im, _iih], s.zero),
                                        N.zero,
                                        sorts={"R": A},
                                    )
                                )
                                ctx.rewrite(
                                    _spec(
                                        ctx,
                                        _nat_rec_succ,
                                        P._ite_nat(
                                            A,
                                            P._le_b(N.succ(j0), j0),
                                            _app(u1, j0),
                                            _app(u1, M.pred(j0)),
                                        ),
                                        Lam([_im, _iih], s.zero),
                                        N.zero,
                                        sorts={"R": A},
                                    )
                                )
                                ctx.rewrite(
                                    _spec(
                                        ctx,
                                        _nat_rec_succ,
                                        P._ite_nat(
                                            A,
                                            P._le_b(N.succ(j0), j0),
                                            _app(v1, j0),
                                            _app(v1, M.pred(j0)),
                                        ),
                                        Lam([_im, _iih], s.zero),
                                        N.zero,
                                        sorts={"R": A},
                                    )
                                )
                                ctx.ring(using=hr)
                            with ctx.focus():
                                ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, ci, j0), hcj_ne))
                                ctx.rewrite(
                                    _spec(
                                        ctx,
                                        _nat_rec_zero,
                                        P._ite_nat(
                                            A,
                                            P._le_b(N.succ(ci), j0),
                                            _app(rc_v, ci),
                                            _app(rc_v, M.pred(ci)),
                                        ),
                                        Lam([_im, _iih], s.zero),
                                        sorts={"R": A},
                                    )
                                )
                                ctx.rewrite(
                                    _spec(
                                        ctx,
                                        _nat_rec_zero,
                                        P._ite_nat(
                                            A,
                                            P._le_b(N.succ(ci), j0),
                                            _app(u1, ci),
                                            _app(u1, M.pred(ci)),
                                        ),
                                        Lam([_im, _iih], s.zero),
                                        sorts={"R": A},
                                    )
                                )
                                ctx.rewrite(
                                    _spec(
                                        ctx,
                                        _nat_rec_zero,
                                        P._ite_nat(
                                            A,
                                            P._le_b(N.succ(ci), j0),
                                            _app(v1, ci),
                                            _app(v1, M.pred(ci)),
                                        ),
                                        Lam([_im, _iih], s.zero),
                                        sorts={"R": A},
                                    )
                                )
                                h1, h2 = ctx.cases(_spec(ctx, NO.le_total, N.succ(ci), j0))
                                with ctx.focus():
                                    ctx.rewrite(
                                        ctx.mp(
                                            _spec(
                                                ctx,
                                                P.ite_nat_le_true,
                                                N.succ(ci),
                                                j0,
                                                _app(rc_v, ci),
                                                _app(rc_v, M.pred(ci)),
                                                sorts={"A": A},
                                            ),
                                            h1,
                                        )
                                    )
                                    ctx.rewrite(
                                        ctx.mp(
                                            _spec(
                                                ctx,
                                                P.ite_nat_le_true,
                                                N.succ(ci),
                                                j0,
                                                _app(u1, ci),
                                                _app(u1, M.pred(ci)),
                                                sorts={"A": A},
                                            ),
                                            h1,
                                        )
                                    )
                                    ctx.rewrite(
                                        ctx.mp(
                                            _spec(
                                                ctx,
                                                P.ite_nat_le_true,
                                                N.succ(ci),
                                                j0,
                                                _app(v1, ci),
                                                _app(v1, M.pred(ci)),
                                                sorts={"A": A},
                                            ),
                                            h1,
                                        )
                                    )
                                    ctx.ring(using=hr)
                                with ctx.focus():
                                    hlt_j, heq_j = ctx.cases(
                                        ctx.mp(_spec(ctx, NO.le_lt_or_eq, j0, N.succ(ci)), h2)
                                    )
                                    with ctx.focus():
                                        ctx.rewrite(
                                            ctx.mp(
                                                _spec(
                                                    ctx,
                                                    P.ite_nat_le_false,
                                                    N.succ(ci),
                                                    j0,
                                                    _app(rc_v, ci),
                                                    _app(rc_v, M.pred(ci)),
                                                    sorts={"A": A},
                                                ),
                                                hlt_j,
                                            )
                                        )
                                        ctx.rewrite(
                                            ctx.mp(
                                                _spec(
                                                    ctx,
                                                    P.ite_nat_le_false,
                                                    N.succ(ci),
                                                    j0,
                                                    _app(u1, ci),
                                                    _app(u1, M.pred(ci)),
                                                    sorts={"A": A},
                                                ),
                                                hlt_j,
                                            )
                                        )
                                        ctx.rewrite(
                                            ctx.mp(
                                                _spec(
                                                    ctx,
                                                    P.ite_nat_le_false,
                                                    N.succ(ci),
                                                    j0,
                                                    _app(v1, ci),
                                                    _app(v1, M.pred(ci)),
                                                    sorts={"A": A},
                                                ),
                                                hlt_j,
                                            )
                                        )
                                        ctx.ring(using=hr)
                                    with ctx.focus():
                                        hc_lt = ctx.have(NO.lt(ci, j0))
                                        with ctx.focus():
                                            ctx.exists(N.zero)
                                            ctx.exact(
                                                ctx.trans(
                                                    _spec(ctx, N.add_zero, N.succ(ci)),
                                                    ctx.symm(heq_j),
                                                )
                                            )
                                        ctx.rewrite(
                                            ctx.mp(
                                                _spec(
                                                    ctx,
                                                    P.ite_nat_le_true,
                                                    N.succ(ci),
                                                    j0,
                                                    _app(rc_v, ci),
                                                    _app(rc_v, M.pred(ci)),
                                                    sorts={"A": A},
                                                ),
                                                hc_lt,
                                            )
                                        )
                                        ctx.rewrite(
                                            ctx.mp(
                                                _spec(
                                                    ctx,
                                                    P.ite_nat_le_true,
                                                    N.succ(ci),
                                                    j0,
                                                    _app(u1, ci),
                                                    _app(u1, M.pred(ci)),
                                                    sorts={"A": A},
                                                ),
                                                hc_lt,
                                            )
                                        )
                                        ctx.rewrite(
                                            ctx.mp(
                                                _spec(
                                                    ctx,
                                                    P.ite_nat_le_true,
                                                    N.succ(ci),
                                                    j0,
                                                    _app(v1, ci),
                                                    _app(v1, M.pred(ci)),
                                                    sorts={"A": A},
                                                ),
                                                hc_lt,
                                            )
                                        )
                                        ctx.ring(using=hr)
                        with ctx.focus():
                            ctx.rewrite(
                                ctx.congr(
                                    LA._ite_ne(
                                        ctx,
                                        VA,
                                        ri,
                                        N.succ(r1_0),
                                        _emb_row(rc_v),
                                        _app(mat_embed_e0(s.zero, s.one, j0, ma), ri),
                                        hne,
                                    ),
                                    (Var("_f", VA), _app(Var("_f", VA), ci)),
                                )
                            )
                            ctx.rewrite(
                                ctx.congr(
                                    LA._ite_ne(
                                        ctx,
                                        VA,
                                        ri,
                                        N.succ(r1_0),
                                        rc_emb,
                                        _app(mat_embed_e0(s.zero, s.one, j0, ma), ri),
                                        hne,
                                    ),
                                    (Var("_f", VA), _app(Var("_f", VA), ci)),
                                )
                            )
                            ctx.rfl()
                    ctx.rewrite(_emb_set_eq(rc_v, _emb_row(rc_v)))
                    ctx.rewrite(
                        ctx.mp(
                            ctx.spec(
                                hcongr,
                                mat_set_row(
                                    A,
                                    mat_embed_e0(s.zero, s.one, j0, ma),
                                    N.succ(r1_0),
                                    _emb_row(rc_v),
                                ),
                                mat_set_row(
                                    A, mat_embed_e0(s.zero, s.one, j0, ma), N.succ(r1_0), rc_emb
                                ),
                            ),
                            hcomb_eq,
                        )
                    )
                    ctx.rewrite(
                        ctx.mp(
                            ctx.spec(
                                hlin,
                                N.succ(r1_0),
                                mat_embed_e0(s.zero, s.one, j0, ma),
                                a1,
                                b1,
                                _emb_row(u1),
                                _emb_row(v1),
                            ),
                            hsr1_lt,
                        )
                    )
                    ctx.rewrite(_emb_set_eq(u1, _emb_row(u1)), reverse=True)
                    ctx.rewrite(_emb_set_eq(v1, _emb_row(v1)), reverse=True)
                    ctx.rfl()
                with ctx.focus():  # alt_adj of g_j at row r1 (S(r1) < n0) → row S(r1) of f0
                    r1_0, ma = ctx.intro(), ctx.intro()
                    hsr1_lt, hrow_eq = ctx.intro(), ctx.intro()
                    ctx.apply(
                        ctx.mp(
                            ctx.spec(halt_adj, N.succ(r1_0), mat_embed_e0(s.zero, s.one, j0, ma)),
                            ctx.mp(_spec(ctx, NO.succ_le_succ, N.succ(N.succ(r1_0)), n0), hsr1_lt),
                        )
                    )
                    ci = ctx.intro()
                    hci = ctx.intro()
                    r0_e = Lam(
                        Var("_ebj", Nat), P._ite_nat(A, M.eqb(Var("_ebj", Nat), j0), s.one, s.zero)
                    )
                    es_ma = Lam(
                        [_ebm, _ebih],
                        Lam(
                            Var("_ebj", Nat),
                            P._ite_nat(
                                A,
                                M.eqb(Var("_ebj", Nat), j0),
                                s.zero,
                                P._ite_nat(
                                    A,
                                    P._le_b(N.succ(Var("_ebj", Nat)), j0),
                                    _app(_app(ma, _ebm), Var("_ebj", Nat)),
                                    _app(_app(ma, _ebm), M.pred(Var("_ebj", Nat))),
                                ),
                            ),
                        ),
                    )
                    ctx.rewrite(
                        ctx.congr(
                            _spec(ctx, _nat_rec_succ, r0_e, es_ma, r1_0, sorts={"R": VA}),
                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                        )
                    )
                    ctx.rewrite(
                        ctx.congr(
                            _spec(ctx, _nat_rec_succ, r0_e, es_ma, N.succ(r1_0), sorts={"R": VA}),
                            (Var("_f", VA), _app(Var("_f", VA), ci)),
                        )
                    )
                    hcj_eq, hcj_ne = ctx.cases(ctx.thm(em, {EM_P: Eq(ci, j0)}))
                    with ctx.focus():
                        ctx.rewrite(hcj_eq)
                        ctx.rewrite(_spec(ctx, M.eqb_self, j0))
                        ctx.rewrite(
                            _spec(
                                ctx,
                                _nat_rec_succ,
                                P._ite_nat(
                                    A,
                                    P._le_b(N.succ(j0), j0),
                                    _app(_app(ma, r1_0), j0),
                                    _app(_app(ma, r1_0), M.pred(j0)),
                                ),
                                Lam([_im, _iih], s.zero),
                                N.zero,
                                sorts={"R": A},
                            )
                        )
                        ctx.rewrite(
                            _spec(
                                ctx,
                                _nat_rec_succ,
                                P._ite_nat(
                                    A,
                                    P._le_b(N.succ(j0), j0),
                                    _app(_app(ma, N.succ(r1_0)), j0),
                                    _app(_app(ma, N.succ(r1_0)), M.pred(j0)),
                                ),
                                Lam([_im, _iih], s.zero),
                                N.zero,
                                sorts={"R": A},
                            )
                        )
                        ctx.rfl()
                    with ctx.focus():
                        ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, ci, j0), hcj_ne))
                        ctx.rewrite(
                            _spec(
                                ctx,
                                _nat_rec_zero,
                                P._ite_nat(
                                    A,
                                    P._le_b(N.succ(ci), j0),
                                    _app(_app(ma, r1_0), ci),
                                    _app(_app(ma, r1_0), M.pred(ci)),
                                ),
                                Lam([_im, _iih], s.zero),
                                sorts={"R": A},
                            )
                        )
                        ctx.rewrite(
                            _spec(
                                ctx,
                                _nat_rec_zero,
                                P._ite_nat(
                                    A,
                                    P._le_b(N.succ(ci), j0),
                                    _app(_app(ma, N.succ(r1_0)), ci),
                                    _app(_app(ma, N.succ(r1_0)), M.pred(ci)),
                                ),
                                Lam([_im, _iih], s.zero),
                                sorts={"R": A},
                            )
                        )
                        h1, h2 = ctx.cases(_spec(ctx, NO.le_total, N.succ(ci), j0))
                        with ctx.focus():
                            hj_le_n = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, j0, n0), hj_lt)
                            hci_lt_n = ctx.mp(
                                ctx.mp(_spec(ctx, NO.le_trans, N.succ(ci), j0, n0), h1), hj_le_n
                            )
                            ctx.rewrite(
                                ctx.mp(
                                    _spec(
                                        ctx,
                                        P.ite_nat_le_true,
                                        N.succ(ci),
                                        j0,
                                        _app(_app(ma, r1_0), ci),
                                        _app(_app(ma, r1_0), M.pred(ci)),
                                        sorts={"A": A},
                                    ),
                                    h1,
                                )
                            )
                            ctx.rewrite(
                                ctx.mp(
                                    _spec(
                                        ctx,
                                        P.ite_nat_le_true,
                                        N.succ(ci),
                                        j0,
                                        _app(_app(ma, N.succ(r1_0)), ci),
                                        _app(_app(ma, N.succ(r1_0)), M.pred(ci)),
                                        sorts={"A": A},
                                    ),
                                    h1,
                                )
                            )
                            ctx.exact(ctx.mp(ctx.spec(hrow_eq, ci), hci_lt_n))
                        with ctx.focus():
                            hlt_j, heq_j = ctx.cases(
                                ctx.mp(_spec(ctx, NO.le_lt_or_eq, j0, N.succ(ci)), h2)
                            )
                            with ctx.focus():
                                hj_le_c = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, j0, ci), hlt_j)
                                hj_lt_c, hj_eq_c = ctx.cases(
                                    ctx.mp(_spec(ctx, NO.le_lt_or_eq, j0, ci), hj_le_c)
                                )
                                with ctx.focus():
                                    hci_ne0 = ctx.have(_ne(ci, N.zero))
                                    with ctx.focus():
                                        hz = ctx.intro()
                                        ctx.exact(
                                            ctx.mp(
                                                _spec(ctx, NO.not_lt_zero, j0),
                                                ctx.subst(
                                                    hz,
                                                    hj_lt_c,
                                                    (Var("_x", Nat), NO.lt(j0, Var("_x", Nat))),
                                                ),
                                            )
                                        )
                                    cp, hcp = M.succ_of_ne_zero(ctx, ci, hci_ne0)
                                    hcp_lt = ctx.mp(
                                        _spec(ctx, NO.le_of_succ_le_succ, N.succ(cp), n0),
                                        ctx.subst(
                                            hcp, hci, (Var("_x", Nat), NO.lt(Var("_x", Nat), sn0))
                                        ),
                                    )
                                    ctx.rewrite(
                                        ctx.mp(
                                            _spec(
                                                ctx,
                                                P.ite_nat_le_false,
                                                N.succ(ci),
                                                j0,
                                                _app(_app(ma, r1_0), ci),
                                                _app(_app(ma, r1_0), M.pred(ci)),
                                                sorts={"A": A},
                                            ),
                                            hlt_j,
                                        )
                                    )
                                    ctx.rewrite(
                                        ctx.mp(
                                            _spec(
                                                ctx,
                                                P.ite_nat_le_false,
                                                N.succ(ci),
                                                j0,
                                                _app(_app(ma, N.succ(r1_0)), ci),
                                                _app(_app(ma, N.succ(r1_0)), M.pred(ci)),
                                                sorts={"A": A},
                                            ),
                                            hlt_j,
                                        )
                                    )
                                    ctx.rewrite(hcp)
                                    ctx.rewrite(_spec(ctx, M.pred_succ, cp))
                                    ctx.exact(ctx.mp(ctx.spec(hrow_eq, cp), hcp_lt))
                                with ctx.focus():
                                    ctx.exact(
                                        ctx.absurd(
                                            ctx.mp(hcj_ne, ctx.symm(hj_eq_c)), ctx.goals[0].target
                                        )
                                    )
                            with ctx.focus():
                                hc_lt = ctx.have(NO.lt(ci, j0))
                                with ctx.focus():
                                    ctx.exists(N.zero)
                                    ctx.exact(
                                        ctx.trans(
                                            _spec(ctx, N.add_zero, N.succ(ci)), ctx.symm(heq_j)
                                        )
                                    )
                                hj_le_n = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, j0, n0), hj_lt)
                                hci_lt_n = ctx.mp(
                                    ctx.mp(_spec(ctx, NO.le_trans, N.succ(ci), j0, n0), hc_lt),
                                    hj_le_n,
                                )
                                ctx.rewrite(
                                    ctx.mp(
                                        _spec(
                                            ctx,
                                            P.ite_nat_le_true,
                                            N.succ(ci),
                                            j0,
                                            _app(_app(ma, r1_0), ci),
                                            _app(_app(ma, r1_0), M.pred(ci)),
                                            sorts={"A": A},
                                        ),
                                        hc_lt,
                                    )
                                )
                                ctx.rewrite(
                                    ctx.mp(
                                        _spec(
                                            ctx,
                                            P.ite_nat_le_true,
                                            N.succ(ci),
                                            j0,
                                            _app(_app(ma, N.succ(r1_0)), ci),
                                            _app(_app(ma, N.succ(r1_0)), M.pred(ci)),
                                            sorts={"A": A},
                                        ),
                                        hc_lt,
                                    )
                                )
                                ctx.exact(ctx.mp(ctx.spec(hrow_eq, ci), hci_lt_n))

        # Apply IH to g_j(minor(m0, 0, j0))!
        hgj_ih = ctx.spec(ctx.mp(ctx.spec(ih, g_j), hgj_am), mat_minor(m0, N.zero, j0))
        # And mat_embed_e0(j0, id_m) agrees with mat_move_row_to_zero(id_m, j0)!
        hemb_id = ctx.have(
            mat_eq_on(
                sn0, sn0, mat_embed_e0(s.zero, s.one, j0, id_m), mat_move_row_to_zero(A, id_m, j0)
            )
        )
        with ctx.focus():
            ri, ci = ctx.intro(), ctx.intro()
            ctx.intro()
            ctx.intro()
            r0_e = Lam(Var("_ebj", Nat), P._ite_nat(A, M.eqb(Var("_ebj", Nat), j0), s.one, s.zero))
            es_id = Lam(
                [_ebm, _ebih],
                Lam(
                    Var("_ebj", Nat),
                    P._ite_nat(
                        A,
                        M.eqb(Var("_ebj", Nat), j0),
                        s.zero,
                        P._ite_nat(
                            A,
                            P._le_b(N.succ(Var("_ebj", Nat)), j0),
                            _app(_app(id_m, _ebm), Var("_ebj", Nat)),
                            _app(_app(id_m, _ebm), M.pred(Var("_ebj", Nat))),
                        ),
                    ),
                ),
            )
            _mrm, _mrih = Var("_mrm", Nat), Var("_mrih", VA)
            step_mv = Lam([_mrm, _mrih], _app(id_m, skip_idx(j0, _mrm)))
            he0, hne0 = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, N.zero)}))
            with ctx.focus():
                ctx.rewrite(he0)
                ctx.rewrite(
                    ctx.congr(
                        _spec(ctx, _nat_rec_zero, r0_e, es_id, sorts={"R": VA}),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rewrite(
                    ctx.congr(
                        _spec(ctx, _nat_rec_zero, _app(id_m, j0), step_mv, sorts={"R": VA}),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                hcj_eq, hcj_ne = ctx.cases(ctx.thm(em, {EM_P: Eq(ci, j0)}))
                with ctx.focus():
                    ctx.rewrite(hcj_eq)
                    ctx.rfl()
                with ctx.focus():
                    hj_ne_c = ctx.have(_ne(j0, ci))
                    with ctx.focus():
                        he = ctx.intro()
                        ctx.exact(ctx.mp(hcj_ne, ctx.symm(he)))
                    ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, ci, j0), hcj_ne))
                    ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, j0, ci), hj_ne_c))
                    ctx.rfl()
            with ctx.focus():
                rp, hrp = M.succ_of_ne_zero(ctx, ri, hne0)
                ctx.rewrite(hrp)
                ctx.rewrite(
                    ctx.congr(
                        _spec(ctx, _nat_rec_succ, r0_e, es_id, rp, sorts={"R": VA}),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                ctx.rewrite(
                    ctx.congr(
                        _spec(ctx, _nat_rec_succ, _app(id_m, j0), step_mv, rp, sorts={"R": VA}),
                        (Var("_f", VA), _app(Var("_f", VA), ci)),
                    )
                )
                hcj_eq, hcj_ne = ctx.cases(ctx.thm(em, {EM_P: Eq(ci, j0)}))
                with ctx.focus():
                    ctx.rewrite(hcj_eq)
                    ctx.rewrite(_spec(ctx, M.eqb_self, j0))
                    ctx.rewrite(
                        _spec(
                            ctx,
                            _nat_rec_succ,
                            P._ite_nat(
                                A,
                                P._le_b(N.succ(j0), j0),
                                _app(_app(id_m, rp), j0),
                                _app(_app(id_m, rp), M.pred(j0)),
                            ),
                            Lam([_im, _iih], s.zero),
                            N.zero,
                            sorts={"R": A},
                        )
                    )
                    # skip(j0, rp) ≠ j0 always!
                    hsk_ne = ctx.have(_ne(skip_idx(j0, rp), j0))
                    with ctx.focus():
                        h1, h2 = ctx.cases(_spec(ctx, NO.le_total, j0, rp))
                        with ctx.focus():
                            ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, j0, rp), h1))
                            he = ctx.intro()
                            hbad = ctx.mp(
                                ctx.mp(
                                    _spec(ctx, NO.le_trans, N.succ(j0), N.succ(rp), j0),
                                    ctx.mp(_spec(ctx, NO.succ_le_succ, j0, rp), h1),
                                ),
                                ctx.have(NO.le(N.succ(rp), j0)),
                            )
                            with ctx.focus():
                                ctx.exists(N.zero)
                                ctx.exact(ctx.trans(_spec(ctx, N.add_zero, N.succ(rp)), he))
                            ctx.exact(ctx.mp(_spec(ctx, NO.lt_irrefl, j0), hbad))
                        with ctx.focus():
                            hlt_r, heq_r = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, rp, j0), h2))
                            with ctx.focus():
                                ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, j0, rp), hlt_r))
                                he = ctx.intro()
                                ctx.exact(
                                    ctx.mp(
                                        _spec(ctx, NO.lt_irrefl, j0),
                                        ctx.subst(
                                            he, hlt_r, (Var("_x", Nat), NO.lt(Var("_x", Nat), j0))
                                        ),
                                    )
                                )
                            with ctx.focus():
                                hj_le_r = ctx.have(NO.le(j0, rp))
                                with ctx.focus():
                                    ctx.exists(N.zero)
                                    ctx.exact(
                                        ctx.trans(_spec(ctx, N.add_zero, j0), ctx.symm(heq_r))
                                    )
                                ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, j0, rp), hj_le_r))
                                he = ctx.intro()
                                ctx.exact(
                                    ctx.mp(
                                        _spec(ctx, NO.lt_irrefl, j0),
                                        ctx.subst(
                                            he,
                                            ctx.subst(
                                                heq_r,
                                                _spec(ctx, NO.lt_succ, rp),
                                                (Var("_x", Nat), NO.lt(Var("_x", Nat), N.succ(rp))),
                                            ),
                                            (Var("_x", Nat), NO.lt(j0, Var("_x", Nat))),
                                        ),
                                    )
                                )
                    ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, skip_idx(j0, rp), j0), hsk_ne))
                    ctx.rewrite(
                        _spec(ctx, _nat_rec_zero, s.zero, Lam([_im, _iih], s.one), sorts={"R": A})
                    )
                    ctx.rfl()
                with ctx.focus():
                    ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, ci, j0), hcj_ne))
                    ctx.rewrite(
                        _spec(
                            ctx,
                            _nat_rec_zero,
                            P._ite_nat(
                                A,
                                P._le_b(N.succ(ci), j0),
                                _app(_app(id_m, rp), ci),
                                _app(_app(id_m, rp), M.pred(ci)),
                            ),
                            Lam([_im, _iih], s.zero),
                            sorts={"R": A},
                        )
                    )
                    # Compare skip(j0, rp) with ci:
                    h1, h2 = ctx.cases(_spec(ctx, NO.le_total, N.succ(ci), j0))
                    with ctx.focus():  # ci < j0
                        ctx.rewrite(
                            ctx.mp(
                                _spec(
                                    ctx,
                                    P.ite_nat_le_true,
                                    N.succ(ci),
                                    j0,
                                    _app(_app(id_m, rp), ci),
                                    _app(_app(id_m, rp), M.pred(ci)),
                                    sorts={"A": A},
                                ),
                                h1,
                            )
                        )
                        he_rc, hne_rc = ctx.cases(ctx.thm(em, {EM_P: Eq(rp, ci)}))
                        with ctx.focus():
                            ctx.rewrite(he_rc)
                            ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, j0, ci), h1))
                            ctx.rfl()
                        with ctx.focus():
                            hsk_ne = ctx.have(_ne(skip_idx(j0, rp), ci))
                            with ctx.focus():
                                ha, hb = ctx.cases(_spec(ctx, NO.le_total, j0, rp))
                                with ctx.focus():
                                    ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, j0, rp), ha))
                                    he = ctx.intro()
                                    hbad = ctx.mp(
                                        ctx.mp(_spec(ctx, NO.le_trans, N.succ(ci), j0, rp), h1), ha
                                    )
                                    hbad2 = ctx.mp(
                                        ctx.mp(
                                            _spec(ctx, NO.le_trans, N.succ(ci), rp, N.succ(rp)),
                                            hbad,
                                        ),
                                        LA._le_succ(ctx, rp),
                                    )
                                    ctx.exact(
                                        ctx.mp(
                                            _spec(ctx, NO.lt_irrefl, ci),
                                            ctx.subst(
                                                he,
                                                hbad2,
                                                (Var("_x", Nat), NO.lt(ci, Var("_x", Nat))),
                                            ),
                                        )
                                    )
                                with ctx.focus():
                                    hba, hbb = ctx.cases(
                                        ctx.mp(_spec(ctx, NO.le_lt_or_eq, rp, j0), hb)
                                    )
                                    with ctx.focus():
                                        ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, j0, rp), hba))
                                        ctx.exact(hne_rc)
                                    with ctx.focus():
                                        hj_le_r = ctx.have(NO.le(j0, rp))
                                        with ctx.focus():
                                            ctx.exists(N.zero)
                                            ctx.exact(
                                                ctx.trans(_spec(ctx, N.add_zero, j0), ctx.symm(hbb))
                                            )
                                        ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, j0, rp), hj_le_r))
                                        he = ctx.intro()
                                        hbad = ctx.mp(
                                            ctx.mp(_spec(ctx, NO.le_trans, N.succ(ci), j0, rp), h1),
                                            hj_le_r,
                                        )
                                        hbad2 = ctx.mp(
                                            ctx.mp(
                                                _spec(ctx, NO.le_trans, N.succ(ci), rp, N.succ(rp)),
                                                hbad,
                                            ),
                                            LA._le_succ(ctx, rp),
                                        )
                                        ctx.exact(
                                            ctx.mp(
                                                _spec(ctx, NO.lt_irrefl, ci),
                                                ctx.subst(
                                                    he,
                                                    hbad2,
                                                    (Var("_x", Nat), NO.lt(ci, Var("_x", Nat))),
                                                ),
                                            )
                                        )
                            ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, rp, ci), hne_rc))
                            ctx.rewrite(
                                ctx.mp(_spec(ctx, M.eqb_of_ne, skip_idx(j0, rp), ci), hsk_ne)
                            )
                            ctx.rfl()
                    with ctx.focus():  # j0 ≤ S(ci)
                        hlt_j, heq_j = ctx.cases(
                            ctx.mp(_spec(ctx, NO.le_lt_or_eq, j0, N.succ(ci)), h2)
                        )
                        with ctx.focus():  # j0 ≤ ci and ci ≠ j0 → j0 < ci → ci = S(cp) with j0 ≤ cp
                            hj_le_c = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, j0, ci), hlt_j)
                            hj_lt_c, hj_eq_c = ctx.cases(
                                ctx.mp(_spec(ctx, NO.le_lt_or_eq, j0, ci), hj_le_c)
                            )
                            with ctx.focus():
                                ctx.rewrite(
                                    ctx.mp(
                                        _spec(
                                            ctx,
                                            P.ite_nat_le_false,
                                            N.succ(ci),
                                            j0,
                                            _app(_app(id_m, rp), ci),
                                            _app(_app(id_m, rp), M.pred(ci)),
                                            sorts={"A": A},
                                        ),
                                        hlt_j,
                                    )
                                )
                                hci_ne0 = ctx.have(_ne(ci, N.zero))
                                with ctx.focus():
                                    hz = ctx.intro()
                                    ctx.exact(
                                        ctx.mp(
                                            _spec(ctx, NO.not_lt_zero, j0),
                                            ctx.subst(
                                                hz,
                                                hj_lt_c,
                                                (Var("_x", Nat), NO.lt(j0, Var("_x", Nat))),
                                            ),
                                        )
                                    )
                                cp, hcp = M.succ_of_ne_zero(ctx, ci, hci_ne0)
                                hj_le_cp = ctx.mp(
                                    _spec(ctx, NO.le_of_succ_le_succ, j0, cp),
                                    ctx.subst(
                                        hcp, hj_lt_c, (Var("_x", Nat), NO.lt(j0, Var("_x", Nat)))
                                    ),
                                )
                                ctx.rewrite(hcp)
                                ctx.rewrite(_spec(ctx, M.pred_succ, cp))
                                he_rc, hne_rc = ctx.cases(ctx.thm(em, {EM_P: Eq(rp, cp)}))
                                with ctx.focus():
                                    ctx.rewrite(he_rc)
                                    ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, j0, cp), hj_le_cp))
                                    ctx.rewrite(_spec(ctx, M.eqb_self, cp))
                                    ctx.rewrite(_spec(ctx, M.eqb_self, N.succ(cp)))
                                    ctx.rfl()
                                with ctx.focus():
                                    hsk_ne = ctx.have(_ne(skip_idx(j0, rp), N.succ(cp)))
                                    with ctx.focus():
                                        ha, hb = ctx.cases(_spec(ctx, NO.le_total, j0, rp))
                                        with ctx.focus():
                                            ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, j0, rp), ha))
                                            he = ctx.intro()
                                            ctx.exact(
                                                ctx.mp(
                                                    hne_rc,
                                                    ctx.mp(_spec(ctx, N.succ_inj, rp, cp), he),
                                                )
                                            )
                                        with ctx.focus():
                                            hba, hbb = ctx.cases(
                                                ctx.mp(_spec(ctx, NO.le_lt_or_eq, rp, j0), hb)
                                            )
                                            with ctx.focus():
                                                ctx.rewrite(
                                                    ctx.mp(_spec(ctx, skip_lt, j0, rp), hba)
                                                )
                                                he = ctx.intro()
                                                hbad = ctx.mp(
                                                    ctx.mp(
                                                        _spec(ctx, NO.le_trans, N.succ(rp), j0, cp),
                                                        hba,
                                                    ),
                                                    hj_le_cp,
                                                )
                                                hbad2 = ctx.mp(
                                                    ctx.mp(
                                                        _spec(
                                                            ctx,
                                                            NO.le_trans,
                                                            N.succ(rp),
                                                            cp,
                                                            N.succ(cp),
                                                        ),
                                                        hbad,
                                                    ),
                                                    LA._le_succ(ctx, cp),
                                                )
                                                ctx.exact(
                                                    ctx.mp(
                                                        _spec(ctx, NO.lt_irrefl, rp),
                                                        ctx.subst(
                                                            ctx.symm(he),
                                                            hbad2,
                                                            (
                                                                Var("_x", Nat),
                                                                NO.lt(rp, Var("_x", Nat)),
                                                            ),
                                                        ),
                                                    )
                                                )
                                            with ctx.focus():
                                                hj_le_r = ctx.have(NO.le(j0, rp))
                                                with ctx.focus():
                                                    ctx.exists(N.zero)
                                                    ctx.exact(
                                                        ctx.trans(
                                                            _spec(ctx, N.add_zero, j0),
                                                            ctx.symm(hbb),
                                                        )
                                                    )
                                                ctx.rewrite(
                                                    ctx.mp(_spec(ctx, skip_ge, j0, rp), hj_le_r)
                                                )
                                                he = ctx.intro()
                                                ctx.exact(
                                                    ctx.mp(
                                                        hne_rc,
                                                        ctx.mp(_spec(ctx, N.succ_inj, rp, cp), he),
                                                    )
                                                )
                                    ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, rp, cp), hne_rc))
                                    ctx.rewrite(
                                        ctx.mp(
                                            _spec(ctx, M.eqb_of_ne, skip_idx(j0, rp), N.succ(cp)),
                                            hsk_ne,
                                        )
                                    )
                                    ctx.rfl()
                            with ctx.focus():
                                ctx.exact(
                                    ctx.absurd(
                                        ctx.mp(hcj_ne, ctx.symm(hj_eq_c)), ctx.goals[0].target
                                    )
                                )
                        with ctx.focus():  # j0 = S(ci) → ci < j0
                            hc_lt = ctx.have(NO.lt(ci, j0))
                            with ctx.focus():
                                ctx.exists(N.zero)
                                ctx.exact(
                                    ctx.trans(_spec(ctx, N.add_zero, N.succ(ci)), ctx.symm(heq_j))
                                )
                            ctx.rewrite(
                                ctx.mp(
                                    _spec(
                                        ctx,
                                        P.ite_nat_le_true,
                                        N.succ(ci),
                                        j0,
                                        _app(_app(id_m, rp), ci),
                                        _app(_app(id_m, rp), M.pred(ci)),
                                        sorts={"A": A},
                                    ),
                                    hc_lt,
                                )
                            )
                            he_rc, hne_rc = ctx.cases(ctx.thm(em, {EM_P: Eq(rp, ci)}))
                            with ctx.focus():
                                ctx.rewrite(he_rc)
                                ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, j0, ci), hc_lt))
                                ctx.rfl()
                            with ctx.focus():
                                hsk_ne = ctx.have(_ne(skip_idx(j0, rp), ci))
                                with ctx.focus():
                                    ha, hb = ctx.cases(_spec(ctx, NO.le_total, j0, rp))
                                    with ctx.focus():
                                        ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, j0, rp), ha))
                                        he = ctx.intro()
                                        hbad = ctx.mp(
                                            ctx.mp(
                                                _spec(ctx, NO.le_trans, N.succ(ci), j0, rp), hc_lt
                                            ),
                                            ha,
                                        )
                                        hbad2 = ctx.mp(
                                            ctx.mp(
                                                _spec(ctx, NO.le_trans, N.succ(ci), rp, N.succ(rp)),
                                                hbad,
                                            ),
                                            LA._le_succ(ctx, rp),
                                        )
                                        ctx.exact(
                                            ctx.mp(
                                                _spec(ctx, NO.lt_irrefl, ci),
                                                ctx.subst(
                                                    he,
                                                    hbad2,
                                                    (Var("_x", Nat), NO.lt(ci, Var("_x", Nat))),
                                                ),
                                            )
                                        )
                                    with ctx.focus():
                                        hba, hbb = ctx.cases(
                                            ctx.mp(_spec(ctx, NO.le_lt_or_eq, rp, j0), hb)
                                        )
                                        with ctx.focus():
                                            ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, j0, rp), hba))
                                            ctx.exact(hne_rc)
                                        with ctx.focus():
                                            hj_le_r = ctx.have(NO.le(j0, rp))
                                            with ctx.focus():
                                                ctx.exists(N.zero)
                                                ctx.exact(
                                                    ctx.trans(
                                                        _spec(ctx, N.add_zero, j0), ctx.symm(hbb)
                                                    )
                                                )
                                            ctx.rewrite(
                                                ctx.mp(_spec(ctx, skip_ge, j0, rp), hj_le_r)
                                            )
                                            he = ctx.intro()
                                            hbad = ctx.mp(
                                                ctx.mp(
                                                    _spec(ctx, NO.le_trans, N.succ(ci), j0, rp),
                                                    hc_lt,
                                                ),
                                                hj_le_r,
                                            )
                                            hbad2 = ctx.mp(
                                                ctx.mp(
                                                    _spec(
                                                        ctx, NO.le_trans, N.succ(ci), rp, N.succ(rp)
                                                    ),
                                                    hbad,
                                                ),
                                                LA._le_succ(ctx, rp),
                                            )
                                            ctx.exact(
                                                ctx.mp(
                                                    _spec(ctx, NO.lt_irrefl, ci),
                                                    ctx.subst(
                                                        he,
                                                        hbad2,
                                                        (Var("_x", Nat), NO.lt(ci, Var("_x", Nat))),
                                                    ),
                                                )
                                            )
                                ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, rp, ci), hne_rc))
                                ctx.rewrite(
                                    ctx.mp(_spec(ctx, M.eqb_of_ne, skip_idx(j0, rp), ci), hsk_ne)
                                )
                                ctx.rfl()

        # Combine: F(mj_start) = F(mj_emb) = g_j(minor) = g_j(I) · det(minor) = (-1)^j0 · F(I) · det(minor)!
        hgj_val = chain(
            ctx,
            ctx.mp(ctx.spec(hzero_col, n0), _spec(ctx, NO.le_refl, n0)),
            ctx.mp(ctx.spec(hcongr, zero_col_upto(n0), mj_emb), hz_emb),
            hgj_ih,
            ctx.congr(
                ctx.trans(
                    ctx.mp(
                        ctx.spec(
                            hcongr,
                            mat_embed_e0(s.zero, s.one, j0, id_m),
                            mat_move_row_to_zero(A, id_m, j0),
                        ),
                        hemb_id,
                    ),
                    ctx.mp(ctx.spec(hmove, j0, id_m), hj_lt),
                ),
                (Var("_x", A), s.mul(Var("_x", A), det(*_rops(s), n0, mat_minor(m0, N.zero, j0)))),
            ),
        )
        ctx.rewrite(hgj_val)
        ctx.ring(using=hr)


@matrix.theorem
def det_mul() -> Prop:
    """Multiplicativity of determinant: `det(n, M1 · M2) = det(n, M1) · det(n, M2)`."""
    return R.forall(
        ForAll(
            [n, M1, M2],
            Eq(
                det(*_rops(R), n, mat_mul(R.add, R.mul, R.zero, n, M1, M2)),
                R.mul(det(*_rops(R), n, M1), det(*_rops(R), n, M2)),
            ),
        )
    )


@matrix.proof(det_mul)
def _prove_det_mul(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    n0, m1, m2 = ctx.intro(), ctx.intro(), ctx.intro()
    hcm = P._add_cm(ctx, hr)
    hcs = P._comm_semiring_of(ctx, s, hr)
    rn = range_list(n0)
    f_mul = Lam(M3, det(*_rops(s), n0, mat_mul(s.add, s.mul, s.zero, n0, M3, m2)))
    hfm_am = ctx.have(is_alt_multilin(s.add, s.mul, s.zero, n0, f_mul))
    with ctx.focus():
        ctx.split()
        with ctx.focus():  # congr
            ma, mb = ctx.intro(), ctx.intro()
            heq_ab = ctx.intro()
            ctx.apply(
                s.use(
                    ctx,
                    det_congr,
                    hr,
                    n0,
                    mat_mul(s.add, s.mul, s.zero, n0, ma, m2),
                    mat_mul(s.add, s.mul, s.zero, n0, mb, m2),
                )
            )
            ri, ci = ctx.intro(), ctx.intro()
            hri, _hci = ctx.intro(), ctx.intro()
            ctx.apply(
                _spec(
                    ctx,
                    bigop_congr,
                    s.add,
                    s.zero,
                    Lam(j, s.mul(_app(_app(ma, ri), j), _app(_app(m2, j), ci))),
                    Lam(j, s.mul(_app(_app(mb, ri), j), _app(_app(m2, j), ci))),
                    rn,
                    sorts={"A": Nat, "B": A},
                )
            )
            j0 = ctx.intro()
            hj_mem = ctx.intro()
            hj_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, n0, j0)), hj_mem)
            ctx.rewrite(ctx.mp(ctx.mp(ctx.spec(heq_ab, ri, j0), hri), hj_lt))
            ctx.rfl()
        with ctx.focus():
            ctx.split()
            with ctx.focus():  # row_linear
                r0, ma, a0, b0, u0, v0 = [ctx.intro() for _ in range(6)]
                hr_lt = ctx.intro()
                rc = vec_add(s.add, vec_smul(s.mul, a0, u0), vec_smul(s.mul, b0, v0))

                def _row_mul(vec_x: Term) -> Term:
                    return Lam(
                        k,
                        bigop[Nat, A](
                            s.add, s.zero, Lam(j, s.mul(_app(vec_x, j), _app(_app(m2, j), k))), rn
                        ),
                    )

                # mat_mul(mat_set_row(ma, r0, rx), m2) agrees with mat_set_row(mat_mul(ma, m2), r0, _row_mul(rx))
                def _mul_set_eq(vec_x: Term) -> Fact:
                    m_a = mat_mul(s.add, s.mul, s.zero, n0, mat_set_row(A, ma, r0, vec_x), m2)
                    m_b = mat_set_row(
                        A, mat_mul(s.add, s.mul, s.zero, n0, ma, m2), r0, _row_mul(vec_x)
                    )
                    h = ctx.have(mat_eq_on(n0, n0, m_a, m_b))
                    with ctx.focus():
                        ri, ci = ctx.intro(), ctx.intro()
                        ctx.intro()
                        ctx.intro()
                        he, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, r0)}))
                        with ctx.focus():
                            ctx.rewrite(
                                ctx.congr(
                                    LA._ite_eq(
                                        ctx,
                                        VA,
                                        ri,
                                        r0,
                                        _row_mul(vec_x),
                                        _app(mat_mul(s.add, s.mul, s.zero, n0, ma, m2), ri),
                                        he,
                                    ),
                                    (Var("_f", VA), _app(Var("_f", VA), ci)),
                                )
                            )
                            ctx.apply(
                                _spec(
                                    ctx,
                                    bigop_congr,
                                    s.add,
                                    s.zero,
                                    Lam(
                                        j,
                                        s.mul(
                                            _app(_app(mat_set_row(A, ma, r0, vec_x), ri), j),
                                            _app(_app(m2, j), ci),
                                        ),
                                    ),
                                    Lam(j, s.mul(_app(vec_x, j), _app(_app(m2, j), ci))),
                                    rn,
                                    sorts={"A": Nat, "B": A},
                                )
                            )
                            j0 = ctx.intro()
                            ctx.intro()
                            ctx.rewrite(
                                ctx.congr(
                                    LA._ite_eq(ctx, VA, ri, r0, vec_x, _app(ma, ri), he),
                                    (Var("_f", VA), _app(Var("_f", VA), j0)),
                                )
                            )
                            ctx.rfl()
                        with ctx.focus():
                            ctx.rewrite(
                                ctx.congr(
                                    LA._ite_ne(
                                        ctx,
                                        VA,
                                        ri,
                                        r0,
                                        _row_mul(vec_x),
                                        _app(mat_mul(s.add, s.mul, s.zero, n0, ma, m2), ri),
                                        hne,
                                    ),
                                    (Var("_f", VA), _app(Var("_f", VA), ci)),
                                )
                            )
                            ctx.apply(
                                _spec(
                                    ctx,
                                    bigop_congr,
                                    s.add,
                                    s.zero,
                                    Lam(
                                        j,
                                        s.mul(
                                            _app(_app(mat_set_row(A, ma, r0, vec_x), ri), j),
                                            _app(_app(m2, j), ci),
                                        ),
                                    ),
                                    Lam(j, s.mul(_app(_app(ma, ri), j), _app(_app(m2, j), ci))),
                                    rn,
                                    sorts={"A": Nat, "B": A},
                                )
                            )
                            j0 = ctx.intro()
                            ctx.intro()
                            ctx.rewrite(
                                ctx.congr(
                                    LA._ite_ne(ctx, VA, ri, r0, vec_x, _app(ma, ri), hne),
                                    (Var("_f", VA), _app(Var("_f", VA), j0)),
                                )
                            )
                            ctx.rfl()
                    return ctx.mp(s.use(ctx, det_congr, hr, n0, m_a, m_b), h)

                # _row_mul(rc) = a0·_row_mul(u0) + b0·_row_mul(v0)
                rm_c = _row_mul(rc)
                rm_comb = vec_add(
                    s.add, vec_smul(s.mul, a0, _row_mul(u0)), vec_smul(s.mul, b0, _row_mul(v0))
                )
                hrm_eq = ctx.have(
                    mat_eq_on(
                        n0,
                        n0,
                        mat_set_row(A, mat_mul(s.add, s.mul, s.zero, n0, ma, m2), r0, rm_c),
                        mat_set_row(A, mat_mul(s.add, s.mul, s.zero, n0, ma, m2), r0, rm_comb),
                    )
                )
                with ctx.focus():
                    ri, ci = ctx.intro(), ctx.intro()
                    ctx.intro()
                    ctx.intro()
                    he, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(ri, r0)}))
                    with ctx.focus():
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_eq(
                                    ctx,
                                    VA,
                                    ri,
                                    r0,
                                    rm_c,
                                    _app(mat_mul(s.add, s.mul, s.zero, n0, ma, m2), ri),
                                    he,
                                ),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_eq(
                                    ctx,
                                    VA,
                                    ri,
                                    r0,
                                    rm_comb,
                                    _app(mat_mul(s.add, s.mul, s.zero, n0, ma, m2), ri),
                                    he,
                                ),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        fu = Lam(j, s.mul(_app(u0, j), _app(_app(m2, j), ci)))
                        fv = Lam(j, s.mul(_app(v0, j), _app(_app(m2, j), ci)))
                        ctx.rewrite(
                            ctx.spec(
                                ctx.mp(
                                    _spec(ctx, BN.bigop_mul_left, *s.ops[:4], sorts={"A": A}), hcs
                                ),
                                a0,
                                fu,
                                rn,
                            )
                        )
                        ctx.rewrite(
                            ctx.spec(
                                ctx.mp(
                                    _spec(ctx, BN.bigop_mul_left, *s.ops[:4], sorts={"A": A}), hcs
                                ),
                                b0,
                                fv,
                                rn,
                            )
                        )
                        ctx.rewrite(
                            ctx.spec(
                                ctx.mp(
                                    _spec(ctx, bigop_op, s.add, s.zero, sorts={"A": Nat, "B": A}),
                                    hcm,
                                ),
                                Lam(j, s.mul(a0, _app(fu, j))),
                                Lam(j, s.mul(b0, _app(fv, j))),
                                rn,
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
                                    j,
                                    s.mul(
                                        s.add(s.mul(a0, _app(u0, j)), s.mul(b0, _app(v0, j))),
                                        _app(_app(m2, j), ci),
                                    ),
                                ),
                                Lam(j, s.add(s.mul(a0, _app(fu, j)), s.mul(b0, _app(fv, j)))),
                                rn,
                                sorts={"A": Nat, "B": A},
                            )
                        )
                        ctx.intro()
                        ctx.intro()
                        ctx.ring(using=hr)
                    with ctx.focus():
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_ne(
                                    ctx,
                                    VA,
                                    ri,
                                    r0,
                                    rm_c,
                                    _app(mat_mul(s.add, s.mul, s.zero, n0, ma, m2), ri),
                                    hne,
                                ),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rewrite(
                            ctx.congr(
                                LA._ite_ne(
                                    ctx,
                                    VA,
                                    ri,
                                    r0,
                                    rm_comb,
                                    _app(mat_mul(s.add, s.mul, s.zero, n0, ma, m2), ri),
                                    hne,
                                ),
                                (Var("_f", VA), _app(Var("_f", VA), ci)),
                            )
                        )
                        ctx.rfl()
                ctx.rewrite(_mul_set_eq(rc))
                ctx.rewrite(
                    ctx.mp(
                        s.use(
                            ctx,
                            det_congr,
                            hr,
                            n0,
                            mat_set_row(A, mat_mul(s.add, s.mul, s.zero, n0, ma, m2), r0, rm_c),
                            mat_set_row(A, mat_mul(s.add, s.mul, s.zero, n0, ma, m2), r0, rm_comb),
                        ),
                        hrm_eq,
                    )
                )
                ctx.rewrite(
                    ctx.mp(
                        s.use(
                            ctx,
                            det_row_linear,
                            hr,
                            n0,
                            r0,
                            mat_mul(s.add, s.mul, s.zero, n0, ma, m2),
                            a0,
                            b0,
                            _row_mul(u0),
                            _row_mul(v0),
                        ),
                        hr_lt,
                    )
                )
                ctx.rewrite(_mul_set_eq(u0), reverse=True)
                ctx.rewrite(_mul_set_eq(v0), reverse=True)
                ctx.rfl()
            with ctx.focus():  # alt_adj
                r0, ma = ctx.intro(), ctx.intro()
                hsr_lt, hrow_eq = ctx.intro(), ctx.intro()
                ctx.apply(
                    ctx.mp(
                        s.use(
                            ctx, det_alt_adj, hr, n0, r0, mat_mul(s.add, s.mul, s.zero, n0, ma, m2)
                        ),
                        hsr_lt,
                    )
                )
                ci = ctx.intro()
                ctx.intro()
                ctx.apply(
                    _spec(
                        ctx,
                        bigop_congr,
                        s.add,
                        s.zero,
                        Lam(j, s.mul(_app(_app(ma, r0), j), _app(_app(m2, j), ci))),
                        Lam(j, s.mul(_app(_app(ma, N.succ(r0)), j), _app(_app(m2, j), ci))),
                        rn,
                        sorts={"A": Nat, "B": A},
                    )
                )
                j0 = ctx.intro()
                hj_mem = ctx.intro()
                hj_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, n0, j0)), hj_mem)
                ctx.rewrite(ctx.mp(ctx.spec(hrow_eq, j0), hj_lt))
                ctx.rfl()

    ctx.rewrite(ctx.spec(ctx.mp(s.use(ctx, alt_multilin_unique, hr, n0, f_mul), hfm_am), m1))
    ctx.rewrite(
        ctx.mp(
            s.use(
                ctx,
                det_congr,
                hr,
                n0,
                mat_mul(s.add, s.mul, s.zero, n0, mat_id(s.zero, s.one), m2),
                m2,
            ),
            s.use(ctx, mat_mul_id_left, hr, n0, m2),
        )
    )
    ctx.ring(using=hr)


@matrix.theorem
def det_laplace_row() -> Prop:
    """Laplace expansion along any row `r < S(n)`:
    `det(S(n), M) = Σ_{j < S(n)} M(r)(j) · cofactor(S(n), M, r, j)`."""
    return R.forall(
        ForAll(
            [n, r, M1],
            NO.lt(r, N.succ(n))
            >> Eq(
                det(*_rops(R), N.succ(n), M1),
                bigop[Nat, A](
                    R.add,
                    R.zero,
                    Lam(j, R.mul(_app(_app(M1, r), j), cofactor(*_rops(R), N.succ(n), M1, r, j))),
                    range_list(N.succ(n)),
                ),
            ),
        )
    )


@matrix.proof(det_laplace_row)
def _prove_det_laplace_row(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    n0, r0, m0 = ctx.intro(), ctx.intro(), ctx.intro()
    hr_lt = ctx.intro()
    hcs = P._comm_semiring_of(ctx, s, hr)
    sn0 = N.succ(n0)
    rsn = range_list(sn0)
    # det_fn is alternating multilinear!
    f_det = Lam(M2, det(*_rops(s), sn0, M2))
    hdet_am = ctx.have(is_alt_multilin(s.add, s.mul, s.zero, sn0, f_det))
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.exact(s.use(ctx, det_congr, hr, sn0))
        with ctx.focus():
            ctx.split()
            with ctx.focus():
                ctx.exact(s.use(ctx, det_row_linear, hr, sn0))
            with ctx.focus():
                ctx.exact(s.use(ctx, det_alt_adj, hr, sn0))
    # (-1)^r0 · det(sn0, m0) = det(sn0, mat_move_row_to_zero(m0, r0))
    hmv = ctx.mp(
        ctx.spec(ctx.mp(s.use(ctx, alt_multilin_move_row_zero, hr, sn0, f_det), hdet_am), r0, m0),
        hr_lt,
    )
    # (-1)^r0 · (-1)^r0 = 1
    hsign_sq = ctx.have(
        ForAll(
            k, Eq(s.mul(sign_pow(s.mul, s.one, s.neg, k), sign_pow(s.mul, s.one, s.neg, k)), s.one)
        )
    )
    with ctx.focus():
        ctx.induction()
        with ctx.focus():
            ctx.rewrite(_spec(ctx, BN.cpow_zero, s.mul, s.one, s.neg(s.one), sorts={"A": A}))
            ctx.ring(using=hr)
        with ctx.focus():
            k1, ihk = ctx.intro(), ctx.intro()
            ctx.rewrite(_spec(ctx, BN.cpow_succ, s.mul, s.one, s.neg(s.one), k1, sorts={"A": A}))
            ctx.exact(
                chain(
                    ctx,
                    ctx.ring_eq(
                        s.mul(
                            s.mul(s.neg(s.one), sign_pow(s.mul, s.one, s.neg, k1)),
                            s.mul(s.neg(s.one), sign_pow(s.mul, s.one, s.neg, k1)),
                        ),
                        s.mul(sign_pow(s.mul, s.one, s.neg, k1), sign_pow(s.mul, s.one, s.neg, k1)),
                        using=hr,
                    ),
                    ihk,
                )
            )
    hsign_add = ctx.have(
        ForAll(
            [i, k],
            Eq(
                s.mul(sign_pow(s.mul, s.one, s.neg, i), sign_pow(s.mul, s.one, s.neg, k)),
                sign_pow(s.mul, s.one, s.neg, N.add(i, k)),
            ),
        )
    )
    with ctx.focus():
        ctx.induction()
        with ctx.focus():
            k1 = ctx.intro()
            ctx.rewrite(_spec(ctx, N.zero_add, k1))
            ctx.rewrite(_spec(ctx, BN.cpow_zero, s.mul, s.one, s.neg(s.one), sorts={"A": A}))
            ctx.ring(using=hr)
        with ctx.focus():
            i1, ihi = ctx.intro(), ctx.intro()
            k1 = ctx.intro()
            ctx.rewrite(_spec(ctx, N.succ_add, i1, k1))
            ctx.rewrite(_spec(ctx, BN.cpow_succ, s.mul, s.one, s.neg(s.one), i1, sorts={"A": A}))
            ctx.rewrite(
                _spec(ctx, BN.cpow_succ, s.mul, s.one, s.neg(s.one), N.add(i1, k1), sorts={"A": A})
            )
            ctx.rewrite(ctx.spec(ihi, k1), reverse=True)
            ctx.ring(using=hr)
    # det(sn0, m0) = (-1)^r0 · det(sn0, mat_move_row_to_zero(m0, r0))
    h1 = chain(
        ctx,
        ctx.ring_eq(det(*_rops(s), sn0, m0), s.mul(s.one, det(*_rops(s), sn0, m0)), using=hr),
        ctx.congr(
            ctx.symm(ctx.spec(hsign_sq, r0)),
            (Var("_x", A), s.mul(Var("_x", A), det(*_rops(s), sn0, m0))),
        ),
        ctx.ring_eq(
            s.mul(
                s.mul(sign_pow(s.mul, s.one, s.neg, r0), sign_pow(s.mul, s.one, s.neg, r0)),
                det(*_rops(s), sn0, m0),
            ),
            s.mul(
                sign_pow(s.mul, s.one, s.neg, r0),
                s.mul(sign_pow(s.mul, s.one, s.neg, r0), det(*_rops(s), sn0, m0)),
            ),
            using=hr,
        ),
        ctx.congr(
            ctx.symm(hmv), (Var("_x", A), s.mul(sign_pow(s.mul, s.one, s.neg, r0), Var("_x", A)))
        ),
        ctx.congr(
            s.use(ctx, det_succ, hr, n0, mat_move_row_to_zero(A, m0, r0)),
            (Var("_x", A), s.mul(sign_pow(s.mul, s.one, s.neg, r0), Var("_x", A))),
        ),
    )
    mv = mat_move_row_to_zero(A, m0, r0)
    f_mv = Lam(
        j,
        s.mul(
            sign_pow(s.mul, s.one, s.neg, j),
            s.mul(_app(_app(mv, N.zero), j), det(*_rops(s), n0, mat_minor(mv, N.zero, j))),
        ),
    )
    ctx.rewrite(h1)
    ctx.rewrite(
        ctx.spec(
            ctx.mp(_spec(ctx, BN.bigop_mul_left, *s.ops[:4], sorts={"A": A}), hcs),
            sign_pow(s.mul, s.one, s.neg, r0),
            f_mv,
            rsn,
        )
    )
    ctx.apply(
        _spec(
            ctx,
            bigop_congr,
            s.add,
            s.zero,
            Lam(j, s.mul(sign_pow(s.mul, s.one, s.neg, r0), _app(f_mv, j))),
            Lam(j, s.mul(_app(_app(m0, r0), j), cofactor(*_rops(s), sn0, m0, r0, j))),
            rsn,
            sorts={"A": Nat, "B": A},
        )
    )
    j0 = ctx.intro()
    ctx.intro()
    _mrm, _mrih = Var("_mrm", Nat), Var("_mrih", VA)
    step_mv = Lam([_mrm, _mrih], _app(m0, skip_idx(r0, _mrm)))
    ctx.rewrite(
        ctx.congr(
            _spec(ctx, _nat_rec_zero, _app(m0, r0), step_mv, sorts={"R": VA}),
            (Var("_f", VA), _app(Var("_f", VA), j0)),
        )
    )
    ctx.rewrite(_spec(ctx, M.pred_succ, n0))
    # minor(mv, 0, j0) agrees with minor(m0, r0, j0)
    hmin = ctx.have(mat_eq_on(n0, n0, mat_minor(mv, N.zero, j0), mat_minor(m0, r0, j0)))
    with ctx.focus():
        ri, ci = ctx.intro(), ctx.intro()
        ctx.intro()
        ctx.intro()
        ctx.rewrite(_spec(ctx, skip_zero, ri))
        ctx.rewrite(
            ctx.congr(
                _spec(ctx, _nat_rec_succ, _app(m0, r0), step_mv, ri, sorts={"R": VA}),
                (Var("_f", VA), _app(Var("_f", VA), skip_idx(j0, ci))),
            )
        )
        ctx.rfl()
    ctx.rewrite(
        ctx.mp(
            s.use(ctx, det_congr, hr, n0, mat_minor(mv, N.zero, j0), mat_minor(m0, r0, j0)), hmin
        )
    )
    ctx.rewrite(ctx.spec(hsign_add, r0, j0), reverse=True)
    ctx.ring(using=hr)


@matrix.theorem
def mat_mul_adjugate() -> Prop:
    """Cramer's identity: `mat_eq_on(n, n, M · adjugate(n, M), det(n, M) · I)`."""
    return R.forall(
        ForAll(
            [n, M1],
            mat_eq_on(
                n,
                n,
                mat_mul(R.add, R.mul, R.zero, n, M1, adjugate(*_rops(R), n, M1)),
                mat_smul(R.mul, det(*_rops(R), n, M1), mat_id(R.zero, R.one)),
            ),
        )
    )


@matrix.proof(mat_mul_adjugate)
def _prove_mat_mul_adjugate(ctx: ProofContext) -> None:
    s, hr = RG._open(ctx, CommRing, A)
    n0, m0 = ctx.intro(), ctx.intro()
    i0, k0 = ctx.intro("row_i"), ctx.intro("col_k")
    hi_lt, hk_lt = ctx.intro(), ctx.intro()
    # n0 ≠ 0 since i0 < n0 → n0 = S(np)
    hn_ne0 = ctx.have(_ne(n0, N.zero))
    with ctx.focus():
        hz = ctx.intro()
        ctx.exact(
            ctx.mp(
                _spec(ctx, NO.not_lt_zero, i0),
                ctx.subst(hz, hi_lt, (Var("_x", Nat), NO.lt(i0, Var("_x", Nat)))),
            )
        )
    np, hnp = M.succ_of_ne_zero(ctx, n0, hn_ne0)
    hi_lts = ctx.subst(hnp, hi_lt, (Var("_x", Nat), NO.lt(i0, Var("_x", Nat))))
    hk_lts = ctx.subst(hnp, hk_lt, (Var("_x", Nat), NO.lt(k0, Var("_x", Nat))))
    _im, _iih = Var("_im", Nat), Var("_iih", A)
    ctx.rewrite(hnp)
    heq, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(i0, k0)}))
    with ctx.focus():  # i0 = k0: diagonal entry = det(S(np), m0) by det_laplace_row!
        ctx.rewrite(heq)
        ctx.rewrite(_spec(ctx, M.eqb_self, k0))
        ctx.rewrite(
            _spec(ctx, _nat_rec_succ, s.zero, Lam([_im, _iih], s.one), N.zero, sorts={"R": A})
        )
        ctx.rewrite(ctx.mp(s.use(ctx, det_laplace_row, hr, np, k0, m0), hk_lts), reverse=True)
        ctx.ring(using=hr)
    with ctx.focus():  # i0 ≠ k0: off-diagonal entry = det(mat_set_row(m0, k0, m0(i0))) = 0!
        ctx.rewrite(ctx.mp(_spec(ctx, M.eqb_of_ne, i0, k0), hne))
        ctx.rewrite(_spec(ctx, _nat_rec_zero, s.zero, Lam([_im, _iih], s.one), sorts={"R": A}))
        m_rep = mat_set_row(A, m0, k0, _app(m0, i0))
        # By det_laplace_row on m_rep at row k0:
        # det(S(np), m_rep) = Σ_j m_rep(k0, j) · cofactor(S(np), m_rep, k0, j) = Σ_j m0(i0, j) · cofactor(S(np), m0, k0, j)
        hlap = ctx.mp(s.use(ctx, det_laplace_row, hr, np, k0, m_rep), hk_lts)
        hsum_eq = ctx.have(
            Eq(
                bigop[Nat, A](
                    s.add,
                    s.zero,
                    Lam(
                        j, s.mul(_app(_app(m0, i0), j), cofactor(*_rops(s), N.succ(np), m0, k0, j))
                    ),
                    range_list(N.succ(np)),
                ),
                det(*_rops(s), N.succ(np), m_rep),
            )
        )
        with ctx.focus():
            ctx.rewrite(hlap)
            ctx.apply(
                _spec(
                    ctx,
                    bigop_congr,
                    s.add,
                    s.zero,
                    Lam(
                        j, s.mul(_app(_app(m0, i0), j), cofactor(*_rops(s), N.succ(np), m0, k0, j))
                    ),
                    Lam(
                        j,
                        s.mul(
                            _app(_app(m_rep, k0), j), cofactor(*_rops(s), N.succ(np), m_rep, k0, j)
                        ),
                    ),
                    range_list(N.succ(np)),
                    sorts={"A": Nat, "B": A},
                )
            )
            j0 = ctx.intro()
            ctx.intro()
            ctx.rewrite(
                ctx.congr(
                    LA._ite_eq(ctx, VA, k0, k0, _app(m0, i0), _app(m0, k0), ctx.refl(k0)),
                    (Var("_f", VA), _app(Var("_f", VA), j0)),
                )
            )
            ctx.rewrite(_spec(ctx, M.pred_succ, np))
            # minor(m0, k0, j0) agrees with minor(m_rep, k0, j0) since skip(k0, ri) ≠ k0!
            hmin = ctx.have(mat_eq_on(np, np, mat_minor(m0, k0, j0), mat_minor(m_rep, k0, j0)))
            with ctx.focus():
                ri, ci = ctx.intro(), ctx.intro()
                ctx.intro()
                ctx.intro()
                hsk_ne = ctx.have(_ne(skip_idx(k0, ri), k0))
                with ctx.focus():
                    h1, h2 = ctx.cases(_spec(ctx, NO.le_total, k0, ri))
                    with ctx.focus():
                        ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, k0, ri), h1))
                        he = ctx.intro()
                        hbad = ctx.mp(
                            ctx.mp(
                                _spec(ctx, NO.le_trans, N.succ(k0), N.succ(ri), k0),
                                ctx.mp(_spec(ctx, NO.succ_le_succ, k0, ri), h1),
                            ),
                            ctx.have(NO.le(N.succ(ri), k0)),
                        )
                        with ctx.focus():
                            ctx.exists(N.zero)
                            ctx.exact(ctx.trans(_spec(ctx, N.add_zero, N.succ(ri)), he))
                        ctx.exact(ctx.mp(_spec(ctx, NO.lt_irrefl, k0), hbad))
                    with ctx.focus():
                        hlt_r, heq_r = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, ri, k0), h2))
                        with ctx.focus():
                            ctx.rewrite(ctx.mp(_spec(ctx, skip_lt, k0, ri), hlt_r))
                            he = ctx.intro()
                            ctx.exact(
                                ctx.mp(
                                    _spec(ctx, NO.lt_irrefl, k0),
                                    ctx.subst(
                                        he, hlt_r, (Var("_x", Nat), NO.lt(Var("_x", Nat), k0))
                                    ),
                                )
                            )
                        with ctx.focus():
                            hk_le_r = ctx.have(NO.le(k0, ri))
                            with ctx.focus():
                                ctx.exists(N.zero)
                                ctx.exact(ctx.trans(_spec(ctx, N.add_zero, k0), ctx.symm(heq_r)))
                            ctx.rewrite(ctx.mp(_spec(ctx, skip_ge, k0, ri), hk_le_r))
                            he = ctx.intro()
                            ctx.exact(
                                ctx.mp(
                                    _spec(ctx, NO.lt_irrefl, k0),
                                    ctx.subst(
                                        he,
                                        ctx.subst(
                                            heq_r,
                                            _spec(ctx, NO.lt_succ, ri),
                                            (Var("_x", Nat), NO.lt(Var("_x", Nat), N.succ(ri))),
                                        ),
                                        (Var("_x", Nat), NO.lt(k0, Var("_x", Nat))),
                                    ),
                                )
                            )
                ctx.rewrite(
                    ctx.congr(
                        LA._ite_ne(
                            ctx,
                            VA,
                            skip_idx(k0, ri),
                            k0,
                            _app(m0, i0),
                            _app(m0, skip_idx(k0, ri)),
                            hsk_ne,
                        ),
                        (Var("_f", VA), _app(Var("_f", VA), skip_idx(j0, ci))),
                    )
                )
                ctx.rfl()
            ctx.rewrite(
                ctx.mp(
                    s.use(ctx, det_congr, hr, np, mat_minor(m0, k0, j0), mat_minor(m_rep, k0, j0)),
                    hmin,
                )
            )
            ctx.rfl()
        # det(S(np), m_rep) = 0 by alt_multilin_alt (rows i0 and k0 are equal!)
        f_det = Lam(M2, det(*_rops(s), N.succ(np), M2))
        hdet_am = ctx.have(is_alt_multilin(s.add, s.mul, s.zero, N.succ(np), f_det))
        with ctx.focus():
            ctx.split()
            with ctx.focus():
                ctx.exact(s.use(ctx, det_congr, hr, N.succ(np)))
            with ctx.focus():
                ctx.split()
                with ctx.focus():
                    ctx.exact(s.use(ctx, det_row_linear, hr, N.succ(np)))
                with ctx.focus():
                    ctx.exact(s.use(ctx, det_alt_adj, hr, N.succ(np)))
        halt = ctx.mp(s.use(ctx, alt_multilin_alt, hr, N.succ(np), f_det), hdet_am)
        hmrep_eq = ctx.have(vec_eq_on(N.succ(np), _app(m_rep, i0), _app(m_rep, k0)))
        with ctx.focus():
            c0 = ctx.intro()
            ctx.intro()
            ctx.rewrite(
                ctx.congr(
                    LA._ite_ne(ctx, VA, i0, k0, _app(m0, i0), _app(m0, i0), hne),
                    (Var("_f", VA), _app(Var("_f", VA), c0)),
                )
            )
            ctx.rewrite(
                ctx.congr(
                    LA._ite_eq(ctx, VA, k0, k0, _app(m0, i0), _app(m0, k0), ctx.refl(k0)),
                    (Var("_f", VA), _app(Var("_f", VA), c0)),
                )
            )
            ctx.rfl()
        hmrep0 = ctx.have(Eq(det(*_rops(s), N.succ(np), m_rep), s.zero))
        with ctx.focus():
            h1, h2 = ctx.cases(_spec(ctx, NO.le_total, i0, k0))
            with ctx.focus():
                hlt_ik, heq_ik = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, i0, k0), h1))
                with ctx.focus():
                    ctx.exact(
                        ctx.mp(
                            ctx.mp(ctx.mp(ctx.spec(halt, i0, k0, m_rep), hlt_ik), hk_lts), hmrep_eq
                        )
                    )
                with ctx.focus():
                    ctx.exact(ctx.absurd(ctx.mp(hne, heq_ik), ctx.goals[0].target))
            with ctx.focus():
                hlt_ki, heq_ki = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, k0, i0), h2))
                with ctx.focus():
                    hmrep_sym = ctx.have(vec_eq_on(N.succ(np), _app(m_rep, k0), _app(m_rep, i0)))
                    with ctx.focus():
                        c0 = ctx.intro()
                        hc = ctx.intro()
                        ctx.exact(ctx.symm(ctx.mp(ctx.spec(hmrep_eq, c0), hc)))
                    ctx.exact(
                        ctx.mp(
                            ctx.mp(ctx.mp(ctx.spec(halt, k0, i0, m_rep), hlt_ki), hi_lts), hmrep_sym
                        )
                    )
                with ctx.focus():
                    ctx.exact(ctx.absurd(ctx.mp(hne, ctx.symm(heq_ki)), ctx.goals[0].target))
        ctx.rewrite(hsum_eq)
        ctx.rewrite(hmrep0)
        ctx.ring(using=hr)


@matrix.theorem
def det_ne_zero_iff_invertible() -> Prop:
    """Over a field `F`, `det(n, M) ≠ 0 ↔ is_invertible(n, M)`."""
    return F.forall(
        ForAll(
            [n, M1],
            Iff(
                _ne(det(F.add, F.mul, F.zero, F.one, F.neg, n, M1), F.zero),
                is_invertible(F.add, F.mul, F.zero, F.one, n, M1),
            ),
        )
    )


@matrix.proof(det_ne_zero_iff_invertible)
def _prove_det_ne_zero_iff_invertible(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    hr = ctx.and_left(hf)
    s = CommRing(A, fl.add, fl.mul, fl.zero, fl.one, fl.neg)
    hne01 = ctx.and_left(ctx.and_right(hf))
    hinv = ctx.and_right(ctx.and_right(hf))
    hcs = P._comm_semiring_of(ctx, s, hr)
    n0, m0 = ctx.intro(), ctx.intro()
    id_m = mat_id(fl.zero, fl.one)
    rn = range_list(n0)

    def _right_inv(mat_x: Term, hne_det: Fact) -> tuple[Term, Fact]:
        """From `det(n0, mat_x) ≠ 0`, construct `inv_x = det⁻¹ · adj(mat_x)` with `mat_x · inv_x = I`."""
        d_x = det(*_rops(s), n0, mat_x)
        inv_x = mat_smul(fl.mul, fl.inv(d_x), adjugate(*_rops(s), n0, mat_x))
        h = ctx.have(mat_eq_on(n0, n0, mat_mul(fl.add, fl.mul, fl.zero, n0, mat_x, inv_x), id_m))
        with ctx.focus():
            ri, ci = ctx.intro(), ctx.intro()
            hri, hci = ctx.intro(), ctx.intro()
            f_adj = Lam(
                j,
                fl.mul(_app(_app(mat_x, ri), j), _app(_app(adjugate(*_rops(s), n0, mat_x), j), ci)),
            )
            h1 = ctx.have(
                Eq(
                    _app(_app(mat_mul(fl.add, fl.mul, fl.zero, n0, mat_x, inv_x), ri), ci),
                    fl.mul(fl.inv(d_x), bigop[Nat, A](fl.add, fl.zero, f_adj, rn)),
                )
            )
            with ctx.focus():
                ctx.rewrite(
                    ctx.spec(
                        ctx.mp(_spec(ctx, BN.bigop_mul_left, *s.ops[:4], sorts={"A": A}), hcs),
                        fl.inv(d_x),
                        f_adj,
                        rn,
                    )
                )
                ctx.apply(
                    _spec(
                        ctx,
                        bigop_congr,
                        fl.add,
                        fl.zero,
                        Lam(
                            j,
                            fl.mul(
                                _app(_app(mat_x, ri), j),
                                fl.mul(
                                    fl.inv(d_x), _app(_app(adjugate(*_rops(s), n0, mat_x), j), ci)
                                ),
                            ),
                        ),
                        Lam(j, fl.mul(fl.inv(d_x), _app(f_adj, j))),
                        rn,
                        sorts={"A": Nat, "B": A},
                    )
                )
                ctx.intro()
                ctx.intro()
                ctx.ring(using=hr)
            h2 = ctx.mp(
                ctx.mp(ctx.spec(s.use(ctx, mat_mul_adjugate, hr, n0, mat_x), ri, ci), hri), hci
            )
            hinv_d = ctx.mp(ctx.spec(hinv, d_x), hne_det)
            ctx.exact(
                chain(
                    ctx,
                    h1,
                    ctx.congr(h2, (Var("_x", A), fl.mul(fl.inv(d_x), Var("_x", A)))),
                    ctx.ring_eq(
                        fl.mul(fl.inv(d_x), fl.mul(d_x, _app(_app(id_m, ri), ci))),
                        fl.mul(fl.mul(d_x, fl.inv(d_x)), _app(_app(id_m, ri), ci)),
                        using=hr,
                    ),
                    ctx.congr(
                        hinv_d, (Var("_x", A), fl.mul(Var("_x", A), _app(_app(id_m, ri), ci)))
                    ),
                    ctx.ring_eq(
                        fl.mul(fl.one, _app(_app(id_m, ri), ci)), _app(_app(id_m, ri), ci), using=hr
                    ),
                )
            )
        return inv_x, h

    ctx.split()
    with ctx.focus():  # det ≠ 0 → invertible
        hne = ctx.intro()
        b_m, hab = _right_inv(m0, hne)
        # det(b_m) ≠ 0 since det(m0) · det(b_m) = det(m0 · b_m) = det(I) = 1 ≠ 0!
        hb_ne = ctx.have(_ne(det(*_rops(s), n0, b_m), fl.zero))
        with ctx.focus():
            hbz = ctx.intro()
            h01 = chain(
                ctx,
                ctx.ring_eq(fl.zero, fl.mul(det(*_rops(s), n0, m0), fl.zero), using=hr),
                ctx.congr(
                    ctx.symm(hbz), (Var("_x", A), fl.mul(det(*_rops(s), n0, m0), Var("_x", A)))
                ),
                ctx.symm(s.use(ctx, det_mul, hr, n0, m0, b_m)),
                ctx.mp(
                    s.use(
                        ctx, det_congr, hr, n0, mat_mul(fl.add, fl.mul, fl.zero, n0, m0, b_m), id_m
                    ),
                    hab,
                ),
                s.use(ctx, det_id, hr, n0),
            )
            ctx.exact(ctx.mp(hne01, h01))
        c_m, hbc = _right_inv(b_m, hb_ne)
        # m0 = m0 · I = m0 · (b_m · c_m) = (m0 · b_m) · c_m = I · c_m = c_m on n0 × n0!
        hmc = ctx.have(mat_eq_on(n0, n0, m0, c_m))
        with ctx.focus():
            ri, ci = ctx.intro(), ctx.intro()
            hri, hci = ctx.intro(), ctx.intro()
            # (m0 · (b_m · c_m))(ri, ci) = (m0 · I)(ri, ci) = m0(ri, ci)
            h_mbc = ctx.have(
                Eq(
                    _app(
                        _app(
                            mat_mul(
                                fl.add,
                                fl.mul,
                                fl.zero,
                                n0,
                                m0,
                                mat_mul(fl.add, fl.mul, fl.zero, n0, b_m, c_m),
                            ),
                            ri,
                        ),
                        ci,
                    ),
                    _app(_app(m0, ri), ci),
                )
            )
            with ctx.focus():
                hstep = ctx.have(
                    Eq(
                        _app(
                            _app(
                                mat_mul(
                                    fl.add,
                                    fl.mul,
                                    fl.zero,
                                    n0,
                                    m0,
                                    mat_mul(fl.add, fl.mul, fl.zero, n0, b_m, c_m),
                                ),
                                ri,
                            ),
                            ci,
                        ),
                        _app(_app(mat_mul(fl.add, fl.mul, fl.zero, n0, m0, id_m), ri), ci),
                    )
                )
                with ctx.focus():
                    ctx.apply(
                        _spec(
                            ctx,
                            bigop_congr,
                            fl.add,
                            fl.zero,
                            Lam(
                                j,
                                fl.mul(
                                    _app(_app(m0, ri), j),
                                    _app(
                                        _app(mat_mul(fl.add, fl.mul, fl.zero, n0, b_m, c_m), j), ci
                                    ),
                                ),
                            ),
                            Lam(j, fl.mul(_app(_app(m0, ri), j), _app(_app(id_m, j), ci))),
                            rn,
                            sorts={"A": Nat, "B": A},
                        )
                    )
                    j0 = ctx.intro()
                    hj_mem = ctx.intro()
                    hj_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, n0, j0)), hj_mem)
                    ctx.rewrite(ctx.mp(ctx.mp(ctx.spec(hbc, j0, ci), hj_lt), hci))
                    ctx.rfl()
                ctx.exact(
                    ctx.trans(
                        hstep,
                        ctx.mp(
                            ctx.mp(ctx.spec(s.use(ctx, mat_mul_id_right, hr, n0, m0), ri, ci), hri),
                            hci,
                        ),
                    )
                )
            h_abc = ctx.have(
                Eq(
                    _app(
                        _app(
                            mat_mul(
                                fl.add,
                                fl.mul,
                                fl.zero,
                                n0,
                                mat_mul(fl.add, fl.mul, fl.zero, n0, m0, b_m),
                                c_m,
                            ),
                            ri,
                        ),
                        ci,
                    ),
                    _app(_app(c_m, ri), ci),
                )
            )
            with ctx.focus():
                hstep = ctx.have(
                    Eq(
                        _app(
                            _app(
                                mat_mul(
                                    fl.add,
                                    fl.mul,
                                    fl.zero,
                                    n0,
                                    mat_mul(fl.add, fl.mul, fl.zero, n0, m0, b_m),
                                    c_m,
                                ),
                                ri,
                            ),
                            ci,
                        ),
                        _app(_app(mat_mul(fl.add, fl.mul, fl.zero, n0, id_m, c_m), ri), ci),
                    )
                )
                with ctx.focus():
                    ctx.apply(
                        _spec(
                            ctx,
                            bigop_congr,
                            fl.add,
                            fl.zero,
                            Lam(
                                j,
                                fl.mul(
                                    _app(
                                        _app(mat_mul(fl.add, fl.mul, fl.zero, n0, m0, b_m), ri), j
                                    ),
                                    _app(_app(c_m, j), ci),
                                ),
                            ),
                            Lam(j, fl.mul(_app(_app(id_m, ri), j), _app(_app(c_m, j), ci))),
                            rn,
                            sorts={"A": Nat, "B": A},
                        )
                    )
                    j0 = ctx.intro()
                    hj_mem = ctx.intro()
                    hj_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, n0, j0)), hj_mem)
                    ctx.rewrite(ctx.mp(ctx.mp(ctx.spec(hab, ri, j0), hri), hj_lt))
                    ctx.rfl()
                ctx.exact(
                    ctx.trans(
                        hstep,
                        ctx.mp(
                            ctx.mp(ctx.spec(s.use(ctx, mat_mul_id_left, hr, n0, c_m), ri, ci), hri),
                            hci,
                        ),
                    )
                )
            ctx.exact(
                chain(
                    ctx,
                    ctx.symm(h_mbc),
                    ctx.symm(
                        ctx.congr(
                            s.use(ctx, mat_mul_assoc, hr, n0, m0, b_m, c_m),
                            (Var("_M", MA), _app(_app(Var("_M", MA), ri), ci)),
                        )
                    ),
                    h_abc,
                )
            )
        ctx.exists(b_m)
        ctx.split()
        with ctx.focus():
            ctx.exact(hab)
        with ctx.focus():  # b_m · m0 = b_m · c_m = I
            ri, ci = ctx.intro(), ctx.intro()
            hri, hci = ctx.intro(), ctx.intro()
            hstep = ctx.have(
                Eq(
                    _app(_app(mat_mul(fl.add, fl.mul, fl.zero, n0, b_m, m0), ri), ci),
                    _app(_app(mat_mul(fl.add, fl.mul, fl.zero, n0, b_m, c_m), ri), ci),
                )
            )
            with ctx.focus():
                ctx.apply(
                    _spec(
                        ctx,
                        bigop_congr,
                        fl.add,
                        fl.zero,
                        Lam(j, fl.mul(_app(_app(b_m, ri), j), _app(_app(m0, j), ci))),
                        Lam(j, fl.mul(_app(_app(b_m, ri), j), _app(_app(c_m, j), ci))),
                        rn,
                        sorts={"A": Nat, "B": A},
                    )
                )
                j0 = ctx.intro()
                hj_mem = ctx.intro()
                hj_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, n0, j0)), hj_mem)
                ctx.rewrite(ctx.mp(ctx.mp(ctx.spec(hmc, j0, ci), hj_lt), hci))
                ctx.rfl()
            ctx.exact(ctx.trans(hstep, ctx.mp(ctx.mp(ctx.spec(hbc, ri, ci), hri), hci)))
    with ctx.focus():  # invertible → det ≠ 0
        hinv_m = ctx.intro()
        b_m, hb_pair = ctx.obtain(hinv_m)
        hab = ctx.and_left(hb_pair)
        hz = ctx.intro()
        h01 = chain(
            ctx,
            ctx.ring_eq(fl.zero, fl.mul(fl.zero, det(*_rops(s), n0, b_m)), using=hr),
            ctx.congr(ctx.symm(hz), (Var("_x", A), fl.mul(Var("_x", A), det(*_rops(s), n0, b_m)))),
            ctx.symm(s.use(ctx, det_mul, hr, n0, m0, b_m)),
            ctx.mp(
                s.use(ctx, det_congr, hr, n0, mat_mul(fl.add, fl.mul, fl.zero, n0, m0, b_m), id_m),
                hab,
            ),
            s.use(ctx, det_id, hr, n0),
        )
        ctx.exact(ctx.mp(hne01, h01))
