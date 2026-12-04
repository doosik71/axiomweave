"""Modules, vector spaces, linear maps, finite bases, and Rank-Nullity (`alg.linalg`, M21).

Formalizes left modules over commutative rings, vector spaces over fields, linear maps,
subspaces, kernels, images, finite linear combinations (`data.fin_bigop`), linear
independence, finite bases, the Steinitz Exchange Lemma, dimension uniqueness, finite
basis extension, and the Rank-Nullity Theorem without assuming arbitrary vector spaces
admit a basis.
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
from axiomweave.lib.algebra import field as FL
from axiomweave.lib.algebra import group as G
from axiomweave.lib.algebra import poly as P
from axiomweave.lib.algebra import poly_field as PF
from axiomweave.lib.algebra.structures import (
    CommGroup,
    CommRing,
    Field,
    is_comm_ring,
    is_field,
)
from axiomweave.lib.arithmetic import modular as M
from axiomweave.lib.arithmetic import order as NO
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.data.bigop import bigop, bigop_congr, bigop_op
from axiomweave.lib.data.fin_bigop import (
    bigop_range_succ,
    bigop_range_zero,
    mem_range_iff,
    range_list,
)
from axiomweave.lib.hol.function import comp, injective
from axiomweave.lib.logic.classical import P as EM_P
from axiomweave.lib.logic.classical import em
from axiomweave.lib.numbers.quotient import chain

linalg = Theory("alg.linalg", imports=[PF.poly_field])

A, V, W, U = SortParam("A"), SortParam("V"), SortParam("W"), SortParam("U")
Nat = N.Nat
one_n = N.succ(N.zero)

R = CommRing.over(A)
F = Field.over(A)

# Variable conventions
r_v, s_v, c_v = (Var(name, A) for name in ("r_v", "s_v", "c_v"))
v1, v2, v_x = (Var(name, V) for name in ("v1", "v2", "v_x"))
w1, w2, w_y = (Var(name, W) for name in ("w1", "w2", "w_y"))
i, j, k, m, n, t = (Var(name, Nat) for name in ("i", "j", "k", "m", "n", "t"))

v_add = Var("v_add", Fun(V, V, V))
v_zero = Var("v_zero", V)
v_neg = Var("v_neg", Fun(V, V))
v_smul = Var("v_smul", Fun(A, V, V))

w_add = Var("w_add", Fun(W, W, W))
w_zero = Var("w_zero", W)
w_neg = Var("w_neg", Fun(W, W))
w_smul = Var("w_smul", Fun(A, W, W))

u_add = Var("u_add", Fun(U, U, U))
u_zero = Var("u_zero", U)
u_neg = Var("u_neg", Fun(U, U))
u_smul = Var("u_smul", Fun(A, U, U))

T_map = Var("T_map", Fun(V, W))
S_map = Var("S_map", Fun(W, U))
c_seq, c2_seq = Var("c_seq", Fun(Nat, A)), Var("c2_seq", Fun(Nat, A))
b_seq, b2_seq, u_seq, w_seq = (
    Var(name, Fun(Nat, V)) for name in ("b_seq", "b2_seq", "u_seq", "w_seq")
)

_, _nat_rec_zero, _nat_rec_succ = make_nat_rec(Nat, N.zero, N.succ)


def _app(fn: Term, arg: Term) -> Term:
    res = fn(arg)
    assert isinstance(res, Term)
    return res


def _app2(fn: Term, arg1: Term, arg2: Term) -> Term:
    res = fn(arg1, arg2)
    assert isinstance(res, Term)
    return res


def _ne(a_t: Term, b_t: Term) -> Prop:
    return Not(Eq(a_t, b_t))


def _spec(
    ctx: ProofContext, decl: object, *terms: Term, sorts: dict[str, Sort] | None = None
) -> Fact:
    thm = ctx.thm(decl, sorts=sorts) if sorts is not None else ctx.thm(decl)
    return ctx.spec(thm, *terms) if terms else thm


# --- structure predicates --------------------------------------------------------------


def _tagged_comm_group(m_add: Term, m_zero: Term, m_neg: Term, tag: str) -> Prop:
    """Alpha-equivalent to `is_comm_group` with sort-tagged bound variables."""
    vc = m_zero.sort
    gx, gy, gz = Var(f"_gx_{tag}", vc), Var(f"_gy_{tag}", vc), Var(f"_gz_{tag}", vc)
    mon = And(
        And(
            ForAll(
                [gx, gy, gz],
                Eq(_app2(m_add, _app2(m_add, gx, gy), gz), _app2(m_add, gx, _app2(m_add, gy, gz))),
            ),
            ForAll(gx, Eq(_app2(m_add, m_zero, gx), gx)),
        ),
        ForAll(gx, Eq(_app2(m_add, gx, m_zero), gx)),
    )
    grp = And(
        And(mon, ForAll(gx, Eq(_app2(m_add, _app(m_neg, gx), gx), m_zero))),
        ForAll(gx, Eq(_app2(m_add, gx, _app(m_neg, gx)), m_zero)),
    )
    return And(grp, ForAll([gx, gy], Eq(_app2(m_add, gx, gy), _app2(m_add, gy, gx))))


def is_module(
    r_add: Term,
    r_mul: Term,
    r_zero: Term,
    r_one: Term,
    r_neg: Term,
    m_add: Term,
    m_zero: Term,
    m_neg: Term,
    smul: Term,
) -> Prop:
    """Left module over commutative ring `(r_add, r_mul, r_zero, r_one, r_neg)`."""
    sc = r_zero.sort
    vc = m_zero.sort
    tag = "".join(ch if ch.isalnum() else "_" for ch in str(vc))
    ra, rb = Var(f"_mr_{tag}", sc), Var(f"_ms_{tag}", sc)
    vx, vy = Var(f"_mvx_{tag}", vc), Var(f"_mvy_{tag}", vc)
    vcg = _tagged_comm_group(m_add, m_zero, m_neg, tag)
    return And(
        And(
            is_comm_ring(r_add, r_mul, r_zero, r_one, r_neg),
            vcg,
        ),
        And(
            And(
                ForAll(
                    [ra, vx, vy],
                    Eq(
                        _app2(smul, ra, _app2(m_add, vx, vy)),
                        _app2(m_add, _app2(smul, ra, vx), _app2(smul, ra, vy)),
                    ),
                ),
                ForAll(
                    [ra, rb, vx],
                    Eq(
                        _app2(smul, _app2(r_add, ra, rb), vx),
                        _app2(m_add, _app2(smul, ra, vx), _app2(smul, rb, vx)),
                    ),
                ),
            ),
            And(
                ForAll(
                    [ra, rb, vx],
                    Eq(_app2(smul, _app2(r_mul, ra, rb), vx), _app2(smul, ra, _app2(smul, rb, vx))),
                ),
                ForAll(vx, Eq(_app2(smul, r_one, vx), vx)),
            ),
        ),
    )


def is_vector_space(
    f_add: Term,
    f_mul: Term,
    f_zero: Term,
    f_one: Term,
    f_neg: Term,
    f_inv: Term,
    m_add: Term,
    m_zero: Term,
    m_neg: Term,
    smul: Term,
) -> Prop:
    """Vector space over field `(f_add, f_mul, f_zero, f_one, f_neg, f_inv)`."""
    return And(
        is_field(f_add, f_mul, f_zero, f_one, f_neg, f_inv),
        is_module(f_add, f_mul, f_zero, f_one, f_neg, m_add, m_zero, m_neg, smul),
    )


def is_subspace(sc: Sort, m_add: Term, m_zero: Term, smul: Term, sub_s: Term) -> Prop:
    """Subspace predicate on `sub_s : Set(V)`."""
    vc = m_zero.sort
    ra = Var("_sr", sc)
    vx, vy = Var("_svx", vc), Var("_svy", vc)
    p_mem = lambda t_: _pred1(sub_s, t_)
    return And(
        p_mem(m_zero),
        And(
            ForAll([vx, vy], p_mem(vx) >> (p_mem(vy) >> p_mem(_app2(m_add, vx, vy)))),
            ForAll([ra, vx], p_mem(vx) >> p_mem(_app2(smul, ra, vx))),
        ),
    )


def _pred1(fn: Term, arg: Term) -> Prop:
    res = fn(arg)
    assert isinstance(res, Prop)
    return res


def _rops(r: CommRing | Field) -> tuple[Term, Term, Term, Term, Term]:
    return (r.add, r.mul, r.zero, r.one, r.neg)


def _fops(f: Field) -> tuple[Term, Term, Term, Term, Term, Term]:
    return (f.add, f.mul, f.zero, f.one, f.neg, f.inv)


def is_linear_map(sc: Sort, m_add: Term, m_smul: Term, n_add: Term, n_smul: Term, fn: Term) -> Prop:
    """Linear map `fn : V → W` preserving addition and scalar multiplication."""
    assert isinstance(fn.sort, Fun)
    dom = fn.sort.domain
    tag = "".join(ch if ch.isalnum() else "_" for ch in str(dom))
    ra = Var(f"_lr_{tag}", sc)
    vx, vy = Var(f"_lvx_{tag}", dom), Var(f"_lvy_{tag}", dom)
    return And(
        ForAll(
            [vx, vy], Eq(_app(fn, _app2(m_add, vx, vy)), _app2(n_add, _app(fn, vx), _app(fn, vy)))
        ),
        ForAll([ra, vx], Eq(_app(fn, _app2(m_smul, ra, vx)), _app2(n_smul, ra, _app(fn, vx)))),
    )


def lin_ker(dom: Sort, cod_zero: Term, fn: Term) -> Term:
    """Kernel of `fn`: `λv. fn(v) = 0_W`."""
    vx = Var("_kv", dom)
    return Lam(vx, Eq(_app(fn, vx), cod_zero))


def lin_im(dom: Sort, cod: Sort, fn: Term) -> Term:
    """Image of `fn`: `λw. ∃v. fn(v) = w`."""
    vx, wy = Var("_iv", dom), Var("_iw", cod)
    return Lam(wy, Exists(vx, Eq(_app(fn, vx), wy)))


def lin_comb(m_add: Term, m_zero: Term, smul: Term, n_t: Term, coeffs: Term, basis: Term) -> Term:
    """Finite linear combination `Σ_{i ∈ range(n)} coeffs(i) · basis(i)`."""
    vc = m_zero.sort
    ii = Var("_ci", Nat)
    return bigop[Nat, vc](
        m_add, m_zero, Lam(ii, _app2(smul, _app(coeffs, ii), _app(basis, ii))), range_list(n_t)
    )


def in_span(
    sc: Sort, m_add: Term, m_zero: Term, smul: Term, n_t: Term, basis: Term, vec: Term
) -> Prop:
    """`vec` lies in the span of `basis[0..n-1]`."""
    cc = Var("_sc", Fun(Nat, sc))
    return Exists(cc, Eq(vec, lin_comb(m_add, m_zero, smul, n_t, cc, basis)))


def is_lin_indep(
    r_zero: Term, m_add: Term, m_zero: Term, smul: Term, n_t: Term, basis: Term
) -> Prop:
    """`basis[0..n-1]` is linearly independent."""
    sc = r_zero.sort
    cc = Var("_ic", Fun(Nat, sc))
    ii = Var("_ii", Nat)
    return ForAll(
        cc,
        Eq(lin_comb(m_add, m_zero, smul, n_t, cc, basis), m_zero)
        >> ForAll(ii, NO.lt(ii, n_t) >> Eq(_app(cc, ii), r_zero)),
    )


def is_spanning(sc: Sort, m_add: Term, m_zero: Term, smul: Term, n_t: Term, basis: Term) -> Prop:
    """`basis[0..n-1]` spans the entire vector space."""
    vc = m_zero.sort
    tag = "".join(ch if ch.isalnum() else "_" for ch in str(vc))
    vx = Var(f"_sv_{tag}", vc)
    return ForAll(vx, in_span(sc, m_add, m_zero, smul, n_t, basis, vx))


def spans_set(
    sc: Sort, m_add: Term, m_zero: Term, smul: Term, sub_s: Term, n_t: Term, basis: Term
) -> Prop:
    """`basis[0..n-1]` lies in `sub_s` and spans `sub_s`."""
    vc = m_zero.sort
    tag = "".join(ch if ch.isalnum() else "_" for ch in str(vc))
    ii = Var(f"_bi_{tag}", Nat)
    vx = Var(f"_bv_{tag}", vc)
    return And(
        ForAll(ii, NO.lt(ii, n_t) >> _pred1(sub_s, _app(basis, ii))),
        ForAll(vx, _pred1(sub_s, vx) >> in_span(sc, m_add, m_zero, smul, n_t, basis, vx)),
    )


def is_basis_of(
    r_zero: Term, m_add: Term, m_zero: Term, smul: Term, sub_s: Term, n_t: Term, basis: Term
) -> Prop:
    """`basis[0..n-1]` is a finite basis of subspace `sub_s`."""
    return And(
        is_lin_indep(r_zero, m_add, m_zero, smul, n_t, basis),
        spans_set(r_zero.sort, m_add, m_zero, smul, sub_s, n_t, basis),
    )


def is_basis(r_zero: Term, m_add: Term, m_zero: Term, smul: Term, n_t: Term, basis: Term) -> Prop:
    """`basis[0..n-1]` is a finite basis of the entire space."""
    return And(
        is_lin_indep(r_zero, m_add, m_zero, smul, n_t, basis),
        is_spanning(r_zero.sort, m_add, m_zero, smul, n_t, basis),
    )


# --- helper unpackers for module proofs ------------------------------------------------


def _mod_parts(ctx: ProofContext, hm: Fact) -> tuple[Fact, Fact, Fact, Fact, Fact, Fact]:
    """Unpack `(hring, hcg, hsmul_vadd, hsmul_radd, hsmul_mul, hsmul_one)` from `is_module`."""
    h1, h2 = ctx.and_left(hm), ctx.and_right(hm)
    hring, hcg = ctx.and_left(h1), ctx.and_right(h1)
    h2a, h2b = ctx.and_left(h2), ctx.and_right(h2)
    return (
        hring,
        hcg,
        ctx.and_left(h2a),
        ctx.and_right(h2a),
        ctx.and_left(h2b),
        ctx.and_right(h2b),
    )


def _cg_cm(ctx: ProofContext, hcg: Fact) -> Fact:
    """Extract `is_comm_monoid` from `is_comm_group`."""
    return ctx.and_intro(ctx.and_left(ctx.and_left(ctx.and_left(hcg))), ctx.and_right(hcg))


def _use_ring(
    ctx: ProofContext, s: CommRing, decl: object, hr: Fact, sorts: dict[str, Sort]
) -> Fact:
    return ctx.mp(_spec(ctx, decl, *s.ops, sorts=sorts), hr)


def _cg_cancel_left(
    ctx: ProofContext,
    v_add_t: Term,
    v_zero_t: Term,
    v_neg_t: Term,
    hcg: Fact,
    a_t: Term,
    b_t: Term,
    c_t: Term,
    heq: Fact,
) -> Fact:
    """From `a + b = a + c` in a `CommGroup`, deduce `b = c`."""
    cg = CommGroup(v_zero_t.sort, v_add_t, v_zero_t, v_neg_t)
    return ctx.mp(cg.use(ctx, G.mul_left_cancel, ctx.and_left(hcg), a_t, b_t, c_t), heq)


# --- basic module & linear map laws ----------------------------------------------------


@linalg.theorem
def smul_zero_scalar() -> Prop:
    """`0_R · v = 0_V`."""
    return R.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul],
            is_module(*_rops(R), v_add, v_zero, v_neg, v_smul)
            >> ForAll(v_x, Eq(_app2(v_smul, R.zero, v_x), v_zero)),
        )
    )


@linalg.proof(smul_zero_scalar)
def _prove_smul_zero_scalar(ctx: ProofContext) -> None:
    s, _ = (CommRing(A, *[ctx.intro() for _ in range(5)]), ctx.intro())
    va, vz, vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hm = ctx.intro()
    hring, hcg, _hva, hra, _hmul, _hone = _mod_parts(ctx, hm)
    vx = ctx.intro()
    zv = _app2(vs, s.zero, vx)
    # 0·v + 0·v = (0+0)·v = 0·v = 0·v + 0_V → cancel 0·v
    hadd0 = ctx.ring_eq(s.add(s.zero, s.zero), s.zero, using=hring)
    hcg_g = ctx.and_left(hcg)
    hcg_mon = ctx.and_left(ctx.and_left(hcg_g))
    hrid = ctx.and_right(hcg_mon)
    heq = chain(
        ctx,
        ctx.symm(ctx.spec(hra, s.zero, s.zero, vx)),
        ctx.congr(hadd0, (Var("_r", A), _app2(vs, Var("_r", A), vx))),
        ctx.symm(ctx.spec(hrid, zv)),
    )
    ctx.exact(_cg_cancel_left(ctx, va, vz, vn, hcg, zv, zv, vz, heq))


@linalg.theorem
def smul_zero_vec() -> Prop:
    """`r · 0_V = 0_V`."""
    return R.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul],
            is_module(*_rops(R), v_add, v_zero, v_neg, v_smul)
            >> ForAll(r_v, Eq(_app2(v_smul, r_v, v_zero), v_zero)),
        )
    )


@linalg.proof(smul_zero_vec)
def _prove_smul_zero_vec(ctx: ProofContext) -> None:
    _s = CommRing(A, *[ctx.intro() for _ in range(5)])
    ctx.intro()
    va, vz, vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hm = ctx.intro()
    _hring, hcg, hva, _hra, _hmul, _hone = _mod_parts(ctx, hm)
    r0 = ctx.intro()
    rz = _app2(vs, r0, vz)
    hrid = ctx.and_right(ctx.and_left(ctx.and_left(ctx.and_left(hcg))))
    heq = chain(
        ctx,
        ctx.symm(ctx.spec(hva, r0, vz, vz)),
        ctx.congr(ctx.spec(hrid, vz), (Var("_v", V), _app2(vs, r0, Var("_v", V)))),
        ctx.symm(ctx.spec(hrid, rz)),
    )
    ctx.exact(_cg_cancel_left(ctx, va, vz, vn, hcg, rz, rz, vz, heq))


@linalg.theorem
def smul_neg_scalar() -> Prop:
    """`(-r) · v = -(r · v)`."""
    return R.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul],
            is_module(*_rops(R), v_add, v_zero, v_neg, v_smul)
            >> ForAll(
                [r_v, v_x], Eq(_app2(v_smul, R.neg(r_v), v_x), _app(v_neg, _app2(v_smul, r_v, v_x)))
            ),
        )
    )


@linalg.proof(smul_neg_scalar)
def _prove_smul_neg_scalar(ctx: ProofContext) -> None:
    s = CommRing(A, *[ctx.intro() for _ in range(5)])
    hr = ctx.intro()
    va, vz, vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hm = ctx.intro()
    hring, hcg, _hva, hra, _hmul, _hone = _mod_parts(ctx, hm)
    r0, vx = ctx.intro(), ctx.intro()
    rv = _app2(vs, r0, vx)
    nrv = _app2(vs, s.neg(r0), vx)
    # rv + nrv = (r + (-r))·v = 0·v = 0_V = rv + (-rv) → cancel rv
    hinv_r = ctx.and_right(ctx.and_left(hcg))
    heq = chain(
        ctx,
        ctx.symm(ctx.spec(hra, r0, s.neg(r0), vx)),
        ctx.congr(
            ctx.ring_eq(s.add(r0, s.neg(r0)), s.zero, using=hring),
            (Var("_r", A), _app2(vs, Var("_r", A), vx)),
        ),
        ctx.spec(
            ctx.mp(
                ctx.spec(_use_ring(ctx, s, smul_zero_scalar, hr, {"A": A, "V": V}), va, vz, vn, vs),
                hm,
            ),
            vx,
        ),
        ctx.symm(ctx.spec(hinv_r, rv)),
    )
    ctx.exact(_cg_cancel_left(ctx, va, vz, vn, hcg, rv, nrv, _app(vn, rv), heq))


@linalg.theorem
def linear_map_zero() -> Prop:
    """`T(0_V) = 0_W` for any linear map `T : V → W`."""
    return R.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul, w_add, w_zero, w_neg, w_smul, T_map],
            is_module(*_rops(R), v_add, v_zero, v_neg, v_smul)
            >> (
                is_module(*_rops(R), w_add, w_zero, w_neg, w_smul)
                >> (
                    is_linear_map(A, v_add, v_smul, w_add, w_smul, T_map)
                    >> Eq(_app(T_map, v_zero), w_zero)
                )
            ),
        )
    )


@linalg.proof(linear_map_zero)
def _prove_linear_map_zero(ctx: ProofContext) -> None:
    s = CommRing(A, *[ctx.intro() for _ in range(5)])
    hr = ctx.intro()
    va, vz, vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    wa, wz, wn, ws = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    t0 = ctx.intro()
    hmv, hmw, hlin = ctx.intro(), ctx.intro(), ctx.intro()
    hlin_s = ctx.and_right(hlin)
    # T(0_V) = T(0_R · 0_V) = 0_R · T(0_V) = 0_W
    h1 = ctx.symm(
        ctx.spec(
            ctx.mp(
                ctx.spec(_use_ring(ctx, s, smul_zero_scalar, hr, {"A": A, "V": V}), va, vz, vn, vs),
                hmv,
            ),
            vz,
        )
    )
    h2 = ctx.spec(hlin_s, s.zero, vz)
    h3 = ctx.spec(
        ctx.mp(
            ctx.spec(_use_ring(ctx, s, smul_zero_scalar, hr, {"A": A, "V": W}), wa, wz, wn, ws), hmw
        ),
        _app(t0, vz),
    )
    ctx.exact(chain(ctx, ctx.congr(h1, (Var("_v", V), _app(t0, Var("_v", V)))), h2, h3))


@linalg.theorem
def linear_map_neg() -> Prop:
    """`T(-v) = -T(v)` for any linear map `T : V → W`."""
    return R.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul, w_add, w_zero, w_neg, w_smul, T_map],
            is_module(*_rops(R), v_add, v_zero, v_neg, v_smul)
            >> (
                is_module(*_rops(R), w_add, w_zero, w_neg, w_smul)
                >> (
                    is_linear_map(A, v_add, v_smul, w_add, w_smul, T_map)
                    >> ForAll(v_x, Eq(_app(T_map, _app(v_neg, v_x)), _app(w_neg, _app(T_map, v_x))))
                )
            ),
        )
    )


@linalg.proof(linear_map_neg)
def _prove_linear_map_neg(ctx: ProofContext) -> None:
    s = CommRing(A, *[ctx.intro() for _ in range(5)])
    hr = ctx.intro()
    va, vz, vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    wa, wz, wn, ws = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    t0 = ctx.intro()
    hmv, hmw, hlin = ctx.intro(), ctx.intro(), ctx.intro()
    vx = ctx.intro()
    _, hcg_w, *_ = _mod_parts(ctx, hmw)
    _, hcg_v, *_ = _mod_parts(ctx, hmv)
    hinv_v = ctx.and_right(ctx.and_left(hcg_v))
    hinv_w = ctx.and_right(ctx.and_left(hcg_w))
    hlin_a = ctx.and_left(hlin)
    htz = ctx.mp(
        ctx.mp(
            ctx.mp(
                ctx.spec(
                    _use_ring(ctx, s, linear_map_zero, hr, {"A": A, "V": V, "W": W}),
                    va,
                    vz,
                    vn,
                    vs,
                    wa,
                    wz,
                    wn,
                    ws,
                    t0,
                ),
                hmv,
            ),
            hmw,
        ),
        hlin,
    )
    # T(v) + T(-v) = T(v + (-v)) = T(0_V) = 0_W = T(v) + (-T(v))
    heq = chain(
        ctx,
        ctx.symm(ctx.spec(hlin_a, vx, _app(vn, vx))),
        ctx.congr(ctx.spec(hinv_v, vx), (Var("_v", V), _app(t0, Var("_v", V)))),
        htz,
        ctx.symm(ctx.spec(hinv_w, _app(t0, vx))),
    )
    ctx.exact(
        _cg_cancel_left(
            ctx,
            wa,
            wz,
            wn,
            hcg_w,
            _app(t0, vx),
            _app(t0, _app(vn, vx)),
            _app(wn, _app(t0, vx)),
            heq,
        )
    )


@linalg.theorem
def linear_map_comp() -> Prop:
    """Composition of two linear maps is linear."""
    return ForAll(
        [v_add, v_smul, w_add, w_smul, u_add, u_smul, T_map, S_map],
        is_linear_map(A, v_add, v_smul, w_add, w_smul, T_map)
        >> (
            is_linear_map(A, w_add, w_smul, u_add, u_smul, S_map)
            >> is_linear_map(A, v_add, v_smul, u_add, u_smul, comp(S_map, T_map))
        ),
    )


@linalg.proof(linear_map_comp)
def _prove_linear_map_comp(ctx: ProofContext) -> None:
    _va, _vs, _wa, _ws, _ua, _us, t0, _s0 = [ctx.intro() for _ in range(8)]
    ht, hs = ctx.intro(), ctx.intro()
    hta, hts = ctx.and_left(ht), ctx.and_right(ht)
    hsa, hss = ctx.and_left(hs), ctx.and_right(hs)
    ctx.split()
    with ctx.focus():
        x0, y0 = ctx.intro(), ctx.intro()
        ctx.rewrite(ctx.spec(hta, x0, y0))
        ctx.exact(ctx.spec(hsa, _app(t0, x0), _app(t0, y0)))
    with ctx.focus():
        r0, x0 = ctx.intro(), ctx.intro()
        ctx.rewrite(ctx.spec(hts, r0, x0))
        ctx.exact(ctx.spec(hss, r0, _app(t0, x0)))


@linalg.theorem
def linear_map_lin_comb() -> Prop:
    """`T(Σ_{i < n} c(i)·b(i)) = Σ_{i < n} c(i)·T(b(i))`."""
    return R.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul, w_add, w_zero, w_neg, w_smul, T_map],
            is_module(*_rops(R), v_add, v_zero, v_neg, v_smul)
            >> (
                is_module(*_rops(R), w_add, w_zero, w_neg, w_smul)
                >> (
                    is_linear_map(A, v_add, v_smul, w_add, w_smul, T_map)
                    >> ForAll(
                        [n, c_seq, b_seq],
                        Eq(
                            _app(T_map, lin_comb(v_add, v_zero, v_smul, n, c_seq, b_seq)),
                            lin_comb(
                                w_add, w_zero, w_smul, n, c_seq, Lam(i, _app(T_map, _app(b_seq, i)))
                            ),
                        ),
                    )
                )
            ),
        )
    )


@linalg.proof(linear_map_lin_comb)
def _prove_linear_map_lin_comb(ctx: ProofContext) -> None:
    s = CommRing(A, *[ctx.intro() for _ in range(5)])
    hr = ctx.intro()
    va, vz, vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    wa, wz, wn, ws = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    t0 = ctx.intro()
    hmv, hmw, hlin = ctx.intro(), ctx.intro(), ctx.intro()
    _, hcg_v, *_ = _mod_parts(ctx, hmv)
    _, hcg_w, *_ = _mod_parts(ctx, hmw)
    hmon_v = ctx.and_left(_cg_cm(ctx, hcg_v))
    hmon_w = ctx.and_left(_cg_cm(ctx, hcg_w))
    bv_succ = ctx.mp(_spec(ctx, bigop_range_succ, va, vz, sorts={"C": V}), hmon_v)
    bw_succ = ctx.mp(_spec(ctx, bigop_range_succ, wa, wz, sorts={"C": W}), hmon_w)
    hlin_a, hlin_s = ctx.and_left(hlin), ctx.and_right(hlin)
    htz = ctx.mp(
        ctx.mp(
            ctx.mp(
                ctx.spec(
                    _use_ring(ctx, s, linear_map_zero, hr, {"A": A, "V": V, "W": W}),
                    va,
                    vz,
                    vn,
                    vs,
                    wa,
                    wz,
                    wn,
                    ws,
                    t0,
                ),
                hmv,
            ),
            hmw,
        ),
        hlin,
    )
    ctx.induction()
    with ctx.focus():
        c0, b0 = ctx.intro(), ctx.intro()
        fv = Lam(Var("_ci", Nat), _app2(vs, _app(c0, Var("_ci", Nat)), _app(b0, Var("_ci", Nat))))
        fw = Lam(
            Var("_ci", Nat),
            _app2(ws, _app(c0, Var("_ci", Nat)), _app(t0, _app(b0, Var("_ci", Nat)))),
        )
        ctx.rewrite(_spec(ctx, bigop_range_zero, va, vz, fv, sorts={"C": V}))
        ctx.rewrite(_spec(ctx, bigop_range_zero, wa, wz, fw, sorts={"C": W}))
        ctx.exact(htz)
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        c0, b0 = ctx.intro(), ctx.intro()
        fv = Lam(Var("_ci", Nat), _app2(vs, _app(c0, Var("_ci", Nat)), _app(b0, Var("_ci", Nat))))
        fw = Lam(
            Var("_ci", Nat),
            _app2(ws, _app(c0, Var("_ci", Nat)), _app(t0, _app(b0, Var("_ci", Nat)))),
        )
        ctx.rewrite(ctx.spec(bv_succ, fv, n0))
        ctx.rewrite(ctx.spec(bw_succ, fw, n0))
        ctx.rewrite(
            ctx.spec(
                hlin_a, lin_comb(va, vz, vs, n0, c0, b0), _app2(vs, _app(c0, n0), _app(b0, n0))
            )
        )
        ctx.rewrite(ctx.spec(ih, c0, b0))
        ctx.rewrite(ctx.spec(hlin_s, _app(c0, n0), _app(b0, n0)))
        ctx.rfl()


@linalg.theorem
def ker_is_subspace() -> Prop:
    """`lin_ker(T)` is a subspace of `V`."""
    return R.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul, w_add, w_zero, w_neg, w_smul, T_map],
            is_module(*_rops(R), v_add, v_zero, v_neg, v_smul)
            >> (
                is_module(*_rops(R), w_add, w_zero, w_neg, w_smul)
                >> (
                    is_linear_map(A, v_add, v_smul, w_add, w_smul, T_map)
                    >> is_subspace(A, v_add, v_zero, v_smul, lin_ker(V, w_zero, T_map))
                )
            ),
        )
    )


@linalg.proof(ker_is_subspace)
def _prove_ker_is_subspace(ctx: ProofContext) -> None:
    s = CommRing(A, *[ctx.intro() for _ in range(5)])
    hr = ctx.intro()
    va, vz, vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    wa, wz, wn, ws = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    t0 = ctx.intro()
    hmv, hmw, hlin = ctx.intro(), ctx.intro(), ctx.intro()
    _, hcg_w, *_ = _mod_parts(ctx, hmw)
    hrid_w = ctx.and_right(ctx.and_left(ctx.and_left(ctx.and_left(hcg_w))))
    hlin_a, hlin_s = ctx.and_left(hlin), ctx.and_right(hlin)
    ctx.split()
    with ctx.focus():  # 0_V ∈ ker(T)
        ctx.exact(
            ctx.mp(
                ctx.mp(
                    ctx.mp(
                        ctx.spec(
                            _use_ring(ctx, s, linear_map_zero, hr, {"A": A, "V": V, "W": W}),
                            va,
                            vz,
                            vn,
                            vs,
                            wa,
                            wz,
                            wn,
                            ws,
                            t0,
                        ),
                        hmv,
                    ),
                    hmw,
                ),
                hlin,
            )
        )
    with ctx.focus():
        ctx.split()
        with ctx.focus():  # closed under add
            x0, y0 = ctx.intro(), ctx.intro()
            hx, hy = ctx.intro(), ctx.intro()
            ctx.rewrite(ctx.spec(hlin_a, x0, y0))
            ctx.rewrite(hx)
            ctx.rewrite(hy)
            ctx.exact(ctx.spec(hrid_w, wz))
        with ctx.focus():  # closed under smul
            r0, x0 = ctx.intro(), ctx.intro()
            hx = ctx.intro()
            ctx.rewrite(ctx.spec(hlin_s, r0, x0))
            ctx.rewrite(hx)
            ctx.exact(
                ctx.spec(
                    ctx.mp(
                        ctx.spec(
                            _use_ring(ctx, s, smul_zero_vec, hr, {"A": A, "V": W}), wa, wz, wn, ws
                        ),
                        hmw,
                    ),
                    r0,
                )
            )


@linalg.theorem
def im_is_subspace() -> Prop:
    """`lin_im(T)` is a subspace of `W`."""
    return R.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul, w_add, w_zero, w_neg, w_smul, T_map],
            is_module(*_rops(R), v_add, v_zero, v_neg, v_smul)
            >> (
                is_module(*_rops(R), w_add, w_zero, w_neg, w_smul)
                >> (
                    is_linear_map(A, v_add, v_smul, w_add, w_smul, T_map)
                    >> is_subspace(A, w_add, w_zero, w_smul, lin_im(V, W, T_map))
                )
            ),
        )
    )


@linalg.proof(im_is_subspace)
def _prove_im_is_subspace(ctx: ProofContext) -> None:
    s = CommRing(A, *[ctx.intro() for _ in range(5)])
    hr = ctx.intro()
    va, vz, vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    wa, wz, wn, ws = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    t0 = ctx.intro()
    hmv, hmw, hlin = ctx.intro(), ctx.intro(), ctx.intro()
    hlin_a, hlin_s = ctx.and_left(hlin), ctx.and_right(hlin)
    ctx.split()
    with ctx.focus():  # 0_W ∈ im(T)
        ctx.exists(vz)
        ctx.exact(
            ctx.mp(
                ctx.mp(
                    ctx.mp(
                        ctx.spec(
                            _use_ring(ctx, s, linear_map_zero, hr, {"A": A, "V": V, "W": W}),
                            va,
                            vz,
                            vn,
                            vs,
                            wa,
                            wz,
                            wn,
                            ws,
                            t0,
                        ),
                        hmv,
                    ),
                    hmw,
                ),
                hlin,
            )
        )
    with ctx.focus():
        ctx.split()
        with ctx.focus():  # closed under add
            _x, _y = ctx.intro(), ctx.intro()
            hx, hy = ctx.intro(), ctx.intro()
            vx, hvx = ctx.obtain(hx)
            vy, hvy = ctx.obtain(hy)
            ctx.exists(_app2(va, vx, vy))
            ctx.rewrite(ctx.spec(hlin_a, vx, vy))
            ctx.rewrite(hvx)
            ctx.rewrite(hvy)
            ctx.rfl()
        with ctx.focus():  # closed under smul
            r0, _y = ctx.intro(), ctx.intro()
            hy = ctx.intro()
            vy, hvy = ctx.obtain(hy)
            ctx.exists(_app2(vs, r0, vy))
            ctx.rewrite(ctx.spec(hlin_s, r0, vy))
            ctx.rewrite(hvy)
            ctx.rfl()


@linalg.theorem
def linear_map_inj_iff_ker_trivial() -> Prop:
    """`injective(T) ↔ (∀v. T(v) = 0_W → v = 0_V)`."""
    return R.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul, w_add, w_zero, w_neg, w_smul, T_map],
            is_module(*_rops(R), v_add, v_zero, v_neg, v_smul)
            >> (
                is_module(*_rops(R), w_add, w_zero, w_neg, w_smul)
                >> (
                    is_linear_map(A, v_add, v_smul, w_add, w_smul, T_map)
                    >> Iff(
                        injective(T_map),
                        ForAll(v_x, Eq(_app(T_map, v_x), w_zero) >> Eq(v_x, v_zero)),
                    )
                )
            ),
        )
    )


@linalg.proof(linear_map_inj_iff_ker_trivial)
def _prove_linear_map_inj_iff_ker_trivial(ctx: ProofContext) -> None:
    s = CommRing(A, *[ctx.intro() for _ in range(5)])
    hr = ctx.intro()
    va, vz, vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    wa, wz, wn, ws = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    t0 = ctx.intro()
    hmv, hmw, hlin = ctx.intro(), ctx.intro(), ctx.intro()
    _, hcg_v, *_ = _mod_parts(ctx, hmv)
    _, hcg_w, *_ = _mod_parts(ctx, hmw)
    hlin_a = ctx.and_left(hlin)
    htz = ctx.mp(
        ctx.mp(
            ctx.mp(
                ctx.spec(
                    _use_ring(ctx, s, linear_map_zero, hr, {"A": A, "V": V, "W": W}),
                    va,
                    vz,
                    vn,
                    vs,
                    wa,
                    wz,
                    wn,
                    ws,
                    t0,
                ),
                hmv,
            ),
            hmw,
        ),
        hlin,
    )
    htn = ctx.mp(
        ctx.mp(
            ctx.mp(
                ctx.spec(
                    _use_ring(ctx, s, linear_map_neg, hr, {"A": A, "V": V, "W": W}),
                    va,
                    vz,
                    vn,
                    vs,
                    wa,
                    wz,
                    wn,
                    ws,
                    t0,
                ),
                hmv,
            ),
            hmw,
        ),
        hlin,
    )
    ctx.split()
    with ctx.focus():  # injective → trivial ker
        hinj = ctx.intro()
        vx = ctx.intro()
        htx = ctx.intro()
        ctx.exact(ctx.mp(ctx.spec(hinj, vx, vz), ctx.trans(htx, ctx.symm(htz))))
    with ctx.focus():  # trivial ker → injective
        hker = ctx.intro()
        x0, y0 = ctx.intro(), ctx.intro()
        heq = ctx.intro()
        hinv_w = ctx.and_right(ctx.and_left(hcg_w))
        ctx.and_right(ctx.and_left(hcg_v))
        hmon_v = ctx.and_left(ctx.and_left(ctx.and_left(hcg_v)))
        hassoc_v, hlid_v = ctx.and_left(ctx.and_left(hmon_v)), ctx.and_right(ctx.and_left(hmon_v))
        hrid_v = ctx.and_right(hmon_v)
        hinvl_v = ctx.and_right(ctx.and_left(ctx.and_left(hcg_v)))
        # T(x0 + (-y0)) = T(x0) + (-T(y0)) = T(y0) + (-T(y0)) = 0_W
        htdiff = chain(
            ctx,
            ctx.spec(hlin_a, x0, _app(vn, y0)),
            ctx.congr(ctx.spec(htn, y0), (Var("_w", W), _app2(wa, _app(t0, x0), Var("_w", W)))),
            ctx.congr(heq, (Var("_w", W), _app2(wa, Var("_w", W), _app(wn, _app(t0, y0))))),
            ctx.spec(hinv_w, _app(t0, y0)),
        )
        hdiff0 = ctx.mp(ctx.spec(hker, _app2(va, x0, _app(vn, y0))), htdiff)
        # x0 = (x0 + (-y0)) + y0 = 0_V + y0 = y0
        ctx.exact(
            chain(
                ctx,
                ctx.symm(ctx.spec(hrid_v, x0)),
                ctx.congr(
                    ctx.symm(ctx.spec(hinvl_v, y0)), (Var("_v", V), _app2(va, x0, Var("_v", V)))
                ),
                ctx.symm(ctx.spec(hassoc_v, x0, _app(vn, y0), y0)),
                ctx.congr(hdiff0, (Var("_v", V), _app2(va, Var("_v", V), y0))),
                ctx.spec(hlid_v, y0),
            )
        )


# --- lin_comb algebraic helpers --------------------------------------------------------


@linalg.theorem
def lin_comb_add() -> Prop:
    """`lin_comb(n, c1 + c2, b) = lin_comb(n, c1, b) + lin_comb(n, c2, b)`."""
    return R.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul],
            is_module(*_rops(R), v_add, v_zero, v_neg, v_smul)
            >> ForAll(
                [n, c_seq, c2_seq, b_seq],
                Eq(
                    lin_comb(
                        v_add,
                        v_zero,
                        v_smul,
                        n,
                        Lam(i, R.add(_app(c_seq, i), _app(c2_seq, i))),
                        b_seq,
                    ),
                    _app2(
                        v_add,
                        lin_comb(v_add, v_zero, v_smul, n, c_seq, b_seq),
                        lin_comb(v_add, v_zero, v_smul, n, c2_seq, b_seq),
                    ),
                ),
            ),
        )
    )


@linalg.proof(lin_comb_add)
def _prove_lin_comb_add(ctx: ProofContext) -> None:
    s = CommRing(A, *[ctx.intro() for _ in range(5)])
    ctx.intro()
    va, vz, _vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hm = ctx.intro()
    _, hcg, _, hra, _, _ = _mod_parts(ctx, hm)
    hcm = _cg_cm(ctx, hcg)
    n0, c1, c2, b0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    f1 = Lam(Var("_ci", Nat), _app2(vs, _app(c1, Var("_ci", Nat)), _app(b0, Var("_ci", Nat))))
    f2 = Lam(Var("_ci", Nat), _app2(vs, _app(c2, Var("_ci", Nat)), _app(b0, Var("_ci", Nat))))
    f12 = Lam(
        Var("_ci", Nat),
        _app2(
            vs,
            s.add(_app(c1, Var("_ci", Nat)), _app(c2, Var("_ci", Nat))),
            _app(b0, Var("_ci", Nat)),
        ),
    )
    ctx.rewrite(
        ctx.spec(
            ctx.mp(_spec(ctx, bigop_op, va, vz, sorts={"A": Nat, "B": V}), hcm),
            f1,
            f2,
            range_list(n0),
        ),
        reverse=True,
    )
    ctx.apply(
        _spec(
            ctx,
            bigop_congr,
            va,
            vz,
            f12,
            Lam(Var("_ci", Nat), _app2(va, _app(f1, Var("_ci", Nat)), _app(f2, Var("_ci", Nat)))),
            range_list(n0),
            sorts={"A": Nat, "B": V},
        )
    )
    i0 = ctx.intro()
    ctx.intro()
    ctx.exact(ctx.spec(hra, _app(c1, i0), _app(c2, i0), _app(b0, i0)))


@linalg.theorem
def lin_comb_smul() -> Prop:
    """`r · lin_comb(n, c, b) = lin_comb(n, λi. r · c(i), b)`."""
    return R.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul],
            is_module(*_rops(R), v_add, v_zero, v_neg, v_smul)
            >> ForAll(
                [n, r_v, c_seq, b_seq],
                Eq(
                    _app2(v_smul, r_v, lin_comb(v_add, v_zero, v_smul, n, c_seq, b_seq)),
                    lin_comb(v_add, v_zero, v_smul, n, Lam(i, R.mul(r_v, _app(c_seq, i))), b_seq),
                ),
            ),
        )
    )


@linalg.proof(lin_comb_smul)
def _prove_lin_comb_smul(ctx: ProofContext) -> None:
    s = CommRing(A, *[ctx.intro() for _ in range(5)])
    hr = ctx.intro()
    va, vz, vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hm = ctx.intro()
    _, hcg, hva, _, hmul, _ = _mod_parts(ctx, hm)
    hmon = ctx.and_left(_cg_cm(ctx, hcg))
    b_succ = ctx.mp(_spec(ctx, bigop_range_succ, va, vz, sorts={"C": V}), hmon)
    ctx.induction()
    with ctx.focus():
        r0, c0, b0 = ctx.intro(), ctx.intro(), ctx.intro()
        f1 = Lam(Var("_ci", Nat), _app2(vs, _app(c0, Var("_ci", Nat)), _app(b0, Var("_ci", Nat))))
        f2 = Lam(
            Var("_ci", Nat),
            _app2(vs, s.mul(r0, _app(c0, Var("_ci", Nat))), _app(b0, Var("_ci", Nat))),
        )
        ctx.rewrite(_spec(ctx, bigop_range_zero, va, vz, f1, sorts={"C": V}))
        ctx.rewrite(_spec(ctx, bigop_range_zero, va, vz, f2, sorts={"C": V}))
        ctx.exact(
            ctx.spec(
                ctx.mp(
                    ctx.spec(
                        _use_ring(ctx, s, smul_zero_vec, hr, {"A": A, "V": V}), va, vz, vn, vs
                    ),
                    hm,
                ),
                r0,
            )
        )
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        r0, c0, b0 = ctx.intro(), ctx.intro(), ctx.intro()
        f1 = Lam(Var("_ci", Nat), _app2(vs, _app(c0, Var("_ci", Nat)), _app(b0, Var("_ci", Nat))))
        f2 = Lam(
            Var("_ci", Nat),
            _app2(vs, s.mul(r0, _app(c0, Var("_ci", Nat))), _app(b0, Var("_ci", Nat))),
        )
        ctx.rewrite(ctx.spec(b_succ, f1, n0))
        ctx.rewrite(ctx.spec(b_succ, f2, n0))
        ctx.rewrite(
            ctx.spec(
                hva, r0, lin_comb(va, vz, vs, n0, c0, b0), _app2(vs, _app(c0, n0), _app(b0, n0))
            )
        )
        ctx.rewrite(ctx.spec(ih, r0, c0, b0))
        ctx.rewrite(ctx.spec(hmul, r0, _app(c0, n0), _app(b0, n0)))
        ctx.rfl()


# --- sequence helpers and Steinitz / Rank-Nullity --------------------------------------


def _sort_tag(carrier: Sort) -> str:
    return "".join(ch if ch.isalnum() else "_" for ch in str(carrier))


def _ite_sort(carrier: Sort, cond: Term, then_t: Term, else_t: Term) -> Term:
    """Sort-tagged `Nat` branch: `else_t` if `cond = 0`, `then_t` if `cond = S(_)`."""
    tag = _sort_tag(carrier)
    _m, _ih = Var(f"_im_{tag}", Nat), Var(f"_iih_{tag}", carrier)
    return P._nat_rec_a(carrier, else_t, Lam([_m, _ih], then_t), cond)


def seq_set(carrier: Sort, seq: Term, idx: Term, val: Term) -> Term:
    """Sequence equal to `val` at `idx` and `seq(k)` elsewhere."""
    tag = _sort_tag(carrier)
    kk = Var(f"_sk_{tag}", Nat)
    return Lam(kk, _ite_sort(carrier, M.eqb(kk, idx), val, _app(seq, kk)))


def seq_swap(carrier: Sort, seq: Term, i0: Term, j0: Term) -> Term:
    """Sequence obtained by swapping entries `i0` and `j0`."""
    tag = _sort_tag(carrier)
    kk = Var(f"_swk_{tag}", Nat)
    return Lam(
        kk,
        _ite_sort(
            carrier,
            M.eqb(kk, i0),
            _app(seq, j0),
            _ite_sort(carrier, M.eqb(kk, j0), _app(seq, i0), _app(seq, kk)),
        ),
    )


def seq_concat(carrier: Sort, k_t: Term, u_t: Term, w_t: Term) -> Term:
    """Concatenation `u[0..k-1]` followed by `w[0..]`."""
    tag = _sort_tag(carrier)
    kk = Var(f"_cck_{tag}", Nat)
    return Lam(
        kk, _ite_sort(carrier, P._le_b(N.succ(kk), k_t), _app(u_t, kk), _app(w_t, M.sub(kk, k_t)))
    )


def _ite_eq(
    ctx: ProofContext, carrier: Sort, k_t: Term, idx: Term, val: Term, other: Term, heq: Fact
) -> Fact:
    tag = _sort_tag(carrier)
    heqb = ctx.mp(_spec(ctx, M.eqb_of_eq, k_t, idx), heq)
    _m, _ih = Var(f"_im_{tag}", Nat), Var(f"_iih_{tag}", carrier)
    return ctx.trans(
        ctx.congr(heqb, (Var("_x", Nat), _ite_sort(carrier, Var("_x", Nat), val, other))),
        _spec(ctx, _nat_rec_succ, other, Lam([_m, _ih], val), N.zero, sorts={"R": carrier}),
    )


def _ite_ne(
    ctx: ProofContext, carrier: Sort, k_t: Term, idx: Term, val: Term, other: Term, hne: Fact
) -> Fact:
    tag = _sort_tag(carrier)
    heqb = ctx.mp(_spec(ctx, M.eqb_of_ne, k_t, idx), hne)
    _m, _ih = Var(f"_im_{tag}", Nat), Var(f"_iih_{tag}", carrier)
    return ctx.trans(
        ctx.congr(heqb, (Var("_x", Nat), _ite_sort(carrier, Var("_x", Nat), val, other))),
        _spec(ctx, _nat_rec_zero, other, Lam([_m, _ih], val), sorts={"R": carrier}),
    )


@linalg.theorem
def lin_comb_congr() -> Prop:
    """`lin_comb` depends only on `c(i)` and `b(i)` for `i < n`."""
    return ForAll(
        [v_add, v_zero, v_smul, n, c_seq, c2_seq, b_seq, b2_seq],
        ForAll(
            i,
            NO.lt(i, n)
            >> And(Eq(_app(c_seq, i), _app(c2_seq, i)), Eq(_app(b_seq, i), _app(b2_seq, i))),
        )
        >> Eq(
            lin_comb(v_add, v_zero, v_smul, n, c_seq, b_seq),
            lin_comb(v_add, v_zero, v_smul, n, c2_seq, b2_seq),
        ),
    )


@linalg.proof(lin_comb_congr)
def _prove_lin_comb_congr(ctx: ProofContext) -> None:
    va, vz, vs, n0, c1, c2, b1, b2 = [ctx.intro() for _ in range(8)]
    hall = ctx.intro()
    f1 = Lam(Var("_ci", Nat), _app2(vs, _app(c1, Var("_ci", Nat)), _app(b1, Var("_ci", Nat))))
    f2 = Lam(Var("_ci", Nat), _app2(vs, _app(c2, Var("_ci", Nat)), _app(b2, Var("_ci", Nat))))
    ctx.apply(_spec(ctx, bigop_congr, va, vz, f1, f2, range_list(n0), sorts={"A": Nat, "B": V}))
    i0 = ctx.intro()
    hi_mem = ctx.intro()
    hi_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, n0, i0)), hi_mem)
    hp = ctx.mp(ctx.spec(hall, i0), hi_lt)
    ctx.rewrite(ctx.and_left(hp))
    ctx.rewrite(ctx.and_right(hp))
    ctx.rfl()


@linalg.theorem
def lin_comb_concat() -> Prop:
    """`lin_comb(k + m, c, seq_concat(k, u, w)) = lin_comb(k, c, u) + lin_comb(m, λt. c(k + t), w)`."""
    return R.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul],
            is_module(*_rops(R), v_add, v_zero, v_neg, v_smul)
            >> ForAll(
                [k, m, c_seq, u_seq, w_seq],
                Eq(
                    lin_comb(
                        v_add, v_zero, v_smul, N.add(k, m), c_seq, seq_concat(V, k, u_seq, w_seq)
                    ),
                    _app2(
                        v_add,
                        lin_comb(v_add, v_zero, v_smul, k, c_seq, u_seq),
                        lin_comb(v_add, v_zero, v_smul, m, Lam(t, _app(c_seq, N.add(k, t))), w_seq),
                    ),
                ),
            ),
        )
    )


@linalg.proof(lin_comb_concat)
def _prove_lin_comb_concat(ctx: ProofContext) -> None:
    _s = CommRing(A, *[ctx.intro() for _ in range(5)])
    ctx.intro()
    va, vz, _vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hm = ctx.intro()
    _, hcg, *_ = _mod_parts(ctx, hm)
    hcm = _cg_cm(ctx, hcg)
    k0, m0, c0, u0, w0 = [ctx.intro() for _ in range(5)]
    cc = seq_concat(V, k0, u0, w0)
    f_all = Lam(Var("_ci", Nat), _app2(vs, _app(c0, Var("_ci", Nat)), _app(cc, Var("_ci", Nat))))
    ctx.rewrite(
        ctx.spec(ctx.mp(_spec(ctx, P.bigop_range_add, va, vz, sorts={"A": V}), hcm), k0, m0, f_all)
    )
    h1 = ctx.have(Eq(lin_comb(va, vz, vs, k0, c0, cc), lin_comb(va, vz, vs, k0, c0, u0)))
    with ctx.focus():
        ctx.apply(
            _spec(ctx, lin_comb_congr, va, vz, vs, k0, c0, c0, cc, u0, sorts={"A": A, "V": V})
        )
        i0 = ctx.intro()
        hi_lt = ctx.intro()  # S(i0) ≤ k0
        ctx.split()
        with ctx.focus():
            ctx.rfl()
        with ctx.focus():
            ctx.exact(
                ctx.mp(
                    _spec(
                        ctx,
                        P.ite_nat_le_true,
                        N.succ(i0),
                        k0,
                        _app(u0, i0),
                        _app(w0, M.sub(i0, k0)),
                        sorts={"A": V},
                    ),
                    hi_lt,
                )
            )
    h2 = ctx.have(
        Eq(
            bigop[Nat, V](va, vz, Lam(t, _app(f_all, N.add(k0, t))), range_list(m0)),
            lin_comb(va, vz, vs, m0, Lam(t, _app(c0, N.add(k0, t))), w0),
        )
    )
    with ctx.focus():
        ctx.apply(
            _spec(
                ctx,
                bigop_congr,
                va,
                vz,
                Lam(t, _app(f_all, N.add(k0, t))),
                Lam(
                    Var("_ci", Nat),
                    _app2(vs, _app(c0, N.add(k0, Var("_ci", Nat))), _app(w0, Var("_ci", Nat))),
                ),
                range_list(m0),
                sorts={"A": Nat, "B": V},
            )
        )
        t0 = ctx.intro()
        ctx.intro()
        # k0 < S(k0 + t0)
        hk_lt = ctx.have(NO.lt(k0, N.succ(N.add(k0, t0))))
        with ctx.focus():
            ctx.exists(t0)
            ctx.ring()
        ctx.rewrite(
            ctx.mp(
                _spec(
                    ctx,
                    P.ite_nat_le_false,
                    N.succ(N.add(k0, t0)),
                    k0,
                    _app(u0, N.add(k0, t0)),
                    _app(w0, M.sub(N.add(k0, t0), k0)),
                    sorts={"A": V},
                ),
                hk_lt,
            )
        )
        ctx.rewrite(_spec(ctx, M.add_sub_cancel_left, t0, k0))
        ctx.rfl()
    ctx.rewrite(h1)
    ctx.rewrite(h2)
    ctx.rfl()


@linalg.theorem
def lin_comb_extract() -> Prop:
    """For `j < n`, `lin_comb(n, c, b) = c(j)·b(j) + lin_comb(n, seq_set(c, j, 0), b)`."""
    return R.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul],
            is_module(*_rops(R), v_add, v_zero, v_neg, v_smul)
            >> ForAll(
                [n, j, c_seq, b_seq],
                NO.lt(j, n)
                >> Eq(
                    lin_comb(v_add, v_zero, v_smul, n, c_seq, b_seq),
                    _app2(
                        v_add,
                        _app2(v_smul, _app(c_seq, j), _app(b_seq, j)),
                        lin_comb(v_add, v_zero, v_smul, n, seq_set(A, c_seq, j, R.zero), b_seq),
                    ),
                ),
            ),
        )
    )


@linalg.proof(lin_comb_extract)
def _prove_lin_comb_extract(ctx: ProofContext) -> None:
    s = CommRing(A, *[ctx.intro() for _ in range(5)])
    hr = ctx.intro()
    va, vz, vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hm = ctx.intro()
    hring, hcg, *_ = _mod_parts(ctx, hm)
    hcm = _cg_cm(ctx, hcg)
    n0, j0, c0, b0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hj_lt = ctx.intro()
    c_single = seq_set(A, Lam(i, s.zero), j0, _app(c0, j0))
    c_rest = seq_set(A, c0, j0, s.zero)
    # c0(i) = c_single(i) + c_rest(i) for all i
    h1 = ctx.have(
        Eq(
            lin_comb(va, vz, vs, n0, c0, b0),
            lin_comb(va, vz, vs, n0, Lam(i, s.add(_app(c_single, i), _app(c_rest, i))), b0),
        )
    )
    with ctx.focus():
        ctx.apply(
            _spec(
                ctx,
                lin_comb_congr,
                va,
                vz,
                vs,
                n0,
                c0,
                Lam(i, s.add(_app(c_single, i), _app(c_rest, i))),
                b0,
                b0,
                sorts={"A": A, "V": V},
            )
        )
        i0 = ctx.intro()
        ctx.intro()
        ctx.split()
        with ctx.focus():
            heq, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(i0, j0)}))
            with ctx.focus():
                ctx.rewrite(_ite_eq(ctx, A, i0, j0, _app(c0, j0), s.zero, heq))
                ctx.rewrite(_ite_eq(ctx, A, i0, j0, s.zero, _app(c0, i0), heq))
                ctx.rewrite(heq)
                ctx.ring(using=hring)
            with ctx.focus():
                ctx.rewrite(_ite_ne(ctx, A, i0, j0, _app(c0, j0), s.zero, hne))
                ctx.rewrite(_ite_ne(ctx, A, i0, j0, s.zero, _app(c0, i0), hne))
                ctx.ring(using=hring)
        with ctx.focus():
            ctx.rfl()
    h2 = ctx.spec(
        ctx.mp(ctx.spec(_use_ring(ctx, s, lin_comb_add, hr, {"A": A, "V": V}), va, vz, vn, vs), hm),
        n0,
        c_single,
        c_rest,
        b0,
    )
    # lin_comb(n0, c_single, b0) = c0(j0) · b0(j0) via bigop_range_single
    f_single = Lam(
        Var("_ci", Nat), _app2(vs, _app(c_single, Var("_ci", Nat)), _app(b0, Var("_ci", Nat)))
    )
    h3 = ctx.have(Eq(lin_comb(va, vz, vs, n0, c_single, b0), _app2(vs, _app(c0, j0), _app(b0, j0))))
    with ctx.focus():
        hs = ctx.have(Eq(bigop[Nat, V](va, vz, f_single, range_list(n0)), _app(f_single, j0)))
        with ctx.focus():
            ctx.apply(
                ctx.mp(
                    ctx.spec(
                        ctx.mp(_spec(ctx, PF.bigop_range_single, va, vz, sorts={"A": V}), hcm),
                        j0,
                        n0,
                        f_single,
                    ),
                    hj_lt,
                )
            )
            i0 = ctx.intro()
            ctx.intro()
            hi_ne = ctx.intro()
            ctx.rewrite(_ite_ne(ctx, A, i0, j0, _app(c0, j0), s.zero, hi_ne))
            ctx.exact(
                ctx.spec(
                    ctx.mp(
                        ctx.spec(
                            _use_ring(ctx, s, smul_zero_scalar, hr, {"A": A, "V": V}),
                            va,
                            vz,
                            vn,
                            vs,
                        ),
                        hm,
                    ),
                    _app(b0, i0),
                )
            )
        ctx.rewrite(hs)
        ctx.rewrite(_ite_eq(ctx, A, j0, j0, _app(c0, j0), s.zero, ctx.refl(j0)))
        ctx.rfl()
    ctx.exact(
        chain(
            ctx,
            h1,
            h2,
            ctx.congr(
                h3, (Var("_v", V), _app2(va, Var("_v", V), lin_comb(va, vz, vs, n0, c_rest, b0)))
            ),
        )
    )


@linalg.theorem
def in_span_exchange() -> Prop:
    """Exchange step over a field: if `j < n`, `v = lin_comb(n, c, b)`, and `c(j) ≠ 0`,
    then every vector in `span(n, b)` lies in `span(n, seq_set(b, j, v))`."""
    return F.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul],
            is_vector_space(*_fops(F), v_add, v_zero, v_neg, v_smul)
            >> ForAll(
                [n, j, c_seq, b_seq, v_x],
                NO.lt(j, n)
                >> (
                    Eq(v_x, lin_comb(v_add, v_zero, v_smul, n, c_seq, b_seq))
                    >> (
                        _ne(_app(c_seq, j), F.zero)
                        >> ForAll(
                            v1,
                            in_span(A, v_add, v_zero, v_smul, n, b_seq, v1)
                            >> in_span(A, v_add, v_zero, v_smul, n, seq_set(V, b_seq, j, v_x), v1),
                        )
                    )
                ),
            ),
        )
    )


@linalg.proof(in_span_exchange)
def _prove_in_span_exchange(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    hr = ctx.and_left(hf)
    s = CommRing(A, fl.add, fl.mul, fl.zero, fl.one, fl.neg)
    hinv = ctx.and_right(ctx.and_right(hf))
    va, vz, vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hvs = ctx.intro()
    hm = ctx.and_right(hvs)
    _hring, hcg, hva, hra, hmul, hone = _mod_parts(ctx, hm)
    hmon = ctx.and_left(_cg_cm(ctx, hcg))
    hassoc, _hlid, hrid = (
        ctx.and_left(ctx.and_left(hmon)),
        ctx.and_right(ctx.and_left(hmon)),
        ctx.and_right(hmon),
    )
    ctx.and_right(hcg)
    ctx.and_right(ctx.and_left(hcg))
    n0, j0, c0, b0, vx = [ctx.intro() for _ in range(5)]
    hj_lt, hvx, hcj_ne = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.intro()
    hv1_span = ctx.intro()
    d0, hd0 = ctx.obtain(hv1_span)

    b_new = seq_set(V, b0, j0, vx)
    c_rest = seq_set(A, c0, j0, fl.zero)
    d_rest = seq_set(A, d0, j0, fl.zero)

    # First express b0(j0) in terms of b_new:
    # vx = c0(j0)·b0(j0) + lin_comb(n0, c_rest, b0)
    # → b0(j0) = c0(j0)⁻¹ · vx + lin_comb(n0, λi. -(c0(j0)⁻¹ · c_rest(i)), b_new)
    hext_v = ctx.mp(
        ctx.spec(
            ctx.mp(
                ctx.spec(_use_ring(ctx, s, lin_comb_extract, hr, {"A": A, "V": V}), va, vz, vn, vs),
                hm,
            ),
            n0,
            j0,
            c0,
            b0,
        ),
        hj_lt,
    )
    hrest_v = ctx.have(
        Eq(lin_comb(va, vz, vs, n0, c_rest, b0), lin_comb(va, vz, vs, n0, c_rest, b_new))
    )
    with ctx.focus():
        f_old = Lam(
            Var("_ci", Nat), _app2(vs, _app(c_rest, Var("_ci", Nat)), _app(b0, Var("_ci", Nat)))
        )
        f_new = Lam(
            Var("_ci", Nat), _app2(vs, _app(c_rest, Var("_ci", Nat)), _app(b_new, Var("_ci", Nat)))
        )
        ctx.apply(
            _spec(ctx, bigop_congr, va, vz, f_old, f_new, range_list(n0), sorts={"A": Nat, "B": V})
        )
        i0 = ctx.intro()
        ctx.intro()
        heq, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(i0, j0)}))
        with ctx.focus():
            ctx.rewrite(_ite_eq(ctx, A, i0, j0, fl.zero, _app(c0, i0), heq))
            hz1 = ctx.spec(
                ctx.mp(
                    ctx.spec(
                        _use_ring(ctx, s, smul_zero_scalar, hr, {"A": A, "V": V}), va, vz, vn, vs
                    ),
                    hm,
                ),
                _app(b0, i0),
            )
            hz2 = ctx.spec(
                ctx.mp(
                    ctx.spec(
                        _use_ring(ctx, s, smul_zero_scalar, hr, {"A": A, "V": V}), va, vz, vn, vs
                    ),
                    hm,
                ),
                _app(b_new, i0),
            )
            ctx.exact(ctx.trans(hz1, ctx.symm(hz2)))
        with ctx.focus():
            ctx.rewrite(_ite_ne(ctx, V, i0, j0, vx, _app(b0, i0), hne))
            ctx.rfl()

    cinv = fl.inv(_app(c0, j0))
    c_bj = seq_set(A, Lam(i, fl.neg(fl.mul(cinv, _app(c_rest, i)))), j0, cinv)
    hbj_eq = ctx.have(Eq(_app(b0, j0), lin_comb(va, vz, vs, n0, c_bj, b_new)))
    with ctx.focus():
        hext_bj = ctx.mp(
            ctx.spec(
                ctx.mp(
                    ctx.spec(
                        _use_ring(ctx, s, lin_comb_extract, hr, {"A": A, "V": V}), va, vz, vn, vs
                    ),
                    hm,
                ),
                n0,
                j0,
                c_bj,
                b_new,
            ),
            hj_lt,
        )
        hcbj_rest = ctx.have(
            Eq(
                lin_comb(va, vz, vs, n0, seq_set(A, c_bj, j0, fl.zero), b_new),
                _app2(vs, fl.neg(cinv), lin_comb(va, vz, vs, n0, c_rest, b_new)),
            )
        )
        with ctx.focus():
            ctx.rewrite(
                ctx.spec(
                    ctx.mp(
                        ctx.spec(
                            _use_ring(ctx, s, lin_comb_smul, hr, {"A": A, "V": V}), va, vz, vn, vs
                        ),
                        hm,
                    ),
                    n0,
                    fl.neg(cinv),
                    c_rest,
                    b_new,
                )
            )
            ctx.apply(
                _spec(
                    ctx,
                    lin_comb_congr,
                    va,
                    vz,
                    vs,
                    n0,
                    seq_set(A, c_bj, j0, fl.zero),
                    Lam(i, fl.mul(fl.neg(cinv), _app(c_rest, i))),
                    b_new,
                    b_new,
                    sorts={"A": A, "V": V},
                )
            )
            i0 = ctx.intro()
            ctx.intro()
            ctx.split()
            with ctx.focus():
                heq, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(i0, j0)}))
                with ctx.focus():
                    ctx.rewrite(_ite_eq(ctx, A, i0, j0, fl.zero, _app(c_bj, i0), heq))
                    ctx.rewrite(_ite_eq(ctx, A, i0, j0, fl.zero, _app(c0, i0), heq))
                    ctx.ring(using=hr)
                with ctx.focus():
                    ctx.rewrite(_ite_ne(ctx, A, i0, j0, fl.zero, _app(c_bj, i0), hne))
                    ctx.rewrite(
                        _ite_ne(ctx, A, i0, j0, cinv, fl.neg(fl.mul(cinv, _app(c_rest, i0))), hne)
                    )
                    ctx.ring(using=hr)
            with ctx.focus():
                ctx.rfl()
        rest_v = lin_comb(va, vz, vs, n0, c_rest, b_new)
        hvx_exp = ctx.trans(
            ctx.trans(hvx, hext_v),
            ctx.congr(
                hrest_v,
                (Var("_v", V), _app2(va, _app2(vs, _app(c0, j0), _app(b0, j0)), Var("_v", V))),
            ),
        )
        hc_bj_j0 = _ite_eq(
            ctx, A, j0, j0, cinv, fl.neg(fl.mul(cinv, _app(c_rest, j0))), ctx.refl(j0)
        )
        hb_new_j0 = _ite_eq(ctx, V, j0, j0, vx, _app(b0, j0), ctx.refl(j0))
        hcinv_mul = ctx.trans(
            ctx.ring_eq(fl.mul(cinv, _app(c0, j0)), fl.mul(_app(c0, j0), cinv), using=hr),
            ctx.mp(ctx.spec(hinv, _app(c0, j0)), hcj_ne),
        )
        ctx.exact(
            ctx.symm(
                chain(
                    ctx,
                    hext_bj,
                    ctx.congr(
                        hc_bj_j0,
                        (
                            Var("_r", A),
                            _app2(
                                va,
                                _app2(vs, Var("_r", A), _app(b_new, j0)),
                                lin_comb(va, vz, vs, n0, seq_set(A, c_bj, j0, fl.zero), b_new),
                            ),
                        ),
                    ),
                    ctx.congr(
                        hb_new_j0,
                        (
                            Var("_v", V),
                            _app2(
                                va,
                                _app2(vs, cinv, Var("_v", V)),
                                lin_comb(va, vz, vs, n0, seq_set(A, c_bj, j0, fl.zero), b_new),
                            ),
                        ),
                    ),
                    ctx.congr(
                        hcbj_rest, (Var("_v", V), _app2(va, _app2(vs, cinv, vx), Var("_v", V)))
                    ),
                    ctx.congr(
                        hvx_exp,
                        (
                            Var("_v", V),
                            _app2(
                                va, _app2(vs, cinv, Var("_v", V)), _app2(vs, fl.neg(cinv), rest_v)
                            ),
                        ),
                    ),
                    ctx.congr(
                        ctx.spec(hva, cinv, _app2(vs, _app(c0, j0), _app(b0, j0)), rest_v),
                        (Var("_v", V), _app2(va, Var("_v", V), _app2(vs, fl.neg(cinv), rest_v))),
                    ),
                    ctx.spec(
                        hassoc,
                        _app2(vs, cinv, _app2(vs, _app(c0, j0), _app(b0, j0))),
                        _app2(vs, cinv, rest_v),
                        _app2(vs, fl.neg(cinv), rest_v),
                    ),
                    ctx.congr(
                        chain(
                            ctx,
                            ctx.symm(ctx.spec(hra, cinv, fl.neg(cinv), rest_v)),
                            ctx.congr(
                                ctx.ring_eq(fl.add(cinv, fl.neg(cinv)), fl.zero, using=hr),
                                (Var("_r", A), _app2(vs, Var("_r", A), rest_v)),
                            ),
                            ctx.spec(
                                ctx.mp(
                                    ctx.spec(
                                        _use_ring(ctx, s, smul_zero_scalar, hr, {"A": A, "V": V}),
                                        va,
                                        vz,
                                        vn,
                                        vs,
                                    ),
                                    hm,
                                ),
                                rest_v,
                            ),
                        ),
                        (
                            Var("_v", V),
                            _app2(
                                va,
                                _app2(vs, cinv, _app2(vs, _app(c0, j0), _app(b0, j0))),
                                Var("_v", V),
                            ),
                        ),
                    ),
                    ctx.spec(hrid, _app2(vs, cinv, _app2(vs, _app(c0, j0), _app(b0, j0)))),
                    ctx.symm(ctx.spec(hmul, cinv, _app(c0, j0), _app(b0, j0))),
                    ctx.congr(hcinv_mul, (Var("_r", A), _app2(vs, Var("_r", A), _app(b0, j0)))),
                    ctx.spec(hone, _app(b0, j0)),
                )
            )
        )

    hext_d = ctx.mp(
        ctx.spec(
            ctx.mp(
                ctx.spec(_use_ring(ctx, s, lin_comb_extract, hr, {"A": A, "V": V}), va, vz, vn, vs),
                hm,
            ),
            n0,
            j0,
            d0,
            b0,
        ),
        hj_lt,
    )
    hrest_d = ctx.have(
        Eq(lin_comb(va, vz, vs, n0, d_rest, b0), lin_comb(va, vz, vs, n0, d_rest, b_new))
    )
    with ctx.focus():
        f_old = Lam(
            Var("_ci", Nat), _app2(vs, _app(d_rest, Var("_ci", Nat)), _app(b0, Var("_ci", Nat)))
        )
        f_new = Lam(
            Var("_ci", Nat), _app2(vs, _app(d_rest, Var("_ci", Nat)), _app(b_new, Var("_ci", Nat)))
        )
        ctx.apply(
            _spec(ctx, bigop_congr, va, vz, f_old, f_new, range_list(n0), sorts={"A": Nat, "B": V})
        )
        i0 = ctx.intro()
        ctx.intro()
        heq, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(i0, j0)}))
        with ctx.focus():
            ctx.rewrite(_ite_eq(ctx, A, i0, j0, fl.zero, _app(d0, i0), heq))
            hz1 = ctx.spec(
                ctx.mp(
                    ctx.spec(
                        _use_ring(ctx, s, smul_zero_scalar, hr, {"A": A, "V": V}), va, vz, vn, vs
                    ),
                    hm,
                ),
                _app(b0, i0),
            )
            hz2 = ctx.spec(
                ctx.mp(
                    ctx.spec(
                        _use_ring(ctx, s, smul_zero_scalar, hr, {"A": A, "V": V}), va, vz, vn, vs
                    ),
                    hm,
                ),
                _app(b_new, i0),
            )
            ctx.exact(ctx.trans(hz1, ctx.symm(hz2)))
        with ctx.focus():
            ctx.rewrite(_ite_ne(ctx, V, i0, j0, vx, _app(b0, i0), hne))
            ctx.rfl()

    c_final = Lam(i, fl.add(fl.mul(_app(d0, j0), _app(c_bj, i)), _app(d_rest, i)))
    ctx.exists(c_final)
    ctx.exact(
        chain(
            ctx,
            hd0,
            hext_d,
            ctx.congr(
                hbj_eq,
                (
                    Var("_v", V),
                    _app2(
                        va,
                        _app2(vs, _app(d0, j0), Var("_v", V)),
                        lin_comb(va, vz, vs, n0, d_rest, b0),
                    ),
                ),
            ),
            ctx.congr(
                hrest_d,
                (
                    Var("_v", V),
                    _app2(
                        va,
                        _app2(vs, _app(d0, j0), lin_comb(va, vz, vs, n0, c_bj, b_new)),
                        Var("_v", V),
                    ),
                ),
            ),
            ctx.congr(
                ctx.spec(
                    ctx.mp(
                        ctx.spec(
                            _use_ring(ctx, s, lin_comb_smul, hr, {"A": A, "V": V}), va, vz, vn, vs
                        ),
                        hm,
                    ),
                    n0,
                    _app(d0, j0),
                    c_bj,
                    b_new,
                ),
                (Var("_v", V), _app2(va, Var("_v", V), lin_comb(va, vz, vs, n0, d_rest, b_new))),
            ),
            ctx.symm(
                ctx.spec(
                    ctx.mp(
                        ctx.spec(
                            _use_ring(ctx, s, lin_comb_add, hr, {"A": A, "V": V}), va, vz, vn, vs
                        ),
                        hm,
                    ),
                    n0,
                    Lam(i, fl.mul(_app(d0, j0), _app(c_bj, i))),
                    d_rest,
                    b_new,
                )
            ),
        )
    )


@linalg.theorem
def in_span_swap() -> Prop:
    """Swapping two indices `i < n` and `j < n` in `b` preserves `in_span`."""
    return R.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul],
            is_module(*_rops(R), v_add, v_zero, v_neg, v_smul)
            >> ForAll(
                [n, i, j, b_seq, v1],
                NO.lt(i, n)
                >> (
                    NO.lt(j, n)
                    >> (
                        in_span(A, v_add, v_zero, v_smul, n, b_seq, v1)
                        >> in_span(A, v_add, v_zero, v_smul, n, seq_swap(V, b_seq, i, j), v1)
                    )
                ),
            ),
        )
    )


@linalg.proof(in_span_swap)
def _prove_in_span_swap(ctx: ProofContext) -> None:
    s = CommRing(A, *[ctx.intro() for _ in range(5)])
    hr = ctx.intro()
    va, vz, vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hm = ctx.intro()
    _, hcg, *_ = _mod_parts(ctx, hm)
    hmon = ctx.and_left(_cg_cm(ctx, hcg))
    hassoc = ctx.and_left(ctx.and_left(hmon))
    hcomm = ctx.and_right(hcg)
    n0, i0, j0, b0, _v1_0 = [ctx.intro() for _ in range(5)]
    hi_lt, hj_lt, hv1 = ctx.intro(), ctx.intro(), ctx.intro()
    c0, hc0 = ctx.obtain(hv1)
    c_sw = seq_swap(A, c0, i0, j0)
    b_sw = seq_swap(V, b0, i0, j0)
    ctx.exists(c_sw)
    heq_ij, hne_ij = ctx.cases(ctx.thm(em, {EM_P: Eq(i0, j0)}))
    with ctx.focus():
        ctx.rewrite(hc0)
        ctx.apply(
            _spec(ctx, lin_comb_congr, va, vz, vs, n0, c0, c_sw, b0, b_sw, sorts={"A": A, "V": V})
        )
        k0 = ctx.intro()
        ctx.intro()
        hk_eq, hk_ne = ctx.cases(ctx.thm(em, {EM_P: Eq(k0, i0)}))
        with ctx.focus():
            ctx.split()
            with ctx.focus():
                ctx.rewrite(
                    _ite_eq(
                        ctx,
                        A,
                        k0,
                        i0,
                        _app(c0, j0),
                        _ite_sort(A, M.eqb(k0, j0), _app(c0, i0), _app(c0, k0)),
                        hk_eq,
                    )
                )
                ctx.rewrite(hk_eq)
                ctx.rewrite(heq_ij)
                ctx.rfl()
            with ctx.focus():
                ctx.rewrite(
                    _ite_eq(
                        ctx,
                        V,
                        k0,
                        i0,
                        _app(b0, j0),
                        _ite_sort(V, M.eqb(k0, j0), _app(b0, i0), _app(b0, k0)),
                        hk_eq,
                    )
                )
                ctx.rewrite(hk_eq)
                ctx.rewrite(heq_ij)
                ctx.rfl()
        with ctx.focus():
            hk_nej = ctx.have(_ne(k0, j0))
            with ctx.focus():
                h = ctx.intro()
                ctx.exact(ctx.mp(hk_ne, ctx.trans(h, ctx.symm(heq_ij))))
            ctx.split()
            with ctx.focus():
                ctx.rewrite(
                    _ite_ne(
                        ctx,
                        A,
                        k0,
                        i0,
                        _app(c0, j0),
                        _ite_sort(A, M.eqb(k0, j0), _app(c0, i0), _app(c0, k0)),
                        hk_ne,
                    )
                )
                ctx.rewrite(_ite_ne(ctx, A, k0, j0, _app(c0, i0), _app(c0, k0), hk_nej))
                ctx.rfl()
            with ctx.focus():
                ctx.rewrite(
                    _ite_ne(
                        ctx,
                        V,
                        k0,
                        i0,
                        _app(b0, j0),
                        _ite_sort(V, M.eqb(k0, j0), _app(b0, i0), _app(b0, k0)),
                        hk_ne,
                    )
                )
                ctx.rewrite(_ite_ne(ctx, V, k0, j0, _app(b0, i0), _app(b0, k0), hk_nej))
                ctx.rfl()
    with ctx.focus():
        hne_ji = ctx.have(_ne(j0, i0))
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(ctx.mp(hne_ij, ctx.symm(h)))
        c1 = seq_set(A, c0, i0, s.zero)
        c2 = seq_set(A, c1, j0, s.zero)
        cs1 = seq_set(A, c_sw, i0, s.zero)
        cs2 = seq_set(A, cs1, j0, s.zero)
        hl1 = ctx.mp(
            ctx.spec(
                ctx.mp(
                    ctx.spec(
                        _use_ring(ctx, s, lin_comb_extract, hr, {"A": A, "V": V}), va, vz, vn, vs
                    ),
                    hm,
                ),
                n0,
                i0,
                c0,
                b0,
            ),
            hi_lt,
        )
        hl2 = ctx.mp(
            ctx.spec(
                ctx.mp(
                    ctx.spec(
                        _use_ring(ctx, s, lin_comb_extract, hr, {"A": A, "V": V}), va, vz, vn, vs
                    ),
                    hm,
                ),
                n0,
                j0,
                c1,
                b0,
            ),
            hj_lt,
        )
        hr1 = ctx.mp(
            ctx.spec(
                ctx.mp(
                    ctx.spec(
                        _use_ring(ctx, s, lin_comb_extract, hr, {"A": A, "V": V}), va, vz, vn, vs
                    ),
                    hm,
                ),
                n0,
                i0,
                c_sw,
                b_sw,
            ),
            hi_lt,
        )
        hr2 = ctx.mp(
            ctx.spec(
                ctx.mp(
                    ctx.spec(
                        _use_ring(ctx, s, lin_comb_extract, hr, {"A": A, "V": V}), va, vz, vn, vs
                    ),
                    hm,
                ),
                n0,
                j0,
                cs1,
                b_sw,
            ),
            hj_lt,
        )
        hrem = ctx.have(Eq(lin_comb(va, vz, vs, n0, c2, b0), lin_comb(va, vz, vs, n0, cs2, b_sw)))
        with ctx.focus():
            f1 = Lam(
                Var("_ci", Nat), _app2(vs, _app(c2, Var("_ci", Nat)), _app(b0, Var("_ci", Nat)))
            )
            f2 = Lam(
                Var("_ci", Nat), _app2(vs, _app(cs2, Var("_ci", Nat)), _app(b_sw, Var("_ci", Nat)))
            )
            ctx.apply(
                _spec(ctx, bigop_congr, va, vz, f1, f2, range_list(n0), sorts={"A": Nat, "B": V})
            )
            k0 = ctx.intro()
            ctx.intro()
            hkj, hknj = ctx.cases(ctx.thm(em, {EM_P: Eq(k0, j0)}))
            with ctx.focus():
                ctx.rewrite(_ite_eq(ctx, A, k0, j0, s.zero, _app(c1, k0), hkj))
                ctx.rewrite(_ite_eq(ctx, A, k0, j0, s.zero, _app(cs1, k0), hkj))
                hz1 = ctx.spec(
                    ctx.mp(
                        ctx.spec(
                            _use_ring(ctx, s, smul_zero_scalar, hr, {"A": A, "V": V}),
                            va,
                            vz,
                            vn,
                            vs,
                        ),
                        hm,
                    ),
                    _app(b0, k0),
                )
                hz2 = ctx.spec(
                    ctx.mp(
                        ctx.spec(
                            _use_ring(ctx, s, smul_zero_scalar, hr, {"A": A, "V": V}),
                            va,
                            vz,
                            vn,
                            vs,
                        ),
                        hm,
                    ),
                    _app(b_sw, k0),
                )
                ctx.exact(ctx.trans(hz1, ctx.symm(hz2)))
            with ctx.focus():
                hki, hkni = ctx.cases(ctx.thm(em, {EM_P: Eq(k0, i0)}))
                with ctx.focus():
                    ctx.rewrite(_ite_ne(ctx, A, k0, j0, s.zero, _app(c1, k0), hknj))
                    ctx.rewrite(_ite_ne(ctx, A, k0, j0, s.zero, _app(cs1, k0), hknj))
                    ctx.rewrite(_ite_eq(ctx, A, k0, i0, s.zero, _app(c0, k0), hki))
                    ctx.rewrite(_ite_eq(ctx, A, k0, i0, s.zero, _app(c_sw, k0), hki))
                    hz1 = ctx.spec(
                        ctx.mp(
                            ctx.spec(
                                _use_ring(ctx, s, smul_zero_scalar, hr, {"A": A, "V": V}),
                                va,
                                vz,
                                vn,
                                vs,
                            ),
                            hm,
                        ),
                        _app(b0, k0),
                    )
                    hz2 = ctx.spec(
                        ctx.mp(
                            ctx.spec(
                                _use_ring(ctx, s, smul_zero_scalar, hr, {"A": A, "V": V}),
                                va,
                                vz,
                                vn,
                                vs,
                            ),
                            hm,
                        ),
                        _app(b_sw, k0),
                    )
                    ctx.exact(ctx.trans(hz1, ctx.symm(hz2)))
                with ctx.focus():
                    ctx.rewrite(_ite_ne(ctx, A, k0, j0, s.zero, _app(c1, k0), hknj))
                    ctx.rewrite(_ite_ne(ctx, A, k0, j0, s.zero, _app(cs1, k0), hknj))
                    ctx.rewrite(_ite_ne(ctx, A, k0, i0, s.zero, _app(c0, k0), hkni))
                    ctx.rewrite(_ite_ne(ctx, A, k0, i0, s.zero, _app(c_sw, k0), hkni))
                    ctx.rewrite(
                        _ite_ne(
                            ctx,
                            A,
                            k0,
                            i0,
                            _app(c0, j0),
                            _ite_sort(A, M.eqb(k0, j0), _app(c0, i0), _app(c0, k0)),
                            hkni,
                        )
                    )
                    ctx.rewrite(_ite_ne(ctx, A, k0, j0, _app(c0, i0), _app(c0, k0), hknj))
                    ctx.rewrite(
                        _ite_ne(
                            ctx,
                            V,
                            k0,
                            i0,
                            _app(b0, j0),
                            _ite_sort(V, M.eqb(k0, j0), _app(b0, i0), _app(b0, k0)),
                            hkni,
                        )
                    )
                    ctx.rewrite(_ite_ne(ctx, V, k0, j0, _app(b0, i0), _app(b0, k0), hknj))
                    ctx.rfl()
        hc1_j = _ite_ne(ctx, A, j0, i0, s.zero, _app(c0, j0), hne_ji)
        hcsw_i = _ite_eq(
            ctx,
            A,
            i0,
            i0,
            _app(c0, j0),
            _ite_sort(A, M.eqb(i0, j0), _app(c0, i0), _app(c0, i0)),
            ctx.refl(i0),
        )
        hbsw_i = _ite_eq(
            ctx,
            V,
            i0,
            i0,
            _app(b0, j0),
            _ite_sort(V, M.eqb(i0, j0), _app(b0, i0), _app(b0, i0)),
            ctx.refl(i0),
        )
        hcs1_j = ctx.trans(
            _ite_ne(ctx, A, j0, i0, s.zero, _app(c_sw, j0), hne_ji),
            ctx.trans(
                _ite_ne(
                    ctx,
                    A,
                    j0,
                    i0,
                    _app(c0, j0),
                    _ite_sort(A, M.eqb(j0, j0), _app(c0, i0), _app(c0, j0)),
                    hne_ji,
                ),
                _ite_eq(ctx, A, j0, j0, _app(c0, i0), _app(c0, j0), ctx.refl(j0)),
            ),
        )
        hbsw_j = ctx.trans(
            _ite_ne(
                ctx,
                V,
                j0,
                i0,
                _app(b0, j0),
                _ite_sort(V, M.eqb(j0, j0), _app(b0, i0), _app(b0, j0)),
                hne_ji,
            ),
            _ite_eq(ctx, V, j0, j0, _app(b0, i0), _app(b0, j0), ctx.refl(j0)),
        )
        ti = _app2(vs, _app(c0, i0), _app(b0, i0))
        tj = _app2(vs, _app(c0, j0), _app(b0, j0))
        rem_l = lin_comb(va, vz, vs, n0, c2, b0)
        rem_r = lin_comb(va, vz, vs, n0, cs2, b_sw)
        hlhs = chain(
            ctx,
            hl1,
            ctx.congr(hl2, (Var("_v", V), _app2(va, ti, Var("_v", V)))),
            ctx.congr(
                hc1_j,
                (
                    Var("_r", A),
                    _app2(va, ti, _app2(va, _app2(vs, Var("_r", A), _app(b0, j0)), rem_l)),
                ),
            ),
        )
        hrhs = chain(
            ctx,
            hr1,
            ctx.congr(
                hr2,
                (Var("_v", V), _app2(va, _app2(vs, _app(c_sw, i0), _app(b_sw, i0)), Var("_v", V))),
            ),
            ctx.congr(
                hcsw_i,
                (
                    Var("_r", A),
                    _app2(
                        va,
                        _app2(vs, Var("_r", A), _app(b_sw, i0)),
                        _app2(va, _app2(vs, _app(cs1, j0), _app(b_sw, j0)), rem_r),
                    ),
                ),
            ),
            ctx.congr(
                hbsw_i,
                (
                    Var("_v", V),
                    _app2(
                        va,
                        _app2(vs, _app(c0, j0), Var("_v", V)),
                        _app2(va, _app2(vs, _app(cs1, j0), _app(b_sw, j0)), rem_r),
                    ),
                ),
            ),
            ctx.congr(
                hcs1_j,
                (
                    Var("_r", A),
                    _app2(va, tj, _app2(va, _app2(vs, Var("_r", A), _app(b_sw, j0)), rem_r)),
                ),
            ),
            ctx.congr(
                hbsw_j,
                (
                    Var("_v", V),
                    _app2(va, tj, _app2(va, _app2(vs, _app(c0, i0), Var("_v", V)), rem_r)),
                ),
            ),
        )
        ctx.exact(
            chain(
                ctx,
                hc0,
                hlhs,
                ctx.symm(ctx.spec(hassoc, ti, tj, rem_l)),
                ctx.congr(ctx.spec(hcomm, ti, tj), (Var("_v", V), _app2(va, Var("_v", V), rem_l))),
                ctx.spec(hassoc, tj, ti, rem_l),
                ctx.congr(hrem, (Var("_v", V), _app2(va, tj, _app2(va, ti, Var("_v", V))))),
                ctx.symm(hrhs),
            )
        )


@linalg.theorem
def exists_nonzero_tail() -> Prop:
    """Classical finite search: if `¬(∀j. k ≤ j < n → c(j) = 0)`, then `∃j. k ≤ j ∧ j < n ∧ c(j) ≠ 0`."""
    return ForAll(
        [n, k, r_v, c_seq],
        Not(ForAll(j, NO.le(k, j) >> (NO.lt(j, n) >> Eq(_app(c_seq, j), r_v))))
        >> Exists(j, And(And(NO.le(k, j), NO.lt(j, n)), _ne(_app(c_seq, j), r_v))),
    )


@linalg.proof(exists_nonzero_tail)
def _prove_exists_nonzero_tail(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        k0, z0, c0 = ctx.intro(), ctx.intro(), ctx.intro()
        hnot = ctx.intro()
        hall = ctx.have(ForAll(j, NO.le(k0, j) >> (NO.lt(j, N.zero) >> Eq(_app(c0, j), z0))))
        with ctx.focus():
            j0 = ctx.intro()
            ctx.intro()
            hlt = ctx.intro()
            ctx.exact(ctx.absurd(ctx.mp(_spec(ctx, NO.not_lt_zero, j0), hlt), Eq(_app(c0, j0), z0)))
        ctx.exact(
            ctx.absurd(
                ctx.mp(hnot, hall),
                Exists(j, And(And(NO.le(k0, j), NO.lt(j, N.zero)), _ne(_app(c0, j), z0))),
            )
        )
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        k0, z0, c0 = ctx.intro(), ctx.intro(), ctx.intro()
        hnot = ctx.intro()
        hkn_le, hkn_gt = ctx.cases(_spec(ctx, NO.le_total, k0, n0))
        with ctx.focus():
            heq, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(_app(c0, n0), z0)}))
            with ctx.focus():
                hnot_n0 = ctx.have(
                    Not(ForAll(j, NO.le(k0, j) >> (NO.lt(j, n0) >> Eq(_app(c0, j), z0))))
                )
                with ctx.focus():
                    hall_n0 = ctx.intro()
                    hall_sn0 = ctx.have(
                        ForAll(j, NO.le(k0, j) >> (NO.lt(j, N.succ(n0)) >> Eq(_app(c0, j), z0)))
                    )
                    with ctx.focus():
                        j0 = ctx.intro()
                        hkj, hjs = ctx.intro(), ctx.intro()
                        hj_le = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, j0, n0), hjs)
                        hj_lt, hj_eq = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, j0, n0), hj_le))
                        with ctx.focus():
                            ctx.exact(ctx.mp(ctx.mp(ctx.spec(hall_n0, j0), hkj), hj_lt))
                        with ctx.focus():
                            ctx.rewrite(hj_eq)
                            ctx.exact(heq)
                    ctx.exact(ctx.mp(hnot, hall_sn0))
                j0, hj_p = ctx.obtain(ctx.mp(ctx.spec(ih, k0, z0, c0), hnot_n0))
                ctx.exists(j0)
                ctx.split()
                with ctx.focus():
                    ctx.split()
                    with ctx.focus():
                        ctx.exact(ctx.and_left(ctx.and_left(hj_p)))
                    with ctx.focus():
                        ctx.exact(
                            ctx.mp(
                                ctx.mp(
                                    _spec(ctx, NO.lt_trans, j0, n0, N.succ(n0)),
                                    ctx.and_right(ctx.and_left(hj_p)),
                                ),
                                _spec(ctx, NO.lt_succ, n0),
                            )
                        )
                with ctx.focus():
                    ctx.exact(ctx.and_right(hj_p))
            with ctx.focus():
                ctx.exists(n0)
                ctx.exact(ctx.and_intro(ctx.and_intro(hkn_le, _spec(ctx, NO.lt_succ, n0)), hne))
        with ctx.focus():
            hlt_nk, heq_nk = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, n0, k0), hkn_gt))
            with ctx.focus():
                hall = ctx.have(
                    ForAll(j, NO.le(k0, j) >> (NO.lt(j, N.succ(n0)) >> Eq(_app(c0, j), z0)))
                )
                with ctx.focus():
                    j0 = ctx.intro()
                    hkj, hjs = ctx.intro(), ctx.intro()
                    hbad = ctx.mp(
                        ctx.mp(_spec(ctx, NO.le_trans, N.succ(j0), N.succ(n0), j0), hjs),
                        ctx.mp(ctx.mp(_spec(ctx, NO.le_trans, N.succ(n0), k0, j0), hlt_nk), hkj),
                    )
                    ctx.exact(
                        ctx.absurd(ctx.mp(_spec(ctx, NO.lt_irrefl, j0), hbad), Eq(_app(c0, j0), z0))
                    )
                ctx.exact(
                    ctx.absurd(
                        ctx.mp(hnot, hall),
                        Exists(
                            j, And(And(NO.le(k0, j), NO.lt(j, N.succ(n0))), _ne(_app(c0, j), z0))
                        ),
                    )
                )
            with ctx.focus():
                heq, hne = ctx.cases(ctx.thm(em, {EM_P: Eq(_app(c0, n0), z0)}))
                with ctx.focus():
                    hall = ctx.have(
                        ForAll(j, NO.le(k0, j) >> (NO.lt(j, N.succ(n0)) >> Eq(_app(c0, j), z0)))
                    )
                    with ctx.focus():
                        j0 = ctx.intro()
                        hkj, hjs = ctx.intro(), ctx.intro()
                        hj_le = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, j0, n0), hjs)
                        hn_le = ctx.subst(
                            ctx.symm(heq_nk), hkj, (Var("_x", Nat), NO.le(Var("_x", Nat), j0))
                        )
                        hjeq = ctx.mp(ctx.mp(_spec(ctx, NO.le_antisymm, j0, n0), hj_le), hn_le)
                        ctx.rewrite(hjeq)
                        ctx.exact(heq)
                    ctx.exact(
                        ctx.absurd(
                            ctx.mp(hnot, hall),
                            Exists(
                                j,
                                And(And(NO.le(k0, j), NO.lt(j, N.succ(n0))), _ne(_app(c0, j), z0)),
                            ),
                        )
                    )
                with ctx.focus():
                    ctx.exists(n0)
                    hk_le_n = ctx.have(NO.le(k0, n0))
                    with ctx.focus():
                        ctx.exists(N.zero)
                        ctx.exact(ctx.trans(_spec(ctx, N.add_zero, k0), ctx.symm(heq_nk)))
                    ctx.exact(
                        ctx.and_intro(ctx.and_intro(hk_le_n, _spec(ctx, NO.lt_succ, n0)), hne)
                    )


@linalg.theorem
def steinitz_exchange() -> Prop:
    """Steinitz Exchange Lemma over a field."""
    return F.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul],
            is_vector_space(*_fops(F), v_add, v_zero, v_neg, v_smul)
            >> ForAll(
                [k, n, u_seq, w_seq],
                is_lin_indep(F.zero, v_add, v_zero, v_smul, k, u_seq)
                >> (
                    is_spanning(A, v_add, v_zero, v_smul, n, w_seq)
                    >> And(
                        NO.le(k, n),
                        Exists(
                            b_seq,
                            And(
                                is_spanning(A, v_add, v_zero, v_smul, n, b_seq),
                                ForAll(i, NO.lt(i, k) >> Eq(_app(b_seq, i), _app(u_seq, i))),
                            ),
                        ),
                    )
                ),
            ),
        )
    )


@linalg.proof(steinitz_exchange)
def _prove_steinitz_exchange(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    hr = ctx.and_left(hf)
    s = CommRing(A, fl.add, fl.mul, fl.zero, fl.one, fl.neg)
    hne01 = ctx.and_left(ctx.and_right(hf))
    va, vz, vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hvs = ctx.intro()
    hm = ctx.and_right(hvs)
    _, hcg, _, _, _, hone = _mod_parts(ctx, hm)
    hcm = _cg_cm(ctx, hcg)
    hmon = ctx.and_left(hcm)
    hinv_r = ctx.and_right(ctx.and_left(hcg))
    b_succ = ctx.mp(_spec(ctx, bigop_range_succ, va, vz, sorts={"C": V}), hmon)

    ctx.induction()
    with ctx.focus():
        n0, u0, w0 = ctx.intro(), ctx.intro(), ctx.intro()
        ctx.intro()
        hspan = ctx.intro()
        ctx.split()
        with ctx.focus():
            ctx.exists(n0)
            ctx.exact(_spec(ctx, N.zero_add, n0))
        with ctx.focus():
            ctx.exists(w0)
            ctx.split()
            with ctx.focus():
                ctx.exact(hspan)
            with ctx.focus():
                i0 = ctx.intro()
                hlt = ctx.intro()
                ctx.exact(
                    ctx.absurd(
                        ctx.mp(_spec(ctx, NO.not_lt_zero, i0), hlt), Eq(_app(w0, i0), _app(u0, i0))
                    )
                )
    with ctx.focus():
        k0, ih = ctx.intro(), ctx.intro()
        n0, u0, w0 = ctx.intro(), ctx.intro(), ctx.intro()
        hind_s, hspan = ctx.intro(), ctx.intro()
        hind_k0 = ctx.have(is_lin_indep(fl.zero, va, vz, vs, k0, u0))
        with ctx.focus():
            c0 = ctx.intro()
            hcz = ctx.intro()
            c_pad = seq_set(A, c0, k0, fl.zero)
            hpad_z = ctx.have(Eq(lin_comb(va, vz, vs, N.succ(k0), c_pad, u0), vz))
            with ctx.focus():
                fp = Lam(
                    Var("_ci", Nat),
                    _app2(vs, _app(c_pad, Var("_ci", Nat)), _app(u0, Var("_ci", Nat))),
                )
                ctx.rewrite(ctx.spec(b_succ, fp, k0))
                ctx.rewrite(_ite_eq(ctx, A, k0, k0, fl.zero, _app(c0, k0), ctx.refl(k0)))
                ctx.rewrite(
                    ctx.spec(
                        ctx.mp(
                            ctx.spec(
                                _use_ring(ctx, s, smul_zero_scalar, hr, {"A": A, "V": V}),
                                va,
                                vz,
                                vn,
                                vs,
                            ),
                            hm,
                        ),
                        _app(u0, k0),
                    )
                )
                hcongr = ctx.have(
                    Eq(lin_comb(va, vz, vs, k0, c_pad, u0), lin_comb(va, vz, vs, k0, c0, u0))
                )
                with ctx.focus():
                    ctx.apply(
                        _spec(
                            ctx,
                            lin_comb_congr,
                            va,
                            vz,
                            vs,
                            k0,
                            c_pad,
                            c0,
                            u0,
                            u0,
                            sorts={"A": A, "V": V},
                        )
                    )
                    i0 = ctx.intro()
                    hi_lt = ctx.intro()
                    hi_ne = ctx.have(_ne(i0, k0))
                    with ctx.focus():
                        he = ctx.intro()
                        ctx.exact(
                            ctx.mp(
                                _spec(ctx, NO.lt_irrefl, k0),
                                ctx.subst(he, hi_lt, (Var("_x", Nat), NO.lt(Var("_x", Nat), k0))),
                            )
                        )
                    ctx.split()
                    with ctx.focus():
                        ctx.exact(_ite_ne(ctx, A, i0, k0, fl.zero, _app(c0, i0), hi_ne))
                    with ctx.focus():
                        ctx.rfl()
                ctx.rewrite(hcongr)
                ctx.rewrite(hcz)
                ctx.exact(ctx.spec(ctx.and_right(hmon), vz))
            i0 = ctx.intro()
            hi_lt = ctx.intro()
            hi_ne = ctx.have(_ne(i0, k0))
            with ctx.focus():
                he = ctx.intro()
                ctx.exact(
                    ctx.mp(
                        _spec(ctx, NO.lt_irrefl, k0),
                        ctx.subst(he, hi_lt, (Var("_x", Nat), NO.lt(Var("_x", Nat), k0))),
                    )
                )
            hi_lts = ctx.mp(
                ctx.mp(_spec(ctx, NO.lt_trans, i0, k0, N.succ(k0)), hi_lt),
                _spec(ctx, NO.lt_succ, k0),
            )
            ctx.exact(
                ctx.trans(
                    ctx.symm(_ite_ne(ctx, A, i0, k0, fl.zero, _app(c0, i0), hi_ne)),
                    ctx.mp(ctx.spec(ctx.mp(ctx.spec(hind_s, c_pad), hpad_z), i0), hi_lts),
                )
            )

        hih = ctx.mp(ctx.mp(ctx.spec(ih, n0, u0, w0), hind_k0), hspan)
        hk0_le_n = ctx.and_left(hih)
        w1, hw1_pair = ctx.obtain(ctx.and_right(hih))
        hw1_span, hw1_eq = ctx.and_left(hw1_pair), ctx.and_right(hw1_pair)
        c0, hc0 = ctx.obtain(ctx.spec(hw1_span, _app(u0, k0)))

        hnot_all_z = ctx.have(
            Not(ForAll(j, NO.le(k0, j) >> (NO.lt(j, n0) >> Eq(_app(c0, j), fl.zero))))
        )
        with ctx.focus():
            hall_z = ctx.intro()
            f_cw = Lam(
                Var("_ci", Nat), _app2(vs, _app(c0, Var("_ci", Nat)), _app(w1, Var("_ci", Nat)))
            )
            hpad = ctx.have(Eq(lin_comb(va, vz, vs, n0, c0, w1), lin_comb(va, vz, vs, k0, c0, w1)))
            with ctx.focus():
                d0, hd0 = ctx.obtain(hk0_le_n)
                ctx.rewrite(hd0, reverse=True)
                ctx.rewrite(
                    ctx.spec(
                        ctx.mp(_spec(ctx, P.bigop_range_add, va, vz, sorts={"A": V}), hcm),
                        k0,
                        d0,
                        f_cw,
                    )
                )
                gt = Lam(t, _app(f_cw, N.add(k0, t)))
                htail0 = ctx.have(Eq(bigop[Nat, V](va, vz, gt, range_list(d0)), vz))
                with ctx.focus():
                    ctx.apply(
                        ctx.spec(
                            ctx.mp(_spec(ctx, P.bigop_eq_id, va, vz, sorts={"A": V}), hmon),
                            gt,
                            range_list(d0),
                        )
                    )
                    t0 = ctx.intro()
                    ht_mem = ctx.intro()
                    ht_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, d0, t0)), ht_mem)
                    hkt_le = ctx.have(NO.le(k0, N.add(k0, t0)))
                    with ctx.focus():
                        ctx.exists(t0)
                        ctx.rfl()
                    hkt_lt = ctx.have(NO.lt(N.add(k0, t0), n0))
                    with ctx.focus():
                        u_t, hu_t = ctx.obtain(ht_lt)
                        ctx.exists(u_t)
                        ctx.rewrite(hd0, reverse=True)
                        ctx.rewrite(hu_t, reverse=True)
                        ctx.ring()
                    ctx.rewrite(ctx.mp(ctx.mp(ctx.spec(hall_z, N.add(k0, t0)), hkt_le), hkt_lt))
                    ctx.exact(
                        ctx.spec(
                            ctx.mp(
                                ctx.spec(
                                    _use_ring(ctx, s, smul_zero_scalar, hr, {"A": A, "V": V}),
                                    va,
                                    vz,
                                    vn,
                                    vs,
                                ),
                                hm,
                            ),
                            _app(w1, N.add(k0, t0)),
                        )
                    )
                ctx.rewrite(htail0)
                ctx.exact(ctx.spec(ctx.and_right(hmon), lin_comb(va, vz, vs, k0, c0, w1)))
            hprem_w = ctx.have(
                ForAll(
                    i,
                    NO.lt(i, k0) >> And(Eq(_app(c0, i), _app(c0, i)), Eq(_app(w1, i), _app(u0, i))),
                )
            )
            with ctx.focus():
                i0 = ctx.intro()
                hi_lt = ctx.intro()
                ctx.exact(
                    ctx.and_intro(ctx.refl(_app(c0, i0)), ctx.mp(ctx.spec(hw1_eq, i0), hi_lt))
                )
            h_uk0 = chain(
                ctx,
                hc0,
                hpad,
                ctx.mp(
                    _spec(
                        ctx, lin_comb_congr, va, vz, vs, k0, c0, c0, w1, u0, sorts={"A": A, "V": V}
                    ),
                    hprem_w,
                ),
            )
            c_bad = seq_set(A, c0, k0, fl.neg(fl.one))
            hbad_z = ctx.have(Eq(lin_comb(va, vz, vs, N.succ(k0), c_bad, u0), vz))
            with ctx.focus():
                fb = Lam(
                    Var("_ci", Nat),
                    _app2(vs, _app(c_bad, Var("_ci", Nat)), _app(u0, Var("_ci", Nat))),
                )
                ctx.rewrite(ctx.spec(b_succ, fb, k0))
                ctx.rewrite(_ite_eq(ctx, A, k0, k0, fl.neg(fl.one), _app(c0, k0), ctx.refl(k0)))
                hcongr_b = ctx.have(
                    Eq(lin_comb(va, vz, vs, k0, c_bad, u0), lin_comb(va, vz, vs, k0, c0, u0))
                )
                with ctx.focus():
                    ctx.apply(
                        _spec(
                            ctx,
                            lin_comb_congr,
                            va,
                            vz,
                            vs,
                            k0,
                            c_bad,
                            c0,
                            u0,
                            u0,
                            sorts={"A": A, "V": V},
                        )
                    )
                    i0 = ctx.intro()
                    hi_lt = ctx.intro()
                    hi_ne = ctx.have(_ne(i0, k0))
                    with ctx.focus():
                        he = ctx.intro()
                        ctx.exact(
                            ctx.mp(
                                _spec(ctx, NO.lt_irrefl, k0),
                                ctx.subst(he, hi_lt, (Var("_x", Nat), NO.lt(Var("_x", Nat), k0))),
                            )
                        )
                    ctx.split()
                    with ctx.focus():
                        ctx.exact(_ite_ne(ctx, A, i0, k0, fl.neg(fl.one), _app(c0, i0), hi_ne))
                    with ctx.focus():
                        ctx.rfl()
                ctx.rewrite(hcongr_b)
                ctx.rewrite(h_uk0, reverse=True)
                ctx.rewrite(
                    ctx.spec(
                        ctx.mp(
                            ctx.spec(
                                _use_ring(ctx, s, smul_neg_scalar, hr, {"A": A, "V": V}),
                                va,
                                vz,
                                vn,
                                vs,
                            ),
                            hm,
                        ),
                        fl.one,
                        _app(u0, k0),
                    )
                )
                ctx.rewrite(ctx.spec(hone, _app(u0, k0)))
                ctx.exact(ctx.spec(hinv_r, _app(u0, k0)))
            hneg1_z = ctx.trans(
                ctx.symm(_ite_eq(ctx, A, k0, k0, fl.neg(fl.one), _app(c0, k0), ctx.refl(k0))),
                ctx.mp(
                    ctx.spec(ctx.mp(ctx.spec(hind_s, c_bad), hbad_z), k0),
                    _spec(ctx, NO.lt_succ, k0),
                ),
            )
            h01 = chain(
                ctx,
                ctx.ring_eq(fl.zero, fl.add(fl.neg(fl.one), fl.one), using=hr),
                ctx.congr(hneg1_z, (Var("_r", A), fl.add(Var("_r", A), fl.one))),
                ctx.ring_eq(fl.add(fl.zero, fl.one), fl.one, using=hr),
            )
            ctx.exact(ctx.mp(hne01, h01))

        j0, hj_p = ctx.obtain(
            ctx.mp(_spec(ctx, exists_nonzero_tail, n0, k0, fl.zero, c0, sorts={"A": A}), hnot_all_z)
        )
        hk0_le_j0 = ctx.and_left(ctx.and_left(hj_p))
        hj0_lt_n0 = ctx.and_right(ctx.and_left(hj_p))
        hcj_ne = ctx.and_right(hj_p)
        hsk0_le_n0 = ctx.mp(
            ctx.mp(
                _spec(ctx, NO.le_trans, N.succ(k0), N.succ(j0), n0),
                ctx.mp(_spec(ctx, NO.succ_le_succ, k0, j0), hk0_le_j0),
            ),
            hj0_lt_n0,
        )
        w2 = seq_set(V, w1, j0, _app(u0, k0))
        w3 = seq_swap(V, w2, k0, j0)
        ctx.split()
        with ctx.focus():
            ctx.exact(hsk0_le_n0)
        with ctx.focus():
            ctx.exists(w3)
            ctx.split()
            with ctx.focus():
                v1_0 = ctx.intro()
                hv1_w2 = ctx.mp(
                    ctx.spec(
                        ctx.mp(
                            ctx.mp(
                                ctx.mp(
                                    ctx.spec(
                                        ctx.mp(
                                            ctx.spec(
                                                ctx.mp(
                                                    _spec(
                                                        ctx,
                                                        in_span_exchange,
                                                        *fl.ops,
                                                        sorts={"A": A, "V": V},
                                                    ),
                                                    hf,
                                                ),
                                                va,
                                                vz,
                                                vn,
                                                vs,
                                            ),
                                            hvs,
                                        ),
                                        n0,
                                        j0,
                                        c0,
                                        w1,
                                        _app(u0, k0),
                                    ),
                                    hj0_lt_n0,
                                ),
                                hc0,
                            ),
                            hcj_ne,
                        ),
                        v1_0,
                    ),
                    ctx.spec(hw1_span, v1_0),
                )
                ctx.exact(
                    ctx.mp(
                        ctx.mp(
                            ctx.mp(
                                ctx.spec(
                                    ctx.mp(
                                        ctx.spec(
                                            _use_ring(ctx, s, in_span_swap, hr, {"A": A, "V": V}),
                                            va,
                                            vz,
                                            vn,
                                            vs,
                                        ),
                                        hm,
                                    ),
                                    n0,
                                    k0,
                                    j0,
                                    w2,
                                    v1_0,
                                ),
                                hsk0_le_n0,
                            ),
                            hj0_lt_n0,
                        ),
                        hv1_w2,
                    )
                )
            with ctx.focus():
                i0 = ctx.intro()
                hi_lts = ctx.intro()
                hi_le = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, i0, k0), hi_lts)
                hi_lt, hi_eq = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, i0, k0), hi_le))
                with ctx.focus():
                    hi_nek = ctx.have(_ne(i0, k0))
                    with ctx.focus():
                        he = ctx.intro()
                        ctx.exact(
                            ctx.mp(
                                _spec(ctx, NO.lt_irrefl, k0),
                                ctx.subst(he, hi_lt, (Var("_x", Nat), NO.lt(Var("_x", Nat), k0))),
                            )
                        )
                    hi_ltj = ctx.mp(
                        ctx.mp(_spec(ctx, NO.le_trans, N.succ(i0), k0, j0), hi_lt), hk0_le_j0
                    )
                    hi_nej = ctx.have(_ne(i0, j0))
                    with ctx.focus():
                        he = ctx.intro()
                        ctx.exact(
                            ctx.mp(
                                _spec(ctx, NO.lt_irrefl, j0),
                                ctx.subst(he, hi_ltj, (Var("_x", Nat), NO.lt(Var("_x", Nat), j0))),
                            )
                        )
                    ctx.rewrite(
                        _ite_ne(
                            ctx,
                            V,
                            i0,
                            k0,
                            _app(w2, j0),
                            _ite_sort(V, M.eqb(i0, j0), _app(w2, k0), _app(w2, i0)),
                            hi_nek,
                        )
                    )
                    ctx.rewrite(_ite_ne(ctx, V, i0, j0, _app(w2, k0), _app(w2, i0), hi_nej))
                    ctx.rewrite(_ite_ne(ctx, V, i0, j0, _app(u0, k0), _app(w1, i0), hi_nej))
                    ctx.exact(ctx.mp(ctx.spec(hw1_eq, i0), hi_lt))
                with ctx.focus():
                    ctx.rewrite(hi_eq)
                    ctx.rewrite(
                        _ite_eq(
                            ctx,
                            V,
                            k0,
                            k0,
                            _app(w2, j0),
                            _ite_sort(V, M.eqb(k0, j0), _app(w2, k0), _app(w2, k0)),
                            ctx.refl(k0),
                        )
                    )
                    ctx.exact(_ite_eq(ctx, V, j0, j0, _app(u0, k0), _app(w1, j0), ctx.refl(j0)))


@linalg.theorem
def lin_indep_le_spanning() -> Prop:
    """Over a field, any linearly independent sequence has length ≤ any spanning sequence."""
    return F.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul],
            is_vector_space(*_fops(F), v_add, v_zero, v_neg, v_smul)
            >> ForAll(
                [k, n, u_seq, w_seq],
                is_lin_indep(F.zero, v_add, v_zero, v_smul, k, u_seq)
                >> (is_spanning(A, v_add, v_zero, v_smul, n, w_seq) >> NO.le(k, n)),
            ),
        )
    )


@linalg.proof(lin_indep_le_spanning)
def _prove_lin_indep_le_spanning(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    va, vz, vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hvs = ctx.intro()
    k0, n0, u0, w0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hind, hspan = ctx.intro(), ctx.intro()
    ctx.exact(
        ctx.and_left(
            ctx.mp(
                ctx.mp(
                    ctx.spec(
                        ctx.mp(
                            ctx.spec(
                                ctx.mp(
                                    _spec(ctx, steinitz_exchange, *fl.ops, sorts={"A": A, "V": V}),
                                    hf,
                                ),
                                va,
                                vz,
                                vn,
                                vs,
                            ),
                            hvs,
                        ),
                        k0,
                        n0,
                        u0,
                        w0,
                    ),
                    hind,
                ),
                hspan,
            )
        )
    )


@linalg.theorem
def basis_card_unique() -> Prop:
    """Over a field, any two finite bases of `V` have the same size."""
    return F.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul],
            is_vector_space(*_fops(F), v_add, v_zero, v_neg, v_smul)
            >> ForAll(
                [m, n, u_seq, w_seq],
                is_basis(F.zero, v_add, v_zero, v_smul, m, u_seq)
                >> (is_basis(F.zero, v_add, v_zero, v_smul, n, w_seq) >> Eq(m, n)),
            ),
        )
    )


@linalg.proof(basis_card_unique)
def _prove_basis_card_unique(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    va, vz, vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hvs = ctx.intro()
    m0, n0, u0, w0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hbm, hbn = ctx.intro(), ctx.intro()
    h_le = ctx.mp(
        ctx.spec(
            ctx.mp(_spec(ctx, lin_indep_le_spanning, *fl.ops, sorts={"A": A, "V": V}), hf),
            va,
            vz,
            vn,
            vs,
        ),
        hvs,
    )
    hle_mn = ctx.mp(ctx.mp(ctx.spec(h_le, m0, n0, u0, w0), ctx.and_left(hbm)), ctx.and_right(hbn))
    hle_nm = ctx.mp(ctx.mp(ctx.spec(h_le, n0, m0, w0, u0), ctx.and_left(hbn)), ctx.and_right(hbm))
    ctx.exact(ctx.mp(ctx.mp(_spec(ctx, NO.le_antisymm, m0, n0), hle_mn), hle_nm))


def _le_succ(ctx: ProofContext, t_n: Term) -> Fact:
    h = ctx.have(NO.le(t_n, N.succ(t_n)))
    with ctx.focus():
        ctx.exists(one_n)
        ctx.ring()
    return h


def seq_cons(carrier: Sort, head: Term, tail: Term) -> Term:
    """Prepend `head` to `tail`: `0 ↦ head`, `S(j) ↦ tail(j)`."""
    tag = _sort_tag(carrier)
    kk, mm, ih = Var(f"_ck_{tag}", Nat), Var(f"_cm_{tag}", Nat), Var(f"_cih_{tag}", carrier)
    return Lam(kk, P._nat_rec_a(carrier, head, Lam([mm, ih], _app(tail, mm)), kk))


@linalg.theorem
def indep_extend_bounded() -> Prop:
    """Extend `u[0..k-1]` to a basis from `rest[0..r-1]` by induction on `r`."""
    ext = Var("ext", Fun(Nat, V))
    d = Var("d", Nat)
    r_n = Var("r_n", Nat)
    return F.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul],
            is_vector_space(*_fops(F), v_add, v_zero, v_neg, v_smul)
            >> ForAll(
                r_n,
                ForAll(
                    [k, u_seq, w_seq],
                    is_lin_indep(F.zero, v_add, v_zero, v_smul, k, u_seq)
                    >> (
                        is_spanning(
                            A, v_add, v_zero, v_smul, N.add(k, r_n), seq_concat(V, k, u_seq, w_seq)
                        )
                        >> Exists(
                            d,
                            Exists(
                                ext,
                                is_basis(
                                    F.zero,
                                    v_add,
                                    v_zero,
                                    v_smul,
                                    N.add(k, d),
                                    seq_concat(V, k, u_seq, ext),
                                ),
                            ),
                        )
                    ),
                ),
            ),
        )
    )


@linalg.proof(indep_extend_bounded)
def _prove_indep_extend_bounded(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    hr = ctx.and_left(hf)
    s = CommRing(A, fl.add, fl.mul, fl.zero, fl.one, fl.neg)
    hinv = ctx.and_right(ctx.and_right(hf))
    va, vz, vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hvs = ctx.intro()
    hm = ctx.and_right(hvs)
    _, hcg, _, _, hmul, hone = _mod_parts(ctx, hm)
    hcm = _cg_cm(ctx, hcg)
    hmon = ctx.and_left(hcm)
    hassoc, _hlid, hrid = (
        ctx.and_left(ctx.and_left(hmon)),
        ctx.and_right(ctx.and_left(hmon)),
        ctx.and_right(hmon),
    )
    hinv_r = ctx.and_right(ctx.and_left(hcg))
    b_succ = ctx.mp(_spec(ctx, bigop_range_succ, va, vz, sorts={"C": V}), hmon)

    ctx.induction()
    with ctx.focus():  # r = 0
        k0, u0, w0 = ctx.intro(), ctx.intro(), ctx.intro()
        hind, hspan = ctx.intro(), ctx.intro()
        ctx.exists(N.zero)
        ctx.exists(w0)
        ctx.split()
        with ctx.focus():
            c0 = ctx.intro()
            hcz = ctx.intro()
            # k0 + 0 = k0, seq_concat(k0, u0, w0) = u0 on i < k0
            hcz_k = ctx.have(Eq(lin_comb(va, vz, vs, k0, c0, u0), vz))
            with ctx.focus():
                hpre = ctx.have(
                    ForAll(
                        i,
                        NO.lt(i, k0)
                        >> And(
                            Eq(_app(c0, i), _app(c0, i)),
                            Eq(_app(u0, i), _app(seq_concat(V, k0, u0, w0), i)),
                        ),
                    )
                )
                with ctx.focus():
                    i0 = ctx.intro()
                    hi_lt = ctx.intro()
                    ctx.split()
                    with ctx.focus():
                        ctx.rfl()
                    with ctx.focus():
                        ctx.exact(
                            ctx.symm(
                                ctx.mp(
                                    _spec(
                                        ctx,
                                        P.ite_nat_le_true,
                                        N.succ(i0),
                                        k0,
                                        _app(u0, i0),
                                        _app(w0, M.sub(i0, k0)),
                                        sorts={"A": V},
                                    ),
                                    hi_lt,
                                )
                            )
                        )
                ctx.exact(
                    chain(
                        ctx,
                        ctx.mp(
                            _spec(
                                ctx,
                                lin_comb_congr,
                                va,
                                vz,
                                vs,
                                k0,
                                c0,
                                c0,
                                u0,
                                seq_concat(V, k0, u0, w0),
                                sorts={"A": A, "V": V},
                            ),
                            hpre,
                        ),
                        ctx.congr(
                            ctx.symm(_spec(ctx, N.add_zero, k0)),
                            (
                                Var("_x", Nat),
                                lin_comb(va, vz, vs, Var("_x", Nat), c0, seq_concat(V, k0, u0, w0)),
                            ),
                        ),
                        hcz,
                    )
                )
            i0 = ctx.intro()
            hi_lt = ctx.intro()
            hi_ltk = ctx.subst(
                _spec(ctx, N.add_zero, k0), hi_lt, (Var("_x", Nat), NO.lt(i0, Var("_x", Nat)))
            )
            ctx.exact(ctx.mp(ctx.spec(ctx.mp(ctx.spec(hind, c0), hcz_k), i0), hi_ltk))
        with ctx.focus():
            ctx.exact(hspan)
    with ctx.focus():  # r = S(r0)
        r0, ih = ctx.intro(), ctx.intro()
        k0, u0, w0 = ctx.intro(), ctx.intro(), ctx.intro()
        hind, hspan = ctx.intro(), ctx.intro()
        v_head = _app(w0, N.zero)
        w_tail = Lam(j, _app(w0, N.succ(j)))
        cc_full = seq_concat(V, k0, u0, w0)
        cc_drop = seq_concat(V, k0, u0, w_tail)
        u_ext = seq_set(V, u0, k0, v_head)
        cc_ext = seq_concat(V, N.succ(k0), u_ext, w_tail)

        # Show cc_full and cc_ext agree on all i < k0 + S(r0) = S(k0) + r0
        hadd_eq = ctx.trans(
            _spec(ctx, N.add_succ, k0, r0), ctx.symm(_spec(ctx, N.succ_add, k0, r0))
        )
        hcc_eq = ctx.have(
            ForAll(
                i,
                NO.lt(i, N.add(k0, N.succ(r0))) >> Eq(_app(cc_full, i), _app(cc_ext, i)),
            )
        )
        with ctx.focus():
            i0 = ctx.intro()
            ctx.intro()
            h1, h2 = ctx.cases(_spec(ctx, NO.le_total, N.succ(i0), k0))
            with ctx.focus():  # i0 < k0
                hi_ne = ctx.have(_ne(i0, k0))
                with ctx.focus():
                    he = ctx.intro()
                    ctx.exact(
                        ctx.mp(
                            _spec(ctx, NO.lt_irrefl, k0),
                            ctx.subst(he, h1, (Var("_x", Nat), NO.lt(Var("_x", Nat), k0))),
                        )
                    )
                h1_s = ctx.mp(
                    ctx.mp(_spec(ctx, NO.le_trans, N.succ(i0), k0, N.succ(k0)), h1),
                    _le_succ(ctx, k0),
                )
                ctx.rewrite(
                    ctx.mp(
                        _spec(
                            ctx,
                            P.ite_nat_le_true,
                            N.succ(i0),
                            k0,
                            _app(u0, i0),
                            _app(w0, M.sub(i0, k0)),
                            sorts={"A": V},
                        ),
                        h1,
                    )
                )
                ctx.rewrite(
                    ctx.mp(
                        _spec(
                            ctx,
                            P.ite_nat_le_true,
                            N.succ(i0),
                            N.succ(k0),
                            _app(u_ext, i0),
                            _app(w_tail, M.sub(i0, N.succ(k0))),
                            sorts={"A": V},
                        ),
                        h1_s,
                    )
                )
                ctx.exact(ctx.symm(_ite_ne(ctx, V, i0, k0, v_head, _app(u0, i0), hi_ne)))
            with ctx.focus():  # k0 ≤ S(i0) → either k0 = i0 or S(k0) ≤ i0
                # Actually k0 ≤ i0 since k0 ≤ S(i0) and if k0 = S(i0) then S(i0) ≤ k0!
                hlt_ki, heq_ki = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, k0, N.succ(i0)), h2))
                with ctx.focus():  # k0 < S(i0) → k0 ≤ i0
                    hk_le_i = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, k0, i0), hlt_ki)
                    hlt_i, heq_i = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, k0, i0), hk_le_i))
                    with ctx.focus():  # S(k0) ≤ i0 → k0 < S(i0) and S(k0) < S(i0)
                        ctx.rewrite(
                            ctx.mp(
                                _spec(
                                    ctx,
                                    P.ite_nat_le_false,
                                    N.succ(i0),
                                    k0,
                                    _app(u0, i0),
                                    _app(w0, M.sub(i0, k0)),
                                    sorts={"A": V},
                                ),
                                hlt_ki,
                            )
                        )
                        ctx.rewrite(
                            ctx.mp(
                                _spec(
                                    ctx,
                                    P.ite_nat_le_false,
                                    N.succ(i0),
                                    N.succ(k0),
                                    _app(u_ext, i0),
                                    _app(w_tail, M.sub(i0, N.succ(k0))),
                                    sorts={"A": V},
                                ),
                                ctx.mp(_spec(ctx, NO.succ_le_succ, N.succ(k0), i0), hlt_i),
                            )
                        )
                        # i0 - k0 = S(i0 - S(k0))
                        u_d, hu_d = ctx.obtain(hlt_i)  # S(k0) + u_d = i0
                        hsub1 = ctx.trans(
                            ctx.congr(
                                ctx.trans(ctx.symm(hu_d), _spec(ctx, N.succ_add, k0, u_d)),
                                (Var("_x", Nat), M.sub(Var("_x", Nat), k0)),
                            ),
                            ctx.trans(
                                ctx.congr(
                                    ctx.symm(_spec(ctx, N.add_succ, k0, u_d)),
                                    (Var("_x", Nat), M.sub(Var("_x", Nat), k0)),
                                ),
                                _spec(ctx, M.add_sub_cancel_left, N.succ(u_d), k0),
                            ),
                        )
                        hsub2 = ctx.trans(
                            ctx.congr(
                                ctx.symm(hu_d), (Var("_x", Nat), M.sub(Var("_x", Nat), N.succ(k0)))
                            ),
                            _spec(ctx, M.add_sub_cancel_left, u_d, N.succ(k0)),
                        )
                        ctx.rewrite(hsub1)
                        ctx.rewrite(hsub2)
                        ctx.rfl()
                    with ctx.focus():  # k0 = i0
                        ctx.rewrite(heq_i, reverse=True)
                        ctx.rewrite(
                            ctx.mp(
                                _spec(
                                    ctx,
                                    P.ite_nat_le_false,
                                    N.succ(k0),
                                    k0,
                                    _app(u0, k0),
                                    _app(w0, M.sub(k0, k0)),
                                    sorts={"A": V},
                                ),
                                _spec(ctx, NO.lt_succ, k0),
                            )
                        )
                        ctx.rewrite(_spec(ctx, M.sub_self, k0))
                        ctx.rewrite(
                            ctx.mp(
                                _spec(
                                    ctx,
                                    P.ite_nat_le_true,
                                    N.succ(k0),
                                    N.succ(k0),
                                    _app(u_ext, k0),
                                    _app(w_tail, M.sub(k0, N.succ(k0))),
                                    sorts={"A": V},
                                ),
                                _spec(ctx, NO.le_refl, N.succ(k0)),
                            )
                        )
                        ctx.exact(
                            ctx.symm(_ite_eq(ctx, V, k0, k0, v_head, _app(u0, k0), ctx.refl(k0)))
                        )
                with ctx.focus():  # k0 = S(i0) → S(i0) ≤ k0
                    h_le = ctx.have(NO.le(N.succ(i0), k0))
                    with ctx.focus():
                        ctx.exists(N.zero)
                        ctx.exact(ctx.trans(_spec(ctx, N.add_zero, N.succ(i0)), ctx.symm(heq_ki)))
                    hi_ne = ctx.have(_ne(i0, k0))
                    with ctx.focus():
                        he = ctx.intro()
                        ctx.exact(
                            ctx.mp(
                                _spec(ctx, NO.lt_irrefl, k0),
                                ctx.subst(he, h_le, (Var("_x", Nat), NO.lt(Var("_x", Nat), k0))),
                            )
                        )
                    h1_s = ctx.mp(
                        ctx.mp(_spec(ctx, NO.le_trans, N.succ(i0), k0, N.succ(k0)), h_le),
                        _le_succ(ctx, k0),
                    )
                    ctx.rewrite(
                        ctx.mp(
                            _spec(
                                ctx,
                                P.ite_nat_le_true,
                                N.succ(i0),
                                k0,
                                _app(u0, i0),
                                _app(w0, M.sub(i0, k0)),
                                sorts={"A": V},
                            ),
                            h_le,
                        )
                    )
                    ctx.rewrite(
                        ctx.mp(
                            _spec(
                                ctx,
                                P.ite_nat_le_true,
                                N.succ(i0),
                                N.succ(k0),
                                _app(u_ext, i0),
                                _app(w_tail, M.sub(i0, N.succ(k0))),
                                sorts={"A": V},
                            ),
                            h1_s,
                        )
                    )
                    ctx.exact(ctx.symm(_ite_ne(ctx, V, i0, k0, v_head, _app(u0, i0), hi_ne)))

        # Case split: is v_head in span(k0 + r0, cc_drop)?
        hin, hnotin = ctx.cases(
            ctx.thm(em, {EM_P: in_span(A, va, vz, vs, N.add(k0, r0), cc_drop, v_head)})
        )
        with ctx.focus():  # Case 1: v_head ∈ span(k0 + r0, cc_drop) → cc_drop spans V → IH!
            c_vh, hc_vh = ctx.obtain(hin)
            hspan_drop = ctx.have(is_spanning(A, va, vz, vs, N.add(k0, r0), cc_drop))
            with ctx.focus():
                vx = ctx.intro()
                cx, hcx = ctx.obtain(ctx.spec(hspan, vx))
                # Rewrite lin_comb(k0 + S(r0), cx, cc_full) = lin_comb(S(k0) + r0, cx, cc_ext)
                # = lin_comb(S(k0), cx, u_ext) + lin_comb(r0, λt. cx(S(k0)+t), w_tail)
                # = (lin_comb(k0, cx, u0) + cx(k0)·v_head) + lin_comb(r0, λt. cx(S(k0)+t), w_tail)
                # = lin_comb(k0 + r0, c_drop, cc_drop) + cx(k0)·lin_comb(k0 + r0, c_vh, cc_drop)
                c_drop = seq_concat(A, k0, cx, Lam(t, _app(cx, N.succ(N.add(k0, t)))))
                c_res = Lam(i, fl.add(_app(c_drop, i), fl.mul(_app(cx, k0), _app(c_vh, i))))
                ctx.exists(c_res)
                # Prove lin_comb(k0 + S(r0), cx, cc_full) = lin_comb(S(k0) + r0, cx, cc_ext)
                hstep1 = ctx.have(
                    Eq(
                        lin_comb(va, vz, vs, N.add(k0, N.succ(r0)), cx, cc_full),
                        lin_comb(va, vz, vs, N.add(N.succ(k0), r0), cx, cc_ext),
                    )
                )
                with ctx.focus():
                    hpre = ctx.have(
                        ForAll(
                            i,
                            NO.lt(i, N.add(k0, N.succ(r0)))
                            >> And(
                                Eq(_app(cx, i), _app(cx, i)), Eq(_app(cc_full, i), _app(cc_ext, i))
                            ),
                        )
                    )
                    with ctx.focus():
                        i0 = ctx.intro()
                        hi_lt = ctx.intro()
                        ctx.exact(
                            ctx.and_intro(
                                ctx.refl(_app(cx, i0)), ctx.mp(ctx.spec(hcc_eq, i0), hi_lt)
                            )
                        )
                    ctx.exact(
                        ctx.trans(
                            ctx.mp(
                                _spec(
                                    ctx,
                                    lin_comb_congr,
                                    va,
                                    vz,
                                    vs,
                                    N.add(k0, N.succ(r0)),
                                    cx,
                                    cx,
                                    cc_full,
                                    cc_ext,
                                    sorts={"A": A, "V": V},
                                ),
                                hpre,
                            ),
                            ctx.congr(
                                hadd_eq,
                                (Var("_x", Nat), lin_comb(va, vz, vs, Var("_x", Nat), cx, cc_ext)),
                            ),
                        )
                    )
                hstep2 = ctx.spec(
                    ctx.mp(
                        ctx.spec(
                            _use_ring(ctx, s, lin_comb_concat, hr, {"A": A, "V": V}), va, vz, vn, vs
                        ),
                        hm,
                    ),
                    N.succ(k0),
                    r0,
                    cx,
                    u_ext,
                    w_tail,
                )
                # Expand lin_comb(S(k0), cx, u_ext) = lin_comb(k0, cx, u0) + cx(k0)·v_head
                hstep3 = ctx.have(
                    Eq(
                        lin_comb(va, vz, vs, N.succ(k0), cx, u_ext),
                        _app2(
                            va, lin_comb(va, vz, vs, k0, cx, u0), _app2(vs, _app(cx, k0), v_head)
                        ),
                    )
                )
                with ctx.focus():
                    fu = Lam(
                        Var("_ci", Nat),
                        _app2(vs, _app(cx, Var("_ci", Nat)), _app(u_ext, Var("_ci", Nat))),
                    )
                    ctx.rewrite(ctx.spec(b_succ, fu, k0))
                    ctx.rewrite(_ite_eq(ctx, V, k0, k0, v_head, _app(u0, k0), ctx.refl(k0)))
                    hcu = ctx.have(
                        Eq(lin_comb(va, vz, vs, k0, cx, u_ext), lin_comb(va, vz, vs, k0, cx, u0))
                    )
                    with ctx.focus():
                        ctx.apply(
                            _spec(
                                ctx,
                                lin_comb_congr,
                                va,
                                vz,
                                vs,
                                k0,
                                cx,
                                cx,
                                u_ext,
                                u0,
                                sorts={"A": A, "V": V},
                            )
                        )
                        i0 = ctx.intro()
                        hi_lt = ctx.intro()
                        hi_ne = ctx.have(_ne(i0, k0))
                        with ctx.focus():
                            he = ctx.intro()
                            ctx.exact(
                                ctx.mp(
                                    _spec(ctx, NO.lt_irrefl, k0),
                                    ctx.subst(
                                        he, hi_lt, (Var("_x", Nat), NO.lt(Var("_x", Nat), k0))
                                    ),
                                )
                            )
                        ctx.split()
                        with ctx.focus():
                            ctx.rfl()
                        with ctx.focus():
                            ctx.exact(_ite_ne(ctx, V, i0, k0, v_head, _app(u0, i0), hi_ne))
                    ctx.rewrite(hcu)
                    ctx.rfl()
                # Also lin_comb(k0 + r0, c_drop, cc_drop) = lin_comb(k0, cx, u0) + lin_comb(r0, λt. cx(S(k0)+t), w_tail)
                hstep4 = ctx.have(
                    Eq(
                        lin_comb(va, vz, vs, N.add(k0, r0), c_drop, cc_drop),
                        _app2(
                            va,
                            lin_comb(va, vz, vs, k0, cx, u0),
                            lin_comb(
                                va, vz, vs, r0, Lam(t, _app(cx, N.add(N.succ(k0), t))), w_tail
                            ),
                        ),
                    )
                )
                with ctx.focus():
                    ctx.rewrite(
                        ctx.spec(
                            ctx.mp(
                                ctx.spec(
                                    _use_ring(ctx, s, lin_comb_concat, hr, {"A": A, "V": V}),
                                    va,
                                    vz,
                                    vn,
                                    vs,
                                ),
                                hm,
                            ),
                            k0,
                            r0,
                            c_drop,
                            u0,
                            w_tail,
                        )
                    )
                    hl_eq = ctx.have(
                        Eq(lin_comb(va, vz, vs, k0, c_drop, u0), lin_comb(va, vz, vs, k0, cx, u0))
                    )
                    with ctx.focus():
                        ctx.apply(
                            _spec(
                                ctx,
                                lin_comb_congr,
                                va,
                                vz,
                                vs,
                                k0,
                                c_drop,
                                cx,
                                u0,
                                u0,
                                sorts={"A": A, "V": V},
                            )
                        )
                        i0 = ctx.intro()
                        hi_lt = ctx.intro()
                        ctx.split()
                        with ctx.focus():
                            ctx.exact(
                                ctx.mp(
                                    _spec(
                                        ctx,
                                        P.ite_nat_le_true,
                                        N.succ(i0),
                                        k0,
                                        _app(cx, i0),
                                        _app(cx, N.succ(N.add(k0, M.sub(i0, k0)))),
                                        sorts={"A": A},
                                    ),
                                    hi_lt,
                                )
                            )
                        with ctx.focus():
                            ctx.rfl()
                    hr_eq = ctx.have(
                        Eq(
                            lin_comb(va, vz, vs, r0, Lam(t, _app(c_drop, N.add(k0, t))), w_tail),
                            lin_comb(
                                va, vz, vs, r0, Lam(t, _app(cx, N.add(N.succ(k0), t))), w_tail
                            ),
                        )
                    )
                    with ctx.focus():
                        ctx.apply(
                            _spec(
                                ctx,
                                lin_comb_congr,
                                va,
                                vz,
                                vs,
                                r0,
                                Lam(t, _app(c_drop, N.add(k0, t))),
                                Lam(t, _app(cx, N.add(N.succ(k0), t))),
                                w_tail,
                                w_tail,
                                sorts={"A": A, "V": V},
                            )
                        )
                        t0 = ctx.intro()
                        ctx.intro()
                        ctx.split()
                        with ctx.focus():
                            hk_lt = ctx.have(NO.lt(k0, N.succ(N.add(k0, t0))))
                            with ctx.focus():
                                ctx.exists(t0)
                                ctx.ring()
                            ctx.rewrite(
                                ctx.mp(
                                    _spec(
                                        ctx,
                                        P.ite_nat_le_false,
                                        N.succ(N.add(k0, t0)),
                                        k0,
                                        _app(cx, N.add(k0, t0)),
                                        _app(cx, N.succ(N.add(k0, M.sub(N.add(k0, t0), k0)))),
                                        sorts={"A": A},
                                    ),
                                    hk_lt,
                                )
                            )
                            ctx.rewrite(_spec(ctx, M.add_sub_cancel_left, t0, k0))
                            ctx.rewrite(_spec(ctx, N.succ_add, k0, t0))
                            ctx.rfl()
                        with ctx.focus():
                            ctx.rfl()
                    ctx.rewrite(hl_eq)
                    ctx.rewrite(hr_eq)
                    ctx.rfl()
                # Combine: (A + B) + C = (A + C) + B = lin_comb(c_drop) + cx(k0)·lin_comb(c_vh) = lin_comb(c_res)
                tA = lin_comb(va, vz, vs, k0, cx, u0)
                tB = _app2(vs, _app(cx, k0), v_head)
                tC = lin_comb(va, vz, vs, r0, Lam(t, _app(cx, N.add(N.succ(k0), t))), w_tail)
                hcomm = ctx.and_right(hcg)
                ctx.exact(
                    chain(
                        ctx,
                        hcx,
                        hstep1,
                        hstep2,
                        ctx.congr(hstep3, (Var("_v", V), _app2(va, Var("_v", V), tC))),
                        ctx.spec(hassoc, tA, tB, tC),
                        ctx.congr(
                            ctx.spec(hcomm, tB, tC), (Var("_v", V), _app2(va, tA, Var("_v", V)))
                        ),
                        ctx.symm(ctx.spec(hassoc, tA, tC, tB)),
                        ctx.congr(ctx.symm(hstep4), (Var("_v", V), _app2(va, Var("_v", V), tB))),
                        ctx.congr(
                            ctx.trans(
                                ctx.congr(
                                    hc_vh, (Var("_v", V), _app2(vs, _app(cx, k0), Var("_v", V)))
                                ),
                                ctx.spec(
                                    ctx.mp(
                                        ctx.spec(
                                            _use_ring(ctx, s, lin_comb_smul, hr, {"A": A, "V": V}),
                                            va,
                                            vz,
                                            vn,
                                            vs,
                                        ),
                                        hm,
                                    ),
                                    N.add(k0, r0),
                                    _app(cx, k0),
                                    c_vh,
                                    cc_drop,
                                ),
                            ),
                            (
                                Var("_v", V),
                                _app2(
                                    va,
                                    lin_comb(va, vz, vs, N.add(k0, r0), c_drop, cc_drop),
                                    Var("_v", V),
                                ),
                            ),
                        ),
                        ctx.symm(
                            ctx.spec(
                                ctx.mp(
                                    ctx.spec(
                                        _use_ring(ctx, s, lin_comb_add, hr, {"A": A, "V": V}),
                                        va,
                                        vz,
                                        vn,
                                        vs,
                                    ),
                                    hm,
                                ),
                                N.add(k0, r0),
                                c_drop,
                                Lam(i, fl.mul(_app(cx, k0), _app(c_vh, i))),
                                cc_drop,
                            )
                        ),
                    )
                )
            ctx.exact(ctx.mp(ctx.mp(ctx.spec(ih, k0, u0, w_tail), hind), hspan_drop))
        with (
            ctx.focus()
        ):  # Case 2: v_head ∉ span(k0 + r0, cc_drop) → u_ext is linearly independent!
            hind_ext = ctx.have(is_lin_indep(fl.zero, va, vz, vs, N.succ(k0), u_ext))
            with ctx.focus():
                c0 = ctx.intro()
                hcz = ctx.intro()
                # Expand lin_comb(S(k0), c0, u_ext) = lin_comb(k0, c0, u0) + c0(k0)·v_head = 0_V
                hcz_exp = ctx.have(
                    Eq(
                        _app2(
                            va, lin_comb(va, vz, vs, k0, c0, u0), _app2(vs, _app(c0, k0), v_head)
                        ),
                        vz,
                    )
                )
                with ctx.focus():
                    fu = Lam(
                        Var("_ci", Nat),
                        _app2(vs, _app(c0, Var("_ci", Nat)), _app(u_ext, Var("_ci", Nat))),
                    )
                    hcu = ctx.have(
                        Eq(lin_comb(va, vz, vs, k0, c0, u_ext), lin_comb(va, vz, vs, k0, c0, u0))
                    )
                    with ctx.focus():
                        ctx.apply(
                            _spec(
                                ctx,
                                lin_comb_congr,
                                va,
                                vz,
                                vs,
                                k0,
                                c0,
                                c0,
                                u_ext,
                                u0,
                                sorts={"A": A, "V": V},
                            )
                        )
                        i0 = ctx.intro()
                        hi_lt = ctx.intro()
                        hi_ne = ctx.have(_ne(i0, k0))
                        with ctx.focus():
                            he = ctx.intro()
                            ctx.exact(
                                ctx.mp(
                                    _spec(ctx, NO.lt_irrefl, k0),
                                    ctx.subst(
                                        he, hi_lt, (Var("_x", Nat), NO.lt(Var("_x", Nat), k0))
                                    ),
                                )
                            )
                        ctx.split()
                        with ctx.focus():
                            ctx.rfl()
                        with ctx.focus():
                            ctx.exact(_ite_ne(ctx, V, i0, k0, v_head, _app(u0, i0), hi_ne))
                    ctx.exact(
                        chain(
                            ctx,
                            ctx.congr(
                                ctx.symm(hcu),
                                (
                                    Var("_v", V),
                                    _app2(va, Var("_v", V), _app2(vs, _app(c0, k0), v_head)),
                                ),
                            ),
                            ctx.congr(
                                ctx.symm(
                                    _ite_eq(ctx, V, k0, k0, v_head, _app(u0, k0), ctx.refl(k0))
                                ),
                                (
                                    Var("_v", V),
                                    _app2(
                                        va,
                                        lin_comb(va, vz, vs, k0, c0, u_ext),
                                        _app2(vs, _app(c0, k0), Var("_v", V)),
                                    ),
                                ),
                            ),
                            ctx.symm(ctx.spec(b_succ, fu, k0)),
                            hcz,
                        )
                    )
                # First prove c0(k0) = 0
                hck_z = ctx.have(Eq(_app(c0, k0), fl.zero))
                with ctx.focus():
                    heq_k, hne_k = ctx.cases(ctx.thm(em, {EM_P: Eq(_app(c0, k0), fl.zero)}))
                    with ctx.focus():
                        ctx.exact(heq_k)
                    with ctx.focus():
                        # Contradiction: v_head = lin_comb(k0, -inv(c0(k0))·c0, u0) ∈ span(k0 + r0, cc_drop)!
                        cinv = fl.inv(_app(c0, k0))
                        c_vh = seq_concat(
                            A, k0, Lam(i, fl.mul(fl.neg(cinv), _app(c0, i))), Lam(t, fl.zero)
                        )
                        hin_bad = ctx.have(in_span(A, va, vz, vs, N.add(k0, r0), cc_drop, v_head))
                        with ctx.focus():
                            ctx.exists(c_vh)
                            # lin_comb(k0 + r0, c_vh, cc_drop) = (-cinv) · lin_comb(k0, c0, u0) = v_head
                            hcomb = ctx.have(
                                Eq(
                                    lin_comb(va, vz, vs, N.add(k0, r0), c_vh, cc_drop),
                                    _app2(vs, fl.neg(cinv), lin_comb(va, vz, vs, k0, c0, u0)),
                                )
                            )
                            with ctx.focus():
                                ctx.rewrite(
                                    ctx.spec(
                                        ctx.mp(
                                            ctx.spec(
                                                _use_ring(
                                                    ctx, s, lin_comb_concat, hr, {"A": A, "V": V}
                                                ),
                                                va,
                                                vz,
                                                vn,
                                                vs,
                                            ),
                                            hm,
                                        ),
                                        k0,
                                        r0,
                                        c_vh,
                                        u0,
                                        w_tail,
                                    )
                                )
                                ht0 = ctx.have(
                                    Eq(
                                        lin_comb(
                                            va, vz, vs, r0, Lam(t, _app(c_vh, N.add(k0, t))), w_tail
                                        ),
                                        vz,
                                    )
                                )
                                with ctx.focus():
                                    ft = Lam(
                                        Var("_ci", Nat),
                                        _app2(
                                            vs,
                                            _app(c_vh, N.add(k0, Var("_ci", Nat))),
                                            _app(w_tail, Var("_ci", Nat)),
                                        ),
                                    )
                                    ctx.apply(
                                        ctx.spec(
                                            ctx.mp(
                                                _spec(ctx, P.bigop_eq_id, va, vz, sorts={"A": V}),
                                                hmon,
                                            ),
                                            ft,
                                            range_list(r0),
                                        )
                                    )
                                    t0 = ctx.intro()
                                    ctx.intro()
                                    hk_lt = ctx.have(NO.lt(k0, N.succ(N.add(k0, t0))))
                                    with ctx.focus():
                                        ctx.exists(t0)
                                        ctx.ring()
                                    ctx.rewrite(
                                        ctx.mp(
                                            _spec(
                                                ctx,
                                                P.ite_nat_le_false,
                                                N.succ(N.add(k0, t0)),
                                                k0,
                                                fl.mul(fl.neg(cinv), _app(c0, N.add(k0, t0))),
                                                fl.zero,
                                                sorts={"A": A},
                                            ),
                                            hk_lt,
                                        )
                                    )
                                    ctx.exact(
                                        ctx.spec(
                                            ctx.mp(
                                                ctx.spec(
                                                    _use_ring(
                                                        ctx,
                                                        s,
                                                        smul_zero_scalar,
                                                        hr,
                                                        {"A": A, "V": V},
                                                    ),
                                                    va,
                                                    vz,
                                                    vn,
                                                    vs,
                                                ),
                                                hm,
                                            ),
                                            _app(w_tail, t0),
                                        )
                                    )
                                ctx.rewrite(ht0)
                                ctx.rewrite(ctx.spec(hrid, lin_comb(va, vz, vs, k0, c_vh, u0)))
                                ctx.rewrite(
                                    ctx.spec(
                                        ctx.mp(
                                            ctx.spec(
                                                _use_ring(
                                                    ctx, s, lin_comb_smul, hr, {"A": A, "V": V}
                                                ),
                                                va,
                                                vz,
                                                vn,
                                                vs,
                                            ),
                                            hm,
                                        ),
                                        k0,
                                        fl.neg(cinv),
                                        c0,
                                        u0,
                                    )
                                )
                                ctx.apply(
                                    _spec(
                                        ctx,
                                        lin_comb_congr,
                                        va,
                                        vz,
                                        vs,
                                        k0,
                                        c_vh,
                                        Lam(i, fl.mul(fl.neg(cinv), _app(c0, i))),
                                        u0,
                                        u0,
                                        sorts={"A": A, "V": V},
                                    )
                                )
                                i0 = ctx.intro()
                                hi_lt = ctx.intro()
                                ctx.split()
                                with ctx.focus():
                                    ctx.exact(
                                        ctx.mp(
                                            _spec(
                                                ctx,
                                                P.ite_nat_le_true,
                                                N.succ(i0),
                                                k0,
                                                fl.mul(fl.neg(cinv), _app(c0, i0)),
                                                fl.zero,
                                                sorts={"A": A},
                                            ),
                                            hi_lt,
                                        )
                                    )
                                with ctx.focus():
                                    ctx.rfl()
                            # From lc + c0(k0)·v_head = 0_V → -(c0(k0)·v_head) = lc → (-cinv)·lc = v_head
                            lc_v = lin_comb(va, vz, vs, k0, c0, u0)
                            cv = _app2(vs, _app(c0, k0), v_head)
                            h_lc_neg = _cg_cancel_left(
                                ctx,
                                va,
                                vz,
                                vn,
                                hcg,
                                cv,
                                lc_v,
                                _app(vn, cv),
                                ctx.trans(
                                    ctx.trans(ctx.spec(ctx.and_right(hcg), cv, lc_v), hcz_exp),
                                    ctx.symm(ctx.spec(hinv_r, cv)),
                                ),
                            )
                            hcinv_mul = ctx.trans(
                                ctx.ring_eq(
                                    fl.mul(fl.neg(cinv), fl.neg(_app(c0, k0))),
                                    fl.mul(_app(c0, k0), cinv),
                                    using=hr,
                                ),
                                ctx.mp(ctx.spec(hinv, _app(c0, k0)), hne_k),
                            )
                            ctx.exact(
                                ctx.symm(
                                    chain(
                                        ctx,
                                        hcomb,
                                        ctx.congr(
                                            h_lc_neg,
                                            (Var("_v", V), _app2(vs, fl.neg(cinv), Var("_v", V))),
                                        ),
                                        ctx.congr(
                                            ctx.symm(
                                                ctx.spec(
                                                    ctx.mp(
                                                        ctx.spec(
                                                            _use_ring(
                                                                ctx,
                                                                s,
                                                                smul_neg_scalar,
                                                                hr,
                                                                {"A": A, "V": V},
                                                            ),
                                                            va,
                                                            vz,
                                                            vn,
                                                            vs,
                                                        ),
                                                        hm,
                                                    ),
                                                    _app(c0, k0),
                                                    v_head,
                                                )
                                            ),
                                            (Var("_v", V), _app2(vs, fl.neg(cinv), Var("_v", V))),
                                        ),
                                        ctx.symm(
                                            ctx.spec(
                                                hmul, fl.neg(cinv), fl.neg(_app(c0, k0)), v_head
                                            )
                                        ),
                                        ctx.congr(
                                            hcinv_mul,
                                            (Var("_r", A), _app2(vs, Var("_r", A), v_head)),
                                        ),
                                        ctx.spec(hone, v_head),
                                    )
                                )
                            )
                        ctx.exact(ctx.absurd(ctx.mp(hnotin, hin_bad), Eq(_app(c0, k0), fl.zero)))
                # Now lin_comb(k0, c0, u0) = 0_V
                hlc_z = chain(
                    ctx,
                    ctx.symm(ctx.spec(hrid, lin_comb(va, vz, vs, k0, c0, u0))),
                    ctx.congr(
                        ctx.symm(
                            ctx.trans(
                                ctx.congr(hck_z, (Var("_r", A), _app2(vs, Var("_r", A), v_head))),
                                ctx.spec(
                                    ctx.mp(
                                        ctx.spec(
                                            _use_ring(
                                                ctx, s, smul_zero_scalar, hr, {"A": A, "V": V}
                                            ),
                                            va,
                                            vz,
                                            vn,
                                            vs,
                                        ),
                                        hm,
                                    ),
                                    v_head,
                                ),
                            )
                        ),
                        (Var("_v", V), _app2(va, lin_comb(va, vz, vs, k0, c0, u0), Var("_v", V))),
                    ),
                    hcz_exp,
                )
                i0 = ctx.intro()
                hi_lts = ctx.intro()
                hi_le = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, i0, k0), hi_lts)
                hi_lt, hi_eq = ctx.cases(ctx.mp(_spec(ctx, NO.le_lt_or_eq, i0, k0), hi_le))
                with ctx.focus():
                    ctx.exact(ctx.mp(ctx.spec(ctx.mp(ctx.spec(hind, c0), hlc_z), i0), hi_lt))
                with ctx.focus():
                    ctx.rewrite(hi_eq)
                    ctx.exact(hck_z)

            # cc_ext spans V (pointwise equal to cc_full!)
            hspan_ext = ctx.have(is_spanning(A, va, vz, vs, N.add(N.succ(k0), r0), cc_ext))
            with ctx.focus():
                vx = ctx.intro()
                cx, hcx = ctx.obtain(ctx.spec(hspan, vx))
                ctx.exists(cx)
                hpre = ctx.have(
                    ForAll(
                        i,
                        NO.lt(i, N.add(k0, N.succ(r0)))
                        >> And(Eq(_app(cx, i), _app(cx, i)), Eq(_app(cc_full, i), _app(cc_ext, i))),
                    )
                )
                with ctx.focus():
                    i0 = ctx.intro()
                    hi_lt = ctx.intro()
                    ctx.exact(
                        ctx.and_intro(ctx.refl(_app(cx, i0)), ctx.mp(ctx.spec(hcc_eq, i0), hi_lt))
                    )
                ctx.exact(
                    chain(
                        ctx,
                        hcx,
                        ctx.mp(
                            _spec(
                                ctx,
                                lin_comb_congr,
                                va,
                                vz,
                                vs,
                                N.add(k0, N.succ(r0)),
                                cx,
                                cx,
                                cc_full,
                                cc_ext,
                                sorts={"A": A, "V": V},
                            ),
                            hpre,
                        ),
                        ctx.congr(
                            hadd_eq,
                            (Var("_x", Nat), lin_comb(va, vz, vs, Var("_x", Nat), cx, cc_ext)),
                        ),
                    )
                )

            # Apply IH to (S(k0), u_ext, w_tail)
            d0, hd_ex = ctx.obtain(
                ctx.mp(ctx.mp(ctx.spec(ih, N.succ(k0), u_ext, w_tail), hind_ext), hspan_ext)
            )
            ext0, hext_basis = ctx.obtain(hd_ex)
            ext_final = seq_cons(V, v_head, ext0)
            cc_ih = seq_concat(V, N.succ(k0), u_ext, ext0)
            cc_fin = seq_concat(V, k0, u0, ext_final)
            hadd_d = ctx.trans(
                _spec(ctx, N.add_succ, k0, d0), ctx.symm(_spec(ctx, N.succ_add, k0, d0))
            )
            # cc_fin and cc_ih agree on all i < k0 + S(d0)
            hfin_eq = ctx.have(
                ForAll(i, NO.lt(i, N.add(k0, N.succ(d0))) >> Eq(_app(cc_fin, i), _app(cc_ih, i)))
            )
            with ctx.focus():
                i0 = ctx.intro()
                ctx.intro()
                tag_v = _sort_tag(V)
                _mv, _ihv = Var(f"_cm_{tag_v}", Nat), Var(f"_cih_{tag_v}", V)
                step_c = Lam([_mv, _ihv], _app(ext0, _mv))
                h1, h2 = ctx.cases(_spec(ctx, NO.le_total, N.succ(i0), k0))
                with ctx.focus():  # i0 < k0
                    hi_ne = ctx.have(_ne(i0, k0))
                    with ctx.focus():
                        he = ctx.intro()
                        ctx.exact(
                            ctx.mp(
                                _spec(ctx, NO.lt_irrefl, k0),
                                ctx.subst(he, h1, (Var("_x", Nat), NO.lt(Var("_x", Nat), k0))),
                            )
                        )
                    h1_s = ctx.mp(
                        ctx.mp(_spec(ctx, NO.le_trans, N.succ(i0), k0, N.succ(k0)), h1),
                        _le_succ(ctx, k0),
                    )
                    ctx.rewrite(
                        ctx.mp(
                            _spec(
                                ctx,
                                P.ite_nat_le_true,
                                N.succ(i0),
                                k0,
                                _app(u0, i0),
                                _app(ext_final, M.sub(i0, k0)),
                                sorts={"A": V},
                            ),
                            h1,
                        )
                    )
                    ctx.rewrite(
                        ctx.mp(
                            _spec(
                                ctx,
                                P.ite_nat_le_true,
                                N.succ(i0),
                                N.succ(k0),
                                _app(u_ext, i0),
                                _app(ext0, M.sub(i0, N.succ(k0))),
                                sorts={"A": V},
                            ),
                            h1_s,
                        )
                    )
                    ctx.exact(ctx.symm(_ite_ne(ctx, V, i0, k0, v_head, _app(u0, i0), hi_ne)))
                with ctx.focus():
                    hlt_ki, heq_ki = ctx.cases(
                        ctx.mp(_spec(ctx, NO.le_lt_or_eq, k0, N.succ(i0)), h2)
                    )
                    with ctx.focus():
                        hk_le_i = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, k0, i0), hlt_ki)
                        hlt_i, heq_i = ctx.cases(
                            ctx.mp(_spec(ctx, NO.le_lt_or_eq, k0, i0), hk_le_i)
                        )
                        with ctx.focus():  # S(k0) ≤ i0
                            ctx.rewrite(
                                ctx.mp(
                                    _spec(
                                        ctx,
                                        P.ite_nat_le_false,
                                        N.succ(i0),
                                        k0,
                                        _app(u0, i0),
                                        _app(ext_final, M.sub(i0, k0)),
                                        sorts={"A": V},
                                    ),
                                    hlt_ki,
                                )
                            )
                            ctx.rewrite(
                                ctx.mp(
                                    _spec(
                                        ctx,
                                        P.ite_nat_le_false,
                                        N.succ(i0),
                                        N.succ(k0),
                                        _app(u_ext, i0),
                                        _app(ext0, M.sub(i0, N.succ(k0))),
                                        sorts={"A": V},
                                    ),
                                    ctx.mp(_spec(ctx, NO.succ_le_succ, N.succ(k0), i0), hlt_i),
                                )
                            )
                            u_d, hu_d = ctx.obtain(hlt_i)
                            hsub1 = ctx.trans(
                                ctx.congr(
                                    ctx.trans(ctx.symm(hu_d), _spec(ctx, N.succ_add, k0, u_d)),
                                    (Var("_x", Nat), M.sub(Var("_x", Nat), k0)),
                                ),
                                ctx.trans(
                                    ctx.congr(
                                        ctx.symm(_spec(ctx, N.add_succ, k0, u_d)),
                                        (Var("_x", Nat), M.sub(Var("_x", Nat), k0)),
                                    ),
                                    _spec(ctx, M.add_sub_cancel_left, N.succ(u_d), k0),
                                ),
                            )
                            hsub2 = ctx.trans(
                                ctx.congr(
                                    ctx.symm(hu_d),
                                    (Var("_x", Nat), M.sub(Var("_x", Nat), N.succ(k0))),
                                ),
                                _spec(ctx, M.add_sub_cancel_left, u_d, N.succ(k0)),
                            )
                            ctx.rewrite(hsub1)
                            ctx.rewrite(hsub2)
                            ctx.exact(
                                _spec(ctx, _nat_rec_succ, v_head, step_c, u_d, sorts={"R": V})
                            )
                        with ctx.focus():  # k0 = i0
                            ctx.rewrite(heq_i, reverse=True)
                            ctx.rewrite(
                                ctx.mp(
                                    _spec(
                                        ctx,
                                        P.ite_nat_le_false,
                                        N.succ(k0),
                                        k0,
                                        _app(u0, k0),
                                        _app(ext_final, M.sub(k0, k0)),
                                        sorts={"A": V},
                                    ),
                                    _spec(ctx, NO.lt_succ, k0),
                                )
                            )
                            ctx.rewrite(_spec(ctx, M.sub_self, k0))
                            ctx.rewrite(_spec(ctx, _nat_rec_zero, v_head, step_c, sorts={"R": V}))
                            ctx.rewrite(
                                ctx.mp(
                                    _spec(
                                        ctx,
                                        P.ite_nat_le_true,
                                        N.succ(k0),
                                        N.succ(k0),
                                        _app(u_ext, k0),
                                        _app(ext0, M.sub(k0, N.succ(k0))),
                                        sorts={"A": V},
                                    ),
                                    _spec(ctx, NO.le_refl, N.succ(k0)),
                                )
                            )
                            ctx.exact(
                                ctx.symm(
                                    _ite_eq(ctx, V, k0, k0, v_head, _app(u0, k0), ctx.refl(k0))
                                )
                            )
                    with ctx.focus():
                        h_le = ctx.have(NO.le(N.succ(i0), k0))
                        with ctx.focus():
                            ctx.exists(N.zero)
                            ctx.exact(
                                ctx.trans(_spec(ctx, N.add_zero, N.succ(i0)), ctx.symm(heq_ki))
                            )
                        hi_ne = ctx.have(_ne(i0, k0))
                        with ctx.focus():
                            he = ctx.intro()
                            ctx.exact(
                                ctx.mp(
                                    _spec(ctx, NO.lt_irrefl, k0),
                                    ctx.subst(
                                        he, h_le, (Var("_x", Nat), NO.lt(Var("_x", Nat), k0))
                                    ),
                                )
                            )
                        h1_s = ctx.mp(
                            ctx.mp(_spec(ctx, NO.le_trans, N.succ(i0), k0, N.succ(k0)), h_le),
                            _le_succ(ctx, k0),
                        )
                        ctx.rewrite(
                            ctx.mp(
                                _spec(
                                    ctx,
                                    P.ite_nat_le_true,
                                    N.succ(i0),
                                    k0,
                                    _app(u0, i0),
                                    _app(ext_final, M.sub(i0, k0)),
                                    sorts={"A": V},
                                ),
                                h_le,
                            )
                        )
                        ctx.rewrite(
                            ctx.mp(
                                _spec(
                                    ctx,
                                    P.ite_nat_le_true,
                                    N.succ(i0),
                                    N.succ(k0),
                                    _app(u_ext, i0),
                                    _app(ext0, M.sub(i0, N.succ(k0))),
                                    sorts={"A": V},
                                ),
                                h1_s,
                            )
                        )
                        ctx.exact(ctx.symm(_ite_ne(ctx, V, i0, k0, v_head, _app(u0, i0), hi_ne)))

            ctx.exists(N.succ(d0))
            ctx.exists(ext_final)
            ctx.split()
            with ctx.focus():  # linear independence of cc_fin
                c0 = ctx.intro()
                hcz = ctx.intro()
                hpre = ctx.have(
                    ForAll(
                        i,
                        NO.lt(i, N.add(k0, N.succ(d0)))
                        >> And(Eq(_app(c0, i), _app(c0, i)), Eq(_app(cc_fin, i), _app(cc_ih, i))),
                    )
                )
                with ctx.focus():
                    i0 = ctx.intro()
                    hi_lt = ctx.intro()
                    ctx.exact(
                        ctx.and_intro(ctx.refl(_app(c0, i0)), ctx.mp(ctx.spec(hfin_eq, i0), hi_lt))
                    )
                hcz_ih = chain(
                    ctx,
                    ctx.congr(
                        ctx.symm(hadd_d),
                        (Var("_x", Nat), lin_comb(va, vz, vs, Var("_x", Nat), c0, cc_ih)),
                    ),
                    ctx.symm(
                        ctx.mp(
                            _spec(
                                ctx,
                                lin_comb_congr,
                                va,
                                vz,
                                vs,
                                N.add(k0, N.succ(d0)),
                                c0,
                                c0,
                                cc_fin,
                                cc_ih,
                                sorts={"A": A, "V": V},
                            ),
                            hpre,
                        )
                    ),
                    hcz,
                )
                i0 = ctx.intro()
                hi_lt = ctx.intro()
                hi_lt_ih = ctx.subst(hadd_d, hi_lt, (Var("_x", Nat), NO.lt(i0, Var("_x", Nat))))
                ctx.exact(
                    ctx.mp(
                        ctx.spec(ctx.mp(ctx.spec(ctx.and_left(hext_basis), c0), hcz_ih), i0),
                        hi_lt_ih,
                    )
                )
            with ctx.focus():  # spanning of cc_fin
                vx = ctx.intro()
                cx, hcx = ctx.obtain(ctx.spec(ctx.and_right(hext_basis), vx))
                ctx.exists(cx)
                hpre = ctx.have(
                    ForAll(
                        i,
                        NO.lt(i, N.add(k0, N.succ(d0)))
                        >> And(Eq(_app(cx, i), _app(cx, i)), Eq(_app(cc_fin, i), _app(cc_ih, i))),
                    )
                )
                with ctx.focus():
                    i0 = ctx.intro()
                    hi_lt = ctx.intro()
                    ctx.exact(
                        ctx.and_intro(ctx.refl(_app(cx, i0)), ctx.mp(ctx.spec(hfin_eq, i0), hi_lt))
                    )
                ctx.exact(
                    chain(
                        ctx,
                        hcx,
                        ctx.congr(
                            ctx.symm(hadd_d),
                            (Var("_x", Nat), lin_comb(va, vz, vs, Var("_x", Nat), cx, cc_ih)),
                        ),
                        ctx.symm(
                            ctx.mp(
                                _spec(
                                    ctx,
                                    lin_comb_congr,
                                    va,
                                    vz,
                                    vs,
                                    N.add(k0, N.succ(d0)),
                                    cx,
                                    cx,
                                    cc_fin,
                                    cc_ih,
                                    sorts={"A": A, "V": V},
                                ),
                                hpre,
                            )
                        ),
                    )
                )


@linalg.theorem
def indep_extend_to_basis() -> Prop:
    """In a finitely spanned vector space, any finite linearly independent sequence `u[0..k-1]`
    extends to a basis `seq_concat(k, u, ext)` of size `k + r`."""
    ext = Var("ext", Fun(Nat, V))
    r_n = Var("r_n", Nat)
    return F.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul],
            is_vector_space(*_fops(F), v_add, v_zero, v_neg, v_smul)
            >> ForAll(
                [k, n, u_seq, w_seq],
                is_lin_indep(F.zero, v_add, v_zero, v_smul, k, u_seq)
                >> (
                    is_spanning(A, v_add, v_zero, v_smul, n, w_seq)
                    >> Exists(
                        r_n,
                        Exists(
                            ext,
                            is_basis(
                                F.zero,
                                v_add,
                                v_zero,
                                v_smul,
                                N.add(k, r_n),
                                seq_concat(V, k, u_seq, ext),
                            ),
                        ),
                    )
                ),
            ),
        )
    )


@linalg.proof(indep_extend_to_basis)
def _prove_indep_extend_to_basis(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    va, vz, vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hvs = ctx.intro()
    k0, n0, u0, w0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hind, hspan = ctx.intro(), ctx.intro()
    hst = ctx.mp(
        ctx.mp(
            ctx.spec(
                ctx.mp(
                    ctx.spec(
                        ctx.mp(_spec(ctx, steinitz_exchange, *fl.ops, sorts={"A": A, "V": V}), hf),
                        va,
                        vz,
                        vn,
                        vs,
                    ),
                    hvs,
                ),
                k0,
                n0,
                u0,
                w0,
            ),
            hind,
        ),
        hspan,
    )
    hk_le = ctx.and_left(hst)
    w1, hw1_pair = ctx.obtain(ctx.and_right(hst))
    hw1_span, hw1_eq = ctx.and_left(hw1_pair), ctx.and_right(hw1_pair)
    d0, hd0 = ctx.obtain(hk_le)  # k0 + d0 = n0
    rest = Lam(t, _app(w1, N.add(k0, t)))
    # seq_concat(k0, u0, rest) agrees with w1 on i < k0 + d0 = n0, so it spans V!
    hspan_cc = ctx.have(is_spanning(A, va, vz, vs, N.add(k0, d0), seq_concat(V, k0, u0, rest)))
    with ctx.focus():
        vx = ctx.intro()
        cx, hcx = ctx.obtain(ctx.spec(hw1_span, vx))
        ctx.exists(cx)
        hpre = ctx.have(
            ForAll(
                i,
                NO.lt(i, N.add(k0, d0))
                >> And(
                    Eq(_app(cx, i), _app(cx, i)),
                    Eq(_app(w1, i), _app(seq_concat(V, k0, u0, rest), i)),
                ),
            )
        )
        with ctx.focus():
            i0 = ctx.intro()
            ctx.intro()
            ctx.split()
            with ctx.focus():
                ctx.rfl()
            with ctx.focus():
                h1, h2 = ctx.cases(_spec(ctx, NO.le_total, N.succ(i0), k0))
                with ctx.focus():
                    ctx.rewrite(
                        ctx.mp(
                            _spec(
                                ctx,
                                P.ite_nat_le_true,
                                N.succ(i0),
                                k0,
                                _app(u0, i0),
                                _app(rest, M.sub(i0, k0)),
                                sorts={"A": V},
                            ),
                            h1,
                        )
                    )
                    ctx.exact(ctx.mp(ctx.spec(hw1_eq, i0), h1))
                with ctx.focus():
                    hlt_ki, heq_ki = ctx.cases(
                        ctx.mp(_spec(ctx, NO.le_lt_or_eq, k0, N.succ(i0)), h2)
                    )
                    with ctx.focus():
                        hk_le_i = ctx.mp(_spec(ctx, NO.le_of_succ_le_succ, k0, i0), hlt_ki)
                        ctx.rewrite(
                            ctx.mp(
                                _spec(
                                    ctx,
                                    P.ite_nat_le_false,
                                    N.succ(i0),
                                    k0,
                                    _app(u0, i0),
                                    _app(rest, M.sub(i0, k0)),
                                    sorts={"A": V},
                                ),
                                hlt_ki,
                            )
                        )
                        ctx.rewrite(_spec(ctx, N.add_comm, k0, M.sub(i0, k0)))
                        ctx.rewrite(ctx.mp(_spec(ctx, M.sub_add_cancel, k0, i0), hk_le_i))
                        ctx.rfl()
                    with ctx.focus():
                        h_le = ctx.have(NO.le(N.succ(i0), k0))
                        with ctx.focus():
                            ctx.exists(N.zero)
                            ctx.exact(
                                ctx.trans(_spec(ctx, N.add_zero, N.succ(i0)), ctx.symm(heq_ki))
                            )
                        ctx.rewrite(
                            ctx.mp(
                                _spec(
                                    ctx,
                                    P.ite_nat_le_true,
                                    N.succ(i0),
                                    k0,
                                    _app(u0, i0),
                                    _app(rest, M.sub(i0, k0)),
                                    sorts={"A": V},
                                ),
                                h_le,
                            )
                        )
                        ctx.exact(ctx.mp(ctx.spec(hw1_eq, i0), h_le))
        ctx.exact(
            chain(
                ctx,
                hcx,
                ctx.congr(
                    ctx.symm(hd0), (Var("_x", Nat), lin_comb(va, vz, vs, Var("_x", Nat), cx, w1))
                ),
                ctx.mp(
                    _spec(
                        ctx,
                        lin_comb_congr,
                        va,
                        vz,
                        vs,
                        N.add(k0, d0),
                        cx,
                        cx,
                        w1,
                        seq_concat(V, k0, u0, rest),
                        sorts={"A": A, "V": V},
                    ),
                    hpre,
                ),
            )
        )
    ctx.exact(
        ctx.mp(
            ctx.mp(
                ctx.spec(
                    ctx.mp(
                        ctx.spec(
                            ctx.mp(
                                _spec(ctx, indep_extend_bounded, *fl.ops, sorts={"A": A, "V": V}),
                                hf,
                            ),
                            va,
                            vz,
                            vn,
                            vs,
                        ),
                        hvs,
                    ),
                    d0,
                    k0,
                    u0,
                    rest,
                ),
                hind,
            ),
            hspan_cc,
        )
    )


@linalg.theorem
def rank_nullity() -> Prop:
    """Rank-Nullity Theorem: given a linear map `T : V → W` over a field `F`, a finite basis
    `b_V` of `V` of size `n`, and a finite basis `b_K` of `ker(T)` of size `k`, there exist
    `r : Nat` and `b_im : Nat → W` such that `k + r = n` and `b_im` is a basis of `im(T)`."""
    r_n = Var("r_n", Nat)
    b_im = Var("b_im", Fun(Nat, W))
    return F.forall(
        ForAll(
            [v_add, v_zero, v_neg, v_smul, w_add, w_zero, w_neg, w_smul, T_map],
            is_vector_space(*_fops(F), v_add, v_zero, v_neg, v_smul)
            >> (
                is_vector_space(*_fops(F), w_add, w_zero, w_neg, w_smul)
                >> (
                    is_linear_map(A, v_add, v_smul, w_add, w_smul, T_map)
                    >> ForAll(
                        [n, k, w_seq, u_seq],
                        is_basis(F.zero, v_add, v_zero, v_smul, n, w_seq)
                        >> (
                            is_basis_of(
                                F.zero, v_add, v_zero, v_smul, lin_ker(V, w_zero, T_map), k, u_seq
                            )
                            >> Exists(
                                r_n,
                                Exists(
                                    b_im,
                                    And(
                                        Eq(N.add(k, r_n), n),
                                        is_basis_of(
                                            F.zero,
                                            w_add,
                                            w_zero,
                                            w_smul,
                                            lin_im(V, W, T_map),
                                            r_n,
                                            b_im,
                                        ),
                                    ),
                                ),
                            )
                        ),
                    )
                )
            ),
        )
    )


@linalg.proof(rank_nullity)
def _prove_rank_nullity(ctx: ProofContext) -> None:
    fl, hf = FL._open(ctx, Field, A)
    hr = ctx.and_left(hf)
    s = CommRing(A, fl.add, fl.mul, fl.zero, fl.one, fl.neg)
    va, vz, vn, vs = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    wa, wz, wn, ws = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    t0 = ctx.intro()
    hvsv, hvsw, hlin = ctx.intro(), ctx.intro(), ctx.intro()
    hmv, hmw = ctx.and_right(hvsv), ctx.and_right(hvsw)
    _, hcg_v, *_ = _mod_parts(ctx, hmv)
    _, hcg_w, *_ = _mod_parts(ctx, hmw)
    hmon_w = ctx.and_left(_cg_cm(ctx, hcg_w))
    hlid_w = ctx.and_right(ctx.and_left(hmon_w))
    ctx.and_right(ctx.and_left(hcg_v))

    n0, k0, b_v, b_k = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hb_v, hb_k = ctx.intro(), ctx.intro()
    hbk_ind = ctx.and_left(hb_k)
    hbk_in_ker = ctx.and_left(ctx.and_right(hb_k))
    hbk_span_ker = ctx.and_right(ctx.and_right(hb_k))

    # Extend b_k to a basis seq_concat(k0, b_k, ext) of V of size k0 + r0
    r0, hr_ex = ctx.obtain(
        ctx.mp(
            ctx.mp(
                ctx.spec(
                    ctx.mp(
                        ctx.spec(
                            ctx.mp(
                                _spec(ctx, indep_extend_to_basis, *fl.ops, sorts={"A": A, "V": V}),
                                hf,
                            ),
                            va,
                            vz,
                            vn,
                            vs,
                        ),
                        hvsv,
                    ),
                    k0,
                    n0,
                    b_k,
                    b_v,
                ),
                hbk_ind,
            ),
            ctx.and_right(hb_v),
        )
    )
    ext, hext_basis = ctx.obtain(hr_ex)
    cc_b = seq_concat(V, k0, b_k, ext)
    # By basis_card_unique, k0 + r0 = n0
    hkr_eq_n = ctx.mp(
        ctx.mp(
            ctx.spec(
                ctx.mp(
                    ctx.spec(
                        ctx.mp(_spec(ctx, basis_card_unique, *fl.ops, sorts={"A": A, "V": V}), hf),
                        va,
                        vz,
                        vn,
                        vs,
                    ),
                    hvsv,
                ),
                N.add(k0, r0),
                n0,
                cc_b,
                b_v,
            ),
            hext_basis,
        ),
        hb_v,
    )

    b_im_t = Lam(i, _app(t0, _app(ext, i)))
    ht_lc = ctx.mp(
        ctx.mp(
            ctx.mp(
                ctx.spec(
                    _use_ring(ctx, s, linear_map_lin_comb, hr, {"A": A, "V": V, "W": W}),
                    va,
                    vz,
                    vn,
                    vs,
                    wa,
                    wz,
                    wn,
                    ws,
                    t0,
                ),
                hmv,
            ),
            hmw,
        ),
        hlin,
    )

    ctx.exists(r0)
    ctx.exists(b_im_t)
    ctx.split()
    with ctx.focus():
        ctx.exact(hkr_eq_n)
    with ctx.focus():  # is_basis_of(im(T), r0, b_im_t)
        ctx.split()
        with ctx.focus():  # linear independence of T(ext[0..r0-1])
            c0 = ctx.intro()
            hcz = ctx.intro()
            # T(lin_comb(r0, c0, ext)) = lin_comb(r0, c0, b_im_t) = 0_W → lin_comb(r0, c0, ext) ∈ ker(T)
            v_comb = lin_comb(va, vz, vs, r0, c0, ext)
            hin_ker = ctx.trans(ctx.spec(ht_lc, r0, c0, ext), hcz)
            d0, hd0 = ctx.obtain(ctx.mp(ctx.spec(hbk_span_ker, v_comb), hin_ker))
            # v_comb = lin_comb(k0, d0, b_k) → lin_comb(k0 + r0, seq_concat(k0, -d0, c0), cc_b) = 0_V
            c_all = seq_concat(A, k0, Lam(i, fl.neg(_app(d0, i))), c0)
            hall_z = ctx.have(Eq(lin_comb(va, vz, vs, N.add(k0, r0), c_all, cc_b), vz))
            with ctx.focus():
                ctx.rewrite(
                    ctx.spec(
                        ctx.mp(
                            ctx.spec(
                                _use_ring(ctx, s, lin_comb_concat, hr, {"A": A, "V": V}),
                                va,
                                vz,
                                vn,
                                vs,
                            ),
                            hmv,
                        ),
                        k0,
                        r0,
                        c_all,
                        b_k,
                        ext,
                    )
                )
                # Left part = lin_comb(k0, -d0, b_k) = (-1) · lin_comb(k0, d0, b_k) = -(v_comb)
                hleft = ctx.have(Eq(lin_comb(va, vz, vs, k0, c_all, b_k), _app(vn, v_comb)))
                with ctx.focus():
                    h1 = ctx.have(
                        Eq(
                            lin_comb(va, vz, vs, k0, c_all, b_k),
                            lin_comb(
                                va, vz, vs, k0, Lam(i, fl.mul(fl.neg(fl.one), _app(d0, i))), b_k
                            ),
                        )
                    )
                    with ctx.focus():
                        ctx.apply(
                            _spec(
                                ctx,
                                lin_comb_congr,
                                va,
                                vz,
                                vs,
                                k0,
                                c_all,
                                Lam(i, fl.mul(fl.neg(fl.one), _app(d0, i))),
                                b_k,
                                b_k,
                                sorts={"A": A, "V": V},
                            )
                        )
                        i0 = ctx.intro()
                        hi_lt = ctx.intro()
                        ctx.split()
                        with ctx.focus():
                            ctx.rewrite(
                                ctx.mp(
                                    _spec(
                                        ctx,
                                        P.ite_nat_le_true,
                                        N.succ(i0),
                                        k0,
                                        fl.neg(_app(d0, i0)),
                                        _app(c0, M.sub(i0, k0)),
                                        sorts={"A": A},
                                    ),
                                    hi_lt,
                                )
                            )
                            ctx.ring(using=hr)
                        with ctx.focus():
                            ctx.rfl()
                    _, _, _, _, _, hone_v = _mod_parts(ctx, hmv)
                    ctx.exact(
                        chain(
                            ctx,
                            h1,
                            ctx.symm(
                                ctx.spec(
                                    ctx.mp(
                                        ctx.spec(
                                            _use_ring(ctx, s, lin_comb_smul, hr, {"A": A, "V": V}),
                                            va,
                                            vz,
                                            vn,
                                            vs,
                                        ),
                                        hmv,
                                    ),
                                    k0,
                                    fl.neg(fl.one),
                                    d0,
                                    b_k,
                                )
                            ),
                            ctx.congr(
                                ctx.symm(hd0),
                                (Var("_v", V), _app2(vs, fl.neg(fl.one), Var("_v", V))),
                            ),
                            ctx.spec(
                                ctx.mp(
                                    ctx.spec(
                                        _use_ring(ctx, s, smul_neg_scalar, hr, {"A": A, "V": V}),
                                        va,
                                        vz,
                                        vn,
                                        vs,
                                    ),
                                    hmv,
                                ),
                                fl.one,
                                v_comb,
                            ),
                            ctx.congr(
                                ctx.spec(hone_v, v_comb), (Var("_v", V), _app(vn, Var("_v", V)))
                            ),
                        )
                    )
                # Right part = lin_comb(r0, c0, ext) = v_comb
                hright = ctx.have(
                    Eq(lin_comb(va, vz, vs, r0, Lam(t, _app(c_all, N.add(k0, t))), ext), v_comb)
                )
                with ctx.focus():
                    ctx.apply(
                        _spec(
                            ctx,
                            lin_comb_congr,
                            va,
                            vz,
                            vs,
                            r0,
                            Lam(t, _app(c_all, N.add(k0, t))),
                            c0,
                            ext,
                            ext,
                            sorts={"A": A, "V": V},
                        )
                    )
                    t_idx = ctx.intro()
                    ctx.intro()
                    ctx.split()
                    with ctx.focus():
                        hk_lt = ctx.have(NO.lt(k0, N.succ(N.add(k0, t_idx))))
                        with ctx.focus():
                            ctx.exists(t_idx)
                            ctx.ring()
                        ctx.rewrite(
                            ctx.mp(
                                _spec(
                                    ctx,
                                    P.ite_nat_le_false,
                                    N.succ(N.add(k0, t_idx)),
                                    k0,
                                    fl.neg(_app(d0, N.add(k0, t_idx))),
                                    _app(c0, M.sub(N.add(k0, t_idx), k0)),
                                    sorts={"A": A},
                                ),
                                hk_lt,
                            )
                        )
                        ctx.rewrite(_spec(ctx, M.add_sub_cancel_left, t_idx, k0))
                        ctx.rfl()
                    with ctx.focus():
                        ctx.rfl()
                ctx.rewrite(hleft)
                ctx.rewrite(hright)
                hinv_l_v = ctx.and_right(ctx.and_left(ctx.and_left(hcg_v)))
                ctx.exact(ctx.spec(hinv_l_v, v_comb))
            # By linear independence of cc_b, c_all(k0 + j0) = c0(j0) = 0 for all j0 < r0!
            j0 = ctx.intro()
            hj_lt = ctx.intro()
            hkj_lt = ctx.have(NO.lt(N.add(k0, j0), N.add(k0, r0)))
            with ctx.focus():
                u_d, hu_d = ctx.obtain(hj_lt)
                ctx.exists(u_d)
                ctx.rewrite(hu_d, reverse=True)
                ctx.ring()
            hcall_z = ctx.mp(
                ctx.spec(ctx.mp(ctx.spec(ctx.and_left(hext_basis), c_all), hall_z), N.add(k0, j0)),
                hkj_lt,
            )
            hk_lt = ctx.have(NO.lt(k0, N.succ(N.add(k0, j0))))
            with ctx.focus():
                ctx.exists(j0)
                ctx.ring()
            ctx.exact(
                chain(
                    ctx,
                    ctx.congr(
                        ctx.symm(_spec(ctx, M.add_sub_cancel_left, j0, k0)),
                        (Var("_x", Nat), _app(c0, Var("_x", Nat))),
                    ),
                    ctx.symm(
                        ctx.mp(
                            _spec(
                                ctx,
                                P.ite_nat_le_false,
                                N.succ(N.add(k0, j0)),
                                k0,
                                fl.neg(_app(d0, N.add(k0, j0))),
                                _app(c0, M.sub(N.add(k0, j0), k0)),
                                sorts={"A": A},
                            ),
                            hk_lt,
                        )
                    ),
                    hcall_z,
                )
            )
        with ctx.focus():  # spans_set(im(T), r0, b_im_t)
            ctx.split()
            with ctx.focus():  # ∀i < r0. b_im_t(i) ∈ im(T)
                i0 = ctx.intro()
                ctx.intro()
                ctx.exists(_app(ext, i0))
                ctx.rfl()
            with ctx.focus():  # ∀w ∈ im(T). w ∈ span(r0, b_im_t)
                ctx.intro()
                hw_im = ctx.intro()
                vx, hvx = ctx.obtain(hw_im)  # T(vx) = w0
                cx, hcx = ctx.obtain(ctx.spec(ctx.and_right(hext_basis), vx))
                c_im = Lam(t, _app(cx, N.add(k0, t)))
                ctx.exists(c_im)
                # T(vx) = T(lin_comb(k0, cx, b_k)) + T(lin_comb(r0, c_im, ext)) = 0_W + lin_comb(r0, c_im, b_im_t)
                ht_ker_z = ctx.have(Eq(_app(t0, lin_comb(va, vz, vs, k0, cx, b_k)), wz))
                with ctx.focus():
                    ctx.rewrite(ctx.spec(ht_lc, k0, cx, b_k))
                    fk = Lam(
                        Var("_ci", Nat),
                        _app2(ws, _app(cx, Var("_ci", Nat)), _app(t0, _app(b_k, Var("_ci", Nat)))),
                    )
                    ctx.apply(
                        ctx.spec(
                            ctx.mp(_spec(ctx, P.bigop_eq_id, wa, wz, sorts={"A": W}), hmon_w),
                            fk,
                            range_list(k0),
                        )
                    )
                    i0 = ctx.intro()
                    hi_mem = ctx.intro()
                    hi_lt = ctx.mp(ctx.and_left(_spec(ctx, mem_range_iff, k0, i0)), hi_mem)
                    ctx.rewrite(ctx.mp(ctx.spec(hbk_in_ker, i0), hi_lt))
                    ctx.exact(
                        ctx.spec(
                            ctx.mp(
                                ctx.spec(
                                    _use_ring(ctx, s, smul_zero_vec, hr, {"A": A, "V": W}),
                                    wa,
                                    wz,
                                    wn,
                                    ws,
                                ),
                                hmw,
                            ),
                            _app(cx, i0),
                        )
                    )
                ctx.exact(
                    chain(
                        ctx,
                        ctx.symm(hvx),
                        ctx.congr(hcx, (Var("_v", V), _app(t0, Var("_v", V)))),
                        ctx.congr(
                            ctx.spec(
                                ctx.mp(
                                    ctx.spec(
                                        _use_ring(ctx, s, lin_comb_concat, hr, {"A": A, "V": V}),
                                        va,
                                        vz,
                                        vn,
                                        vs,
                                    ),
                                    hmv,
                                ),
                                k0,
                                r0,
                                cx,
                                b_k,
                                ext,
                            ),
                            (Var("_v", V), _app(t0, Var("_v", V))),
                        ),
                        ctx.spec(
                            ctx.and_left(hlin),
                            lin_comb(va, vz, vs, k0, cx, b_k),
                            lin_comb(va, vz, vs, r0, c_im, ext),
                        ),
                        ctx.congr(
                            ht_ker_z,
                            (
                                Var("_w", W),
                                _app2(
                                    wa, Var("_w", W), _app(t0, lin_comb(va, vz, vs, r0, c_im, ext))
                                ),
                            ),
                        ),
                        ctx.spec(hlid_w, _app(t0, lin_comb(va, vz, vs, r0, c_im, ext))),
                        ctx.spec(ht_lc, r0, c_im, ext),
                    )
                )
