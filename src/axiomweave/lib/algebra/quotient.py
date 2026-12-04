"""Abstract quotients, quotient groups/rings, First Isomorphism Theorems and non-commutative rings (`alg.quotient`, M19).

Because L4T `typedef` declarations are monomorphic, polymorphic quotient theorems are stated
over the abstract quotient predicate

    is_quotient(R, proj) := surjective(proj) ∧ (∀x y. proj(x) = proj(y) ↔ R(x, y))

which any concrete `numbers.quotient.Quotient` (`mk_surj` + `mk_eq`) satisfies directly.
Existing `alg.group` and `alg.ring` theories are not modified.
"""

from axiomweave import (
    And,
    Eq,
    Exists,
    ForAll,
    Fun,
    Iff,
    Lam,
    Prop,
    SortParam,
    Term,
    Theory,
    Var,
)
from axiomweave.core.expressions import _rename_bound
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.algebra import group as G
from axiomweave.lib.algebra import ring as RG
from axiomweave.lib.algebra.structures import (
    CommGroup,
    CommRing,
    Group,
    _carrier,
    _vars,
    is_comm_group,
    is_comm_ring,
    is_group,
    is_group_hom,
    is_ideal,
    is_monoid,
    is_normal,
    is_ring_hom,
    is_subgroup,
    kernel,
    left_distrib,
)
from axiomweave.lib.hol.choice import choice, unique_choice
from axiomweave.lib.hol.function import bijective, function, surjective
from axiomweave.lib.hol.relation import Rel, is_equivalence, relation
from axiomweave.lib.hol.set import Set, inter, mem, set_ext, subset, univ
from axiomweave.lib.numbers.quotient import chain, congr_args

quotient = Theory("alg.quotient", imports=[RG.ring, relation, choice, function])

A, B, Q = SortParam("A"), SortParam("B"), SortParam("Q")


def _app(f: Term, x: Term) -> Term:
    res = f(x)
    assert isinstance(res, Term)
    return res


def _app2(f: Term, x: Term, y: Term) -> Term:
    res = f(x, y)
    assert isinstance(res, Term)
    return res


def _rel_app(r: Term, x: Term, y: Term) -> Prop:
    res = r(x, y)
    assert isinstance(res, Prop)
    return res


def _rename_q(p: Prop) -> Prop:
    """Rename bound variables `x, y, z` on Q so they never clash with A or B."""
    own = p._names or {}
    clash = {name for name, sort in own.items() if sort == Q and name in ("x", "y", "z")}
    if not clash:
        return p
    renamed = _rename_bound(p, clash, set(own) | {"x", "y", "z"})
    assert isinstance(renamed, Prop)
    return renamed


# --- meta-level quotient, ring, and subring predicates ---------------------------------


def is_quotient(rel: Term, proj: Term) -> Prop:
    """`proj : A → Q` is a quotient map for relation `rel : A → A → Prop`."""
    assert isinstance(proj.sort, Fun)
    dom = proj.sort.domain
    x, y = _vars(dom, (rel, proj), "qx", "qy")
    return And(
        surjective(proj),
        ForAll([x, y], Iff(Eq(_app(proj, x), _app(proj, y)), _rel_app(rel, x, y))),
    )


def respects(rel: Term, fn: Term) -> Prop:
    """∀x y. rel(x, y) → fn(x) = fn(y)."""
    assert isinstance(fn.sort, Fun)
    dom = fn.sort.domain
    x, y = _vars(dom, (rel, fn), "rx", "ry")
    return ForAll([x, y], _rel_app(rel, x, y) >> Eq(_app(fn, x), _app(fn, y)))


def respects2(rel: Term, op: Term) -> Prop:
    """Binary operation `op : A → A → A` respects `rel`."""
    dom = _carrier(("bin", op))
    x1, x2, y1, y2 = _vars(dom, (rel, op), "rx1", "rx2", "ry1", "ry2")
    return ForAll(
        [x1, x2, y1, y2],
        _rel_app(rel, x1, y1)
        >> (_rel_app(rel, x2, y2) >> _rel_app(rel, _app2(op, x1, x2), _app2(op, y1, y2))),
    )


def coset_rel(mul: Term, inv: Term, normal_sub: Term) -> Term:
    """Left coset relation a⁻¹·b ∈ N."""
    dom = _carrier(("bin", mul), ("un", inv), ("set", normal_sub))
    x, y = _vars(dom, (mul, inv, normal_sub), "cx", "cy")
    return Lam([x, y], mem(_app2(mul, _app(inv, x), y), normal_sub))


def ideal_rel(add: Term, neg: Term, ideal_set: Term) -> Term:
    """Ideal congruence relation a + (−b) ∈ I."""
    dom = _carrier(("bin", add), ("un", neg), ("set", ideal_set))
    x, y = _vars(dom, (add, neg, ideal_set), "ix", "iy")
    return Lam([x, y], mem(_app2(add, x, _app(neg, y)), ideal_set))


def right_distrib(add: Term, mul: Term) -> Prop:
    """∀x y z. mul (add x y) z = add (mul x z) (mul y z)."""
    x, y, z = _vars(_carrier(("bin", add), ("bin", mul)), (add, mul), "x", "y", "z")
    return ForAll(
        [x, y, z],
        Eq(_app2(mul, _app2(add, x, y), z), _app2(add, _app2(mul, x, z), _app2(mul, y, z))),
    )


def is_ring(add: Term, mul: Term, zero_: Term, one_: Term, neg: Term) -> Prop:
    """Unital (possibly non-commutative) ring: abelian additive group, multiplicative monoid,
    left and right distributivity."""
    return And(
        And(is_comm_group(add, zero_, neg), is_monoid(mul, one_)),
        And(left_distrib(add, mul), right_distrib(add, mul)),
    )


def is_subring(add: Term, mul: Term, zero_: Term, one_: Term, neg: Term, s: Term) -> Prop:
    """Subring: additive subgroup containing 1 and closed under mul."""
    dom = _carrier(
        ("bin", add), ("bin", mul), ("const", zero_), ("const", one_), ("un", neg), ("set", s)
    )
    x, y = _vars(dom, (add, mul, zero_, one_, neg, s), "sx", "sy")
    closed_mul = ForAll([x, y], mem(x, s) >> (mem(y, s) >> mem(_app2(mul, x, y), s)))
    return And(And(is_subgroup(add, zero_, neg, s), mem(one_, s)), closed_mul)


# --- shared variables ------------------------------------------------------------------

R_rel = Var("R", Rel(A))
proj_v = Var("proj", Fun(A, Q))
fn_ab = Var("fn", Fun(A, B))
fb_qb, fb1_qb, fb2_qb = (Var(n, Fun(Q, B)) for n in ("fb", "fb1", "fb2"))
op_a = Var("op_a", Fun(A, A, A))
op_q, op_q1, op_q2 = (Var(n, Fun(Q, Q, Q)) for n in ("op_q", "op_q1", "op_q2"))
a_v, b_v, c_v = (Var(n, A) for n in ("a", "b", "c"))
q1, q2 = Var("q1", Q), Var("q2", Q)
y_b = Var("y_b", B)

G1 = Group.over(A, ("mul1", "one1", "inv1"))
G2 = Group.over(B, ("mul2", "one2", "inv2"))
R1 = CommRing.over(A, ("add1", "mul1", "zero1", "one1", "neg1"))
R2 = CommRing.over(B, ("add2", "mul2", "zero2", "one2", "neg2"))
N_sub = Var("N", Set(A))
I_set = Var("I", Set(A))
phi = Var("phi", Fun(A, B))
mul_q_v = Var("mul_q", Fun(Q, Q, Q))
inv_q_v = Var("inv_q", Fun(Q, Q))
add_q_v = Var("add_q", Fun(Q, Q, Q))
neg_q_v = Var("neg_q", Fun(Q, Q))
S_sub, T_sub = Var("S", Set(A)), Var("T", Set(A))


# --- abstract quotient universal property ----------------------------------------------


@quotient.theorem
def quotient_lift_exists() -> Prop:
    return ForAll(
        [R_rel, proj_v, fn_ab],
        is_quotient(R_rel, proj_v)
        >> (
            respects(R_rel, fn_ab)
            >> Exists(fb_qb, ForAll(a_v, Eq(_app(fb_qb, _app(proj_v, a_v)), _app(fn_ab, a_v))))
        ),
    )


@quotient.proof(quotient_lift_exists)
def _prove_quotient_lift_exists(ctx: ProofContext) -> None:
    _r0, p0, f0 = ctx.intro(), ctx.intro(), ctx.intro()
    hq, hresp = ctx.intro(), ctx.intro()
    hsurj, hiff = ctx.and_left(hq), ctx.and_right(hq)
    rel_qb = Lam([q1, y_b], Exists(a_v, And(Eq(_app(p0, a_v), q1), Eq(_app(f0, a_v), y_b))))
    tot_uniq = ctx.have(
        ForAll(
            q1,
            Exists(
                y_b,
                And(
                    Exists(a_v, And(Eq(_app(p0, a_v), q1), Eq(_app(f0, a_v), y_b))),
                    ForAll(
                        Var("z_b", B),
                        Exists(a_v, And(Eq(_app(p0, a_v), q1), Eq(_app(f0, a_v), Var("z_b", B))))
                        >> Eq(Var("z_b", B), y_b),
                    ),
                ),
            ),
        )
    )
    with ctx.focus():
        q0 = ctx.intro()
        a0, ha0 = ctx.obtain(ctx.spec(hsurj, q0))
        ctx.exists(_app(f0, a0))
        ctx.split()
        with ctx.focus():
            ctx.exists(a0)
            ctx.exact(ctx.and_intro(ha0, ctx.refl(_app(f0, a0))))
        with ctx.focus():
            ctx.intro()
            hz = ctx.intro()
            a1, ha1 = ctx.obtain(hz)
            p_eq = ctx.trans(ctx.and_left(ha1), ctx.symm(ha0))
            r_eq = ctx.mp(ctx.and_left(ctx.spec(hiff, a1, a0)), p_eq)
            f_eq = ctx.mp(ctx.spec(hresp, a1, a0), r_eq)
            ctx.exact(ctx.trans(ctx.symm(ctx.and_right(ha1)), f_eq))
    fb0, hfb = ctx.obtain(
        ctx.mp(ctx.spec(ctx.thm(unique_choice, sorts={A: Q, B: B}), rel_qb), tot_uniq)
    )
    ctx.exists(fb0)
    a0 = ctx.intro()
    a1, ha1 = ctx.obtain(ctx.spec(hfb, _app(p0, a0)))
    r_eq = ctx.mp(ctx.and_left(ctx.spec(hiff, a1, a0)), ctx.and_left(ha1))
    f_eq = ctx.mp(ctx.spec(hresp, a1, a0), r_eq)
    ctx.exact(ctx.trans(ctx.symm(ctx.and_right(ha1)), f_eq))


@quotient.theorem
def quotient_lift_unique() -> Prop:
    return ForAll(
        [R_rel, proj_v, fn_ab, fb1_qb, fb2_qb],
        is_quotient(R_rel, proj_v)
        >> (
            ForAll(a_v, Eq(_app(fb1_qb, _app(proj_v, a_v)), _app(fn_ab, a_v)))
            >> (
                ForAll(a_v, Eq(_app(fb2_qb, _app(proj_v, a_v)), _app(fn_ab, a_v)))
                >> Eq(fb1_qb, fb2_qb)
            )
        ),
    )


@quotient.proof(quotient_lift_unique)
def _prove_quotient_lift_unique(ctx: ProofContext) -> None:
    _r0, _p0, _f0, _fb1, _fb2 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hq, h1, h2 = ctx.intro(), ctx.intro(), ctx.intro()
    hsurj = ctx.and_left(hq)
    q0 = ctx.funext()
    a0, ha0 = ctx.obtain(ctx.spec(hsurj, q0))
    ctx.rewrite(ctx.symm(ha0))
    ctx.exact(ctx.trans(ctx.spec(h1, a0), ctx.symm(ctx.spec(h2, a0))))


@quotient.theorem
def quotient_lift2_exists() -> Prop:
    return ForAll(
        [R_rel, proj_v, op_a],
        is_quotient(R_rel, proj_v)
        >> (
            respects2(R_rel, op_a)
            >> Exists(
                op_q,
                ForAll(
                    [a_v, b_v],
                    Eq(
                        _app2(op_q, _app(proj_v, a_v), _app(proj_v, b_v)),
                        _app(proj_v, _app2(op_a, a_v, b_v)),
                    ),
                ),
            )
        ),
    )


@quotient.proof(quotient_lift2_exists)
def _prove_quotient_lift2_exists(ctx: ProofContext) -> None:
    r0, p0, op0 = ctx.intro(), ctx.intro(), ctx.intro()
    hq, hresp2 = ctx.intro(), ctx.intro()
    hsurj, hiff = ctx.and_left(hq), ctx.and_right(hq)
    # Build relation between q1 : Q and g : Q → Q: ∀b. g(proj(b)) = proj(op(a, b)) for some a with proj(a) = q1
    g_v = Var("g_q", Fun(Q, Q))
    g2_v = Var("g2_q", Fun(Q, Q))
    rel_cur = Lam(
        [q1, g_v],
        Exists(
            a_v,
            And(
                Eq(_app(p0, a_v), q1),
                ForAll(b_v, Eq(_app(g_v, _app(p0, b_v)), _app(p0, _app2(op0, a_v, b_v)))),
            ),
        ),
    )
    tot_uniq = ctx.have(
        ForAll(
            q1,
            Exists(
                g_v,
                And(
                    Exists(
                        a_v,
                        And(
                            Eq(_app(p0, a_v), q1),
                            ForAll(
                                b_v, Eq(_app(g_v, _app(p0, b_v)), _app(p0, _app2(op0, a_v, b_v)))
                            ),
                        ),
                    ),
                    ForAll(
                        g2_v,
                        Exists(
                            a_v,
                            And(
                                Eq(_app(p0, a_v), q1),
                                ForAll(
                                    b_v,
                                    Eq(_app(g2_v, _app(p0, b_v)), _app(p0, _app2(op0, a_v, b_v))),
                                ),
                            ),
                        )
                        >> Eq(g2_v, g_v),
                    ),
                ),
            ),
        )
    )
    with ctx.focus():
        q0 = ctx.intro()
        a0, ha0 = ctx.obtain(ctx.spec(hsurj, q0))
        # Lift b ↦ p0(op0(a0, b))
        row_fn = Lam(b_v, _app(p0, _app2(op0, a0, b_v)))
        row_resp = ctx.have(respects(r0, row_fn))
        with ctx.focus():
            b1, b2 = ctx.intro(), ctx.intro()
            hb = ctx.intro()
            ra0 = ctx.mp(ctx.and_left(ctx.spec(hiff, a0, a0)), ctx.refl(_app(p0, a0)))
            r_op = ctx.mp(ctx.mp(ctx.spec(hresp2, a0, b1, a0, b2), ra0), hb)
            ctx.exact(
                ctx.mp(ctx.and_right(ctx.spec(hiff, _app2(op0, a0, b1), _app2(op0, a0, b2))), r_op)
            )
        g0, hg0 = ctx.obtain(
            ctx.mp(
                ctx.mp(
                    ctx.spec(
                        ctx.thm(quotient_lift_exists, sorts={A: A, B: Q, Q: Q}), r0, p0, row_fn
                    ),
                    hq,
                ),
                row_resp,
            )
        )
        ctx.exists(g0)
        ctx.split()
        with ctx.focus():
            ctx.exists(a0)
            ctx.exact(ctx.and_intro(ha0, hg0))
        with ctx.focus():
            ctx.intro()
            hg2 = ctx.intro()
            a1, ha1 = ctx.obtain(hg2)
            ra = ctx.mp(
                ctx.and_left(ctx.spec(hiff, a1, a0)), ctx.trans(ctx.and_left(ha1), ctx.symm(ha0))
            )
            q_arg = ctx.funext()
            b0, hb0 = ctx.obtain(ctx.spec(hsurj, q_arg))
            ctx.rewrite(ctx.symm(hb0))
            rb0 = ctx.mp(ctx.and_left(ctx.spec(hiff, b0, b0)), ctx.refl(_app(p0, b0)))
            r_op = ctx.mp(ctx.mp(ctx.spec(hresp2, a1, b0, a0, b0), ra), rb0)
            p_op = ctx.mp(
                ctx.and_right(ctx.spec(hiff, _app2(op0, a1, b0), _app2(op0, a0, b0))), r_op
            )
            ctx.exact(
                chain(ctx, ctx.spec(ctx.and_right(ha1), b0), p_op, ctx.symm(ctx.spec(hg0, b0)))
            )
    opq0, hopq = ctx.obtain(
        ctx.mp(ctx.spec(ctx.thm(unique_choice, sorts={A: Q, B: Fun(Q, Q)}), rel_cur), tot_uniq)
    )
    ctx.exists(opq0)
    a0, b0 = ctx.intro(), ctx.intro()
    a1, ha1 = ctx.obtain(ctx.spec(hopq, _app(p0, a0)))
    ra = ctx.mp(ctx.and_left(ctx.spec(hiff, a1, a0)), ctx.and_left(ha1))
    rb = ctx.mp(ctx.and_left(ctx.spec(hiff, b0, b0)), ctx.refl(_app(p0, b0)))
    r_op = ctx.mp(ctx.mp(ctx.spec(hresp2, a1, b0, a0, b0), ra), rb)
    p_op = ctx.mp(ctx.and_right(ctx.spec(hiff, _app2(op0, a1, b0), _app2(op0, a0, b0))), r_op)
    ctx.exact(ctx.trans(ctx.spec(ctx.and_right(ha1), b0), p_op))


@quotient.theorem
def quotient_lift2_unique() -> Prop:
    return ForAll(
        [R_rel, proj_v, op_a, op_q1, op_q2],
        is_quotient(R_rel, proj_v)
        >> (
            ForAll(
                [a_v, b_v],
                Eq(
                    _app2(op_q1, _app(proj_v, a_v), _app(proj_v, b_v)),
                    _app(proj_v, _app2(op_a, a_v, b_v)),
                ),
            )
            >> (
                ForAll(
                    [a_v, b_v],
                    Eq(
                        _app2(op_q2, _app(proj_v, a_v), _app(proj_v, b_v)),
                        _app(proj_v, _app2(op_a, a_v, b_v)),
                    ),
                )
                >> Eq(op_q1, op_q2)
            )
        ),
    )


@quotient.proof(quotient_lift2_unique)
def _prove_quotient_lift2_unique(ctx: ProofContext) -> None:
    _r0, _p0, _op0, _q1, _q2 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hq, h1, h2 = ctx.intro(), ctx.intro(), ctx.intro()
    hsurj = ctx.and_left(hq)
    x_q = ctx.funext()
    y_q = ctx.funext()
    a0, ha0 = ctx.obtain(ctx.spec(hsurj, x_q))
    b0, hb0 = ctx.obtain(ctx.spec(hsurj, y_q))
    ctx.rewrite(ctx.symm(ha0))
    ctx.rewrite(ctx.symm(hb0))
    ctx.exact(ctx.trans(ctx.spec(h1, a0, b0), ctx.symm(ctx.spec(h2, a0, b0))))


# --- quotient groups and First Isomorphism Theorem for groups --------------------------


def _g_law(ctx: ProofContext, g: Group, hg: Fact, law: object, *terms: Term) -> Fact:
    return g.use(ctx, law, hg, *terms)


def _gm_law(ctx: ProofContext, g: Group, hg: Fact, law: object, *terms: Term) -> Fact:
    return g.monoid.use(ctx, law, g.part(ctx, hg, "monoid"), *terms)


@quotient.theorem
def coset_rel_equiv() -> Prop:
    return G1.forall(
        ForAll(
            N_sub,
            is_subgroup(G1.mul, G1.one, G1.inv, N_sub)
            >> is_equivalence(coset_rel(G1.mul, G1.inv, N_sub)),
        )
    )


@quotient.proof(coset_rel_equiv)
def _prove_coset_rel_equiv(ctx: ProofContext) -> None:
    g, hg = G._open(ctx, Group, A)
    n0 = ctx.intro()
    hsub = ctx.intro()
    n_one = ctx.and_left(ctx.and_left(hsub))
    n_mul = ctx.and_right(ctx.and_left(hsub))
    n_inv = ctx.and_right(hsub)
    ctx.split()
    ctx.split()
    with ctx.focus():  # reflexive: a⁻¹·a = 1 ∈ N
        a0 = ctx.intro()
        eq1 = _g_law(ctx, g, hg, G.inv_mul_cancel, a0)
        ctx.exact(ctx.subst(ctx.symm(eq1), n_one, (a_v, mem(a_v, n0))))
    with ctx.focus():  # symmetric: (a⁻¹·b) ∈ N → (b⁻¹·a) = (a⁻¹·b)⁻¹ ∈ N
        a0, b0 = ctx.intro(), ctx.intro()
        hab = ctx.intro()
        inv_in = ctx.mp(ctx.spec(n_inv, _app2(g.mul, _app(g.inv, a0), b0)), hab)
        eq_rev = chain(
            ctx,
            _g_law(ctx, g, hg, G.mul_inv_rev, _app(g.inv, a0), b0),
            ctx.congr(_g_law(ctx, g, hg, G.inv_inv, a0), (a_v, _app2(g.mul, _app(g.inv, b0), a_v))),
        )
        ctx.exact(ctx.subst(eq_rev, inv_in, (a_v, mem(a_v, n0))))
    with ctx.focus():  # transitive: (a⁻¹·b) ∈ N ∧ (b⁻¹·c) ∈ N → a⁻¹·c = (a⁻¹·b)·(b⁻¹·c) ∈ N
        a0, b0, c0 = ctx.intro(), ctx.intro(), ctx.intro()
        hab, hbc = ctx.intro(), ctx.intro()
        prod_in = ctx.mp(
            ctx.mp(
                ctx.spec(
                    n_mul, _app2(g.mul, _app(g.inv, a0), b0), _app2(g.mul, _app(g.inv, b0), c0)
                ),
                hab,
            ),
            hbc,
        )
        eq_ac = chain(
            ctx,
            _gm_law(
                ctx, g, hg, G.mul_assoc, _app(g.inv, a0), b0, _app2(g.mul, _app(g.inv, b0), c0)
            ),
            ctx.congr(
                chain(
                    ctx,
                    ctx.symm(_gm_law(ctx, g, hg, G.mul_assoc, b0, _app(g.inv, b0), c0)),
                    ctx.congr(
                        _g_law(ctx, g, hg, G.mul_inv_cancel, b0), (a_v, _app2(g.mul, a_v, c0))
                    ),
                    _gm_law(ctx, g, hg, G.one_mul, c0),
                ),
                (a_v, _app2(g.mul, _app(g.inv, a0), a_v)),
            ),
        )
        ctx.exact(ctx.subst(eq_ac, prod_in, (a_v, mem(a_v, n0))))


@quotient.theorem
def coset_rel_mul_respects() -> Prop:
    return G1.forall(
        ForAll(
            N_sub,
            is_normal(G1.mul, G1.one, G1.inv, N_sub)
            >> respects2(coset_rel(G1.mul, G1.inv, N_sub), G1.mul),
        )
    )


@quotient.proof(coset_rel_mul_respects)
def _prove_coset_rel_mul_respects(ctx: ProofContext) -> None:
    g, hg = G._open(ctx, Group, A)
    n0 = ctx.intro()
    hnorm = ctx.intro()
    hsub, hconj = ctx.and_left(hnorm), ctx.and_right(hnorm)
    n_mul = ctx.and_right(ctx.and_left(hsub))
    x1, x2, y1, y2 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    # (x1·x2)⁻¹·(y1·y2) = x2⁻¹·((x1⁻¹·y1)·x2) · (x2⁻¹·y2)
    # Note: x2⁻¹·(x1⁻¹·y1)·(x2⁻¹)⁻¹ ∈ N by normality with g = x2⁻¹
    conj_in = ctx.mp(ctx.spec(hconj, _app(g.inv, x2), _app2(g.mul, _app(g.inv, x1), y1)), h1)
    # Replace inv(inv(x2)) with x2
    conj_x2 = ctx.subst(
        _g_law(ctx, g, hg, G.inv_inv, x2),
        conj_in,
        (
            a_v,
            mem(
                _app2(g.mul, _app2(g.mul, _app(g.inv, x2), _app2(g.mul, _app(g.inv, x1), y1)), a_v),
                n0,
            ),
        ),
    )
    prod_in = ctx.mp(
        ctx.mp(
            ctx.spec(
                n_mul,
                _app2(g.mul, _app2(g.mul, _app(g.inv, x2), _app2(g.mul, _app(g.inv, x1), y1)), x2),
                _app2(g.mul, _app(g.inv, x2), y2),
            ),
            conj_x2,
        ),
        h2,
    )
    # Simplify prod_in = (x1·x2)⁻¹ · (y1·y2)
    t1 = _app2(g.mul, _app(g.inv, x2), _app2(g.mul, _app(g.inv, x1), y1))
    eq_simp = chain(
        ctx,
        _gm_law(ctx, g, hg, G.mul_assoc, t1, x2, _app2(g.mul, _app(g.inv, x2), y2)),
        ctx.congr(
            chain(
                ctx,
                ctx.symm(_gm_law(ctx, g, hg, G.mul_assoc, x2, _app(g.inv, x2), y2)),
                ctx.congr(_g_law(ctx, g, hg, G.mul_inv_cancel, x2), (a_v, _app2(g.mul, a_v, y2))),
                _gm_law(ctx, g, hg, G.one_mul, y2),
            ),
            (a_v, _app2(g.mul, t1, a_v)),
        ),
        _gm_law(ctx, g, hg, G.mul_assoc, _app(g.inv, x2), _app2(g.mul, _app(g.inv, x1), y1), y2),
        ctx.congr(
            _gm_law(ctx, g, hg, G.mul_assoc, _app(g.inv, x1), y1, y2),
            (a_v, _app2(g.mul, _app(g.inv, x2), a_v)),
        ),
        ctx.symm(
            _gm_law(ctx, g, hg, G.mul_assoc, _app(g.inv, x2), _app(g.inv, x1), _app2(g.mul, y1, y2))
        ),
        ctx.congr(
            ctx.symm(_g_law(ctx, g, hg, G.mul_inv_rev, x1, x2)),
            (a_v, _app2(g.mul, a_v, _app2(g.mul, y1, y2))),
        ),
    )
    ctx.exact(ctx.subst(eq_simp, prod_in, (a_v, mem(a_v, n0))))


@quotient.theorem
def coset_rel_inv_respects() -> Prop:
    return G1.forall(
        ForAll(
            [N_sub, a_v, b_v],
            is_normal(G1.mul, G1.one, G1.inv, N_sub)
            >> (
                _rel_app(coset_rel(G1.mul, G1.inv, N_sub), a_v, b_v)
                >> _rel_app(coset_rel(G1.mul, G1.inv, N_sub), G1.inv(a_v), G1.inv(b_v))
            ),
        )
    )


@quotient.proof(coset_rel_inv_respects)
def _prove_coset_rel_inv_respects(ctx: ProofContext) -> None:
    g, hg = G._open(ctx, Group, A)
    n0, a0, b0 = ctx.intro(), ctx.intro(), ctx.intro()
    hnorm, hab = ctx.intro(), ctx.intro()
    hsub, hconj = ctx.and_left(hnorm), ctx.and_right(hnorm)
    n_inv = ctx.and_right(hsub)
    # a⁻¹·b ∈ N → a·(a⁻¹·b)·a⁻¹ = b·a⁻¹ ∈ N → (b·a⁻¹)⁻¹ = a·b⁻¹ = (a⁻¹)⁻¹·b⁻¹ ∈ N
    conj_in = ctx.mp(ctx.spec(hconj, a0, _app2(g.mul, _app(g.inv, a0), b0)), hab)
    eq_ba = chain(
        ctx,
        ctx.congr(
            chain(
                ctx,
                ctx.symm(_gm_law(ctx, g, hg, G.mul_assoc, a0, _app(g.inv, a0), b0)),
                ctx.congr(_g_law(ctx, g, hg, G.mul_inv_cancel, a0), (c_v, _app2(g.mul, c_v, b0))),
                _gm_law(ctx, g, hg, G.one_mul, b0),
            ),
            (c_v, _app2(g.mul, c_v, _app(g.inv, a0))),
        ),
    )
    ba_in = ctx.subst(eq_ba, conj_in, (c_v, mem(c_v, n0)))
    inv_ba_in = ctx.mp(ctx.spec(n_inv, _app2(g.mul, b0, _app(g.inv, a0))), ba_in)
    eq_final = chain(
        ctx,
        _g_law(ctx, g, hg, G.mul_inv_rev, b0, _app(g.inv, a0)),
    )
    ctx.exact(ctx.subst(eq_final, inv_ba_in, (c_v, mem(c_v, n0))))


@quotient.theorem
def quotient_group_exists() -> Prop:
    return G1.forall(
        ForAll(
            [N_sub, proj_v],
            is_normal(G1.mul, G1.one, G1.inv, N_sub)
            >> (
                is_quotient(coset_rel(G1.mul, G1.inv, N_sub), proj_v)
                >> Exists(
                    [mul_q_v, inv_q_v],
                    And(
                        And(
                            _rename_q(is_group(mul_q_v, _app(proj_v, G1.one), inv_q_v)),
                            is_group_hom(G1.mul, mul_q_v, proj_v),
                        ),
                        And(
                            ForAll(
                                a_v, Eq(_app(inv_q_v, _app(proj_v, a_v)), _app(proj_v, G1.inv(a_v)))
                            ),
                            Eq(kernel(proj_v, _app(proj_v, G1.one)), N_sub),
                        ),
                    ),
                )
            ),
        )
    )


@quotient.proof(quotient_group_exists)
def _prove_quotient_group_exists(ctx: ProofContext) -> None:
    g, hg = G._open(ctx, Group, A)
    n0, p0 = ctx.intro(), ctx.intro()
    hnorm, hq = ctx.intro(), ctx.intro()
    hsurj, hiff = ctx.and_left(hq), ctx.and_right(hq)
    crel = coset_rel(g.mul, g.inv, n0)
    # Lift mul
    hresp_mul = ctx.mp(ctx.spec(g.use(ctx, coset_rel_mul_respects, hg), n0), hnorm)
    mq, hmq = ctx.obtain(
        ctx.mp(
            ctx.mp(
                ctx.spec(ctx.thm(quotient_lift2_exists, sorts={A: A, Q: Q}), crel, p0, g.mul), hq
            ),
            hresp_mul,
        )
    )
    # Lift inv: a ↦ p0(g.inv(a))
    inv_fn = Lam(a_v, _app(p0, _app(g.inv, a_v)))
    hresp_inv = ctx.have(respects(crel, inv_fn))
    with ctx.focus():
        a0, b0 = ctx.intro(), ctx.intro()
        hab = ctx.intro()
        r_inv = ctx.mp(
            ctx.mp(ctx.spec(g.use(ctx, coset_rel_inv_respects, hg), n0, a0, b0), hnorm), hab
        )
        ctx.exact(ctx.mp(ctx.and_right(ctx.spec(hiff, _app(g.inv, a0), _app(g.inv, b0))), r_inv))
    iq, hiq = ctx.obtain(
        ctx.mp(
            ctx.mp(
                ctx.spec(ctx.thm(quotient_lift_exists, sorts={A: A, B: Q, Q: Q}), crel, p0, inv_fn),
                hq,
            ),
            hresp_inv,
        )
    )
    ctx.exists(mq)
    ctx.exists(iq)
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():  # is_group(mq, p0(1), iq) = ((is_monoid ∧ inv_mul) ∧ mul_inv)
            ctx.split()
            with ctx.focus():
                ctx.split()
                with ctx.focus():  # is_monoid
                    ctx.split()
                    with ctx.focus():  # assoc ∧ one_mul
                        ctx.split()
                        with ctx.focus():  # assoc
                            x_q, y_q, z_q = ctx.intro(), ctx.intro(), ctx.intro()
                            a0, ha0 = ctx.obtain(ctx.spec(hsurj, x_q))
                            b0, hb0 = ctx.obtain(ctx.spec(hsurj, y_q))
                            c0, hc0 = ctx.obtain(ctx.spec(hsurj, z_q))
                            ctx.rewrite(ctx.symm(ha0))
                            ctx.rewrite(ctx.symm(hb0))
                            ctx.rewrite(ctx.symm(hc0))
                            ctx.rewrite(ctx.spec(hmq, a0, b0))
                            ctx.rewrite(ctx.spec(hmq, _app2(g.mul, a0, b0), c0))
                            ctx.rewrite(ctx.spec(hmq, b0, c0))
                            ctx.rewrite(ctx.spec(hmq, a0, _app2(g.mul, b0, c0)))
                            ctx.exact(
                                ctx.congr(
                                    _gm_law(ctx, g, hg, G.mul_assoc, a0, b0, c0),
                                    (a_v, _app(p0, a_v)),
                                )
                            )
                        with ctx.focus():  # one_mul
                            x_q = ctx.intro()
                            a0, ha0 = ctx.obtain(ctx.spec(hsurj, x_q))
                            ctx.rewrite(ctx.symm(ha0))
                            ctx.rewrite(ctx.spec(hmq, g.one, a0))
                            ctx.exact(
                                ctx.congr(_gm_law(ctx, g, hg, G.one_mul, a0), (a_v, _app(p0, a_v)))
                            )
                    with ctx.focus():  # mul_one
                        x_q = ctx.intro()
                        a0, ha0 = ctx.obtain(ctx.spec(hsurj, x_q))
                        ctx.rewrite(ctx.symm(ha0))
                        ctx.rewrite(ctx.spec(hmq, a0, g.one))
                        ctx.exact(
                            ctx.congr(_gm_law(ctx, g, hg, G.mul_one, a0), (a_v, _app(p0, a_v)))
                        )
                with ctx.focus():  # inv_mul_cancel
                    x_q = ctx.intro()
                    a0, ha0 = ctx.obtain(ctx.spec(hsurj, x_q))
                    ctx.rewrite(ctx.symm(ha0))
                    ctx.rewrite(ctx.spec(hiq, a0))
                    ctx.rewrite(ctx.spec(hmq, _app(g.inv, a0), a0))
                    ctx.exact(
                        ctx.congr(_g_law(ctx, g, hg, G.inv_mul_cancel, a0), (a_v, _app(p0, a_v)))
                    )
            with ctx.focus():  # mul_inv_cancel
                x_q = ctx.intro()
                a0, ha0 = ctx.obtain(ctx.spec(hsurj, x_q))
                ctx.rewrite(ctx.symm(ha0))
                ctx.rewrite(ctx.spec(hiq, a0))
                ctx.rewrite(ctx.spec(hmq, a0, _app(g.inv, a0)))
                ctx.exact(ctx.congr(_g_law(ctx, g, hg, G.mul_inv_cancel, a0), (a_v, _app(p0, a_v))))
        with ctx.focus():  # is_group_hom(g.mul, mq, p0)
            a0, b0 = ctx.intro(), ctx.intro()
            ctx.exact(ctx.symm(ctx.spec(hmq, a0, b0)))
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.exact(hiq)
        with ctx.focus():  # kernel(p0, p0(1)) = n0
            ctx.apply(ctx.thm(set_ext, sorts={A: A}))
            a0 = ctx.intro()
            ia = ctx.spec(hiff, a0, g.one)
            hsub = ctx.and_left(hnorm)
            n_inv = ctx.and_right(hsub)
            eq_inv1 = _gm_law(ctx, g, hg, G.mul_one, _app(g.inv, a0))
            ctx.split()
            with ctx.focus():
                hker = ctx.intro()
                in_n_inv = ctx.subst(eq_inv1, ctx.mp(ctx.and_left(ia), hker), (c_v, mem(c_v, n0)))
                in_n = ctx.mp(ctx.spec(n_inv, _app(g.inv, a0)), in_n_inv)
                ctx.exact(ctx.subst(_g_law(ctx, g, hg, G.inv_inv, a0), in_n, (c_v, mem(c_v, n0))))
            with ctx.focus():
                ha_n = ctx.intro()
                in_n_inv = ctx.mp(ctx.spec(n_inv, a0), ha_n)
                in_rel = ctx.subst(ctx.symm(eq_inv1), in_n_inv, (c_v, mem(c_v, n0)))
                ctx.exact(ctx.mp(ctx.and_right(ia), in_rel))


@quotient.theorem
def quotient_group_ump() -> Prop:
    return G1.forall(
        G2.forall(
            ForAll(
                [N_sub, proj_v, mul_q_v, phi],
                is_normal(G1.mul, G1.one, G1.inv, N_sub)
                >> (
                    is_quotient(coset_rel(G1.mul, G1.inv, N_sub), proj_v)
                    >> (
                        is_group_hom(G1.mul, mul_q_v, proj_v)
                        >> (
                            is_group_hom(G1.mul, G2.mul, phi)
                            >> (
                                subset(N_sub, kernel(phi, G2.one))
                                >> Exists(
                                    fb_qb,
                                    And(
                                        And(
                                            is_group_hom(mul_q_v, G2.mul, fb_qb),
                                            ForAll(
                                                a_v,
                                                Eq(_app(fb_qb, _app(proj_v, a_v)), _app(phi, a_v)),
                                            ),
                                        ),
                                        ForAll(
                                            fb2_qb,
                                            ForAll(
                                                a_v,
                                                Eq(_app(fb2_qb, _app(proj_v, a_v)), _app(phi, a_v)),
                                            )
                                            >> Eq(fb2_qb, fb_qb),
                                        ),
                                    ),
                                )
                            )
                        )
                    )
                ),
            )
        )
    )


@quotient.proof(quotient_group_ump)
def _prove_quotient_group_ump(ctx: ProofContext) -> None:
    g1, hg1 = G._open(ctx, Group, A)
    g2, hg2 = G._open(ctx, Group, B)
    n0, p0, _mq0, phi0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    _hnorm, hq, hphom, hhom, hsub_ker = (
        ctx.intro(),
        ctx.intro(),
        ctx.intro(),
        ctx.intro(),
        ctx.intro(),
    )
    hsurj = ctx.and_left(hq)
    crel = coset_rel(g1.mul, g1.inv, n0)
    # Show phi0 respects coset_rel: a⁻¹·b ∈ N → phi(a⁻¹·b) = 1 → phi(a) = phi(b)
    hresp = ctx.have(respects(crel, phi0))
    with ctx.focus():
        a0, b0 = ctx.intro(), ctx.intro()
        hab = ctx.intro()
        phi_ab1 = ctx.mp(ctx.spec(hsub_ker, _app2(g1.mul, _app(g1.inv, a0), b0)), hab)
        hom_inv_a = ctx.spec(
            ctx.mp(
                ctx.spec(
                    ctx.mp(
                        ctx.spec(
                            ctx.mp(ctx.spec(ctx.thm(G.hom_inv, sorts={A: A, B: B}), *g1.ops), hg1),
                            *g2.ops,
                        ),
                        hg2,
                    ),
                    phi0,
                ),
                hhom,
            ),
            a0,
        )
        # phi(a)⁻¹ · phi(b) = phi(a⁻¹) · phi(b) = phi(a⁻¹·b) = 1
        eq_inv_prod = chain(
            ctx,
            ctx.congr(ctx.symm(hom_inv_a), (y_b, _app2(g2.mul, y_b, _app(phi0, b0)))),
            ctx.symm(ctx.spec(hhom, _app(g1.inv, a0), b0)),
            phi_ab1,
        )
        # phi(a) = phi(a) · 1 = phi(a) · (phi(a)⁻¹ · phi(b)) = phi(b)
        ctx.exact(
            chain(
                ctx,
                ctx.symm(_gm_law(ctx, g2, hg2, G.mul_one, _app(phi0, a0))),
                ctx.congr(ctx.symm(eq_inv_prod), (y_b, _app2(g2.mul, _app(phi0, a0), y_b))),
                ctx.symm(
                    _gm_law(
                        ctx,
                        g2,
                        hg2,
                        G.mul_assoc,
                        _app(phi0, a0),
                        _app(g2.inv, _app(phi0, a0)),
                        _app(phi0, b0),
                    )
                ),
                ctx.congr(
                    _g_law(ctx, g2, hg2, G.mul_inv_cancel, _app(phi0, a0)),
                    (y_b, _app2(g2.mul, y_b, _app(phi0, b0))),
                ),
                _gm_law(ctx, g2, hg2, G.one_mul, _app(phi0, b0)),
            )
        )
    fb0, hfb = ctx.obtain(
        ctx.mp(
            ctx.mp(
                ctx.spec(ctx.thm(quotient_lift_exists, sorts={A: A, B: B, Q: Q}), crel, p0, phi0),
                hq,
            ),
            hresp,
        )
    )
    ctx.exists(fb0)
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():  # is_group_hom(mq0, g2.mul, fb0)
            x_q, y_q = ctx.intro(), ctx.intro()
            a0, ha0 = ctx.obtain(ctx.spec(hsurj, x_q))
            b0, hb0 = ctx.obtain(ctx.spec(hsurj, y_q))
            ctx.rewrite(ctx.symm(ha0))
            ctx.rewrite(ctx.symm(hb0))
            ctx.rewrite(ctx.symm(ctx.spec(hphom, a0, b0)))
            ctx.rewrite(ctx.spec(hfb, _app2(g1.mul, a0, b0)))
            ctx.rewrite(ctx.spec(hfb, a0))
            ctx.rewrite(ctx.spec(hfb, b0))
            ctx.exact(ctx.spec(hhom, a0, b0))
        with ctx.focus():
            ctx.exact(hfb)
    with ctx.focus():
        fb2 = ctx.intro()
        hfb2 = ctx.intro()
        ctx.exact(
            ctx.mp(
                ctx.mp(
                    ctx.mp(
                        ctx.spec(
                            ctx.thm(quotient_lift_unique, sorts={A: A, B: B, Q: Q}),
                            crel,
                            p0,
                            phi0,
                            fb2,
                            fb0,
                        ),
                        hq,
                    ),
                    hfb2,
                ),
                hfb,
            )
        )


@quotient.theorem
def group_first_isomorphism() -> Prop:
    return G1.forall(
        G2.forall(
            ForAll(
                [proj_v, mul_q_v, phi],
                is_group_hom(G1.mul, G2.mul, phi)
                >> (
                    surjective(phi)
                    >> (
                        is_quotient(coset_rel(G1.mul, G1.inv, kernel(phi, G2.one)), proj_v)
                        >> (
                            is_group_hom(G1.mul, mul_q_v, proj_v)
                            >> Exists(
                                fb_qb,
                                And(
                                    And(is_group_hom(mul_q_v, G2.mul, fb_qb), bijective(fb_qb)),
                                    ForAll(a_v, Eq(_app(fb_qb, _app(proj_v, a_v)), _app(phi, a_v))),
                                ),
                            )
                        )
                    )
                ),
            )
        )
    )


@quotient.proof(group_first_isomorphism)
def _prove_group_first_isomorphism(ctx: ProofContext) -> None:
    g1, hg1 = G._open(ctx, Group, A)
    g2, hg2 = G._open(ctx, Group, B)
    p0, mq0, phi0 = ctx.intro(), ctx.intro(), ctx.intro()
    hhom, hsurj_phi, hq, hphom = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hsurj_p, hiff = ctx.and_left(hq), ctx.and_right(hq)
    ker_phi = kernel(phi0, g2.one)
    hnorm = ctx.mp(
        ctx.spec(
            ctx.mp(
                ctx.spec(
                    ctx.mp(ctx.spec(ctx.thm(G.kernel_normal, sorts={A: A, B: B}), *g1.ops), hg1),
                    *g2.ops,
                ),
                hg2,
            ),
            phi0,
        ),
        hhom,
    )
    hsub_refl = ctx.have(subset(ker_phi, ker_phi))
    with ctx.focus():
        _x = ctx.intro()
        ctx.exact(ctx.intro())
    ump_res = ctx.mp(
        ctx.mp(
            ctx.mp(
                ctx.mp(
                    ctx.mp(
                        ctx.spec(
                            ctx.mp(
                                ctx.spec(
                                    ctx.mp(
                                        ctx.spec(
                                            ctx.thm(quotient_group_ump, sorts={A: A, B: B, Q: Q}),
                                            *g1.ops,
                                        ),
                                        hg1,
                                    ),
                                    *g2.ops,
                                ),
                                hg2,
                            ),
                            ker_phi,
                            p0,
                            mq0,
                            phi0,
                        ),
                        hnorm,
                    ),
                    hq,
                ),
                hphom,
            ),
            hhom,
        ),
        hsub_refl,
    )
    fb0, hfb_all = ctx.obtain(ump_res)
    fb_hom = ctx.and_left(ctx.and_left(hfb_all))
    fb_comm = ctx.and_right(ctx.and_left(hfb_all))
    ctx.exists(fb0)
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.exact(fb_hom)
        with ctx.focus():  # bijective(fb0) = injective(fb0) ∧ surjective(fb0)
            ctx.split()
            with ctx.focus():  # injective
                x_q, y_q = ctx.intro(), ctx.intro()
                heq = ctx.intro()
                a0, ha0 = ctx.obtain(ctx.spec(hsurj_p, x_q))
                b0, hb0 = ctx.obtain(ctx.spec(hsurj_p, y_q))
                phi_eq = chain(
                    ctx,
                    ctx.symm(ctx.spec(fb_comm, a0)),
                    ctx.congr(ha0, (q1, _app(fb0, q1))),
                    heq,
                    ctx.congr(ctx.symm(hb0), (q1, _app(fb0, q1))),
                    ctx.spec(fb_comm, b0),
                )
                hom_inv_a = ctx.spec(
                    ctx.mp(
                        ctx.spec(
                            ctx.mp(
                                ctx.spec(
                                    ctx.mp(
                                        ctx.spec(ctx.thm(G.hom_inv, sorts={A: A, B: B}), *g1.ops),
                                        hg1,
                                    ),
                                    *g2.ops,
                                ),
                                hg2,
                            ),
                            phi0,
                        ),
                        hhom,
                    ),
                    a0,
                )
                in_ker = chain(
                    ctx,
                    ctx.spec(hhom, _app(g1.inv, a0), b0),
                    ctx.congr(hom_inv_a, (y_b, _app2(g2.mul, y_b, _app(phi0, b0)))),
                    ctx.congr(
                        ctx.symm(phi_eq), (y_b, _app2(g2.mul, _app(g2.inv, _app(phi0, a0)), y_b))
                    ),
                    _g_law(ctx, g2, hg2, G.inv_mul_cancel, _app(phi0, a0)),
                )
                p_eq = ctx.mp(ctx.and_right(ctx.spec(hiff, a0, b0)), in_ker)
                ctx.exact(chain(ctx, ctx.symm(ha0), p_eq, hb0))
            with ctx.focus():  # surjective
                y0 = ctx.intro()
                a0, ha0 = ctx.obtain(ctx.spec(hsurj_phi, y0))
                ctx.exists(_app(p0, a0))
                ctx.exact(ctx.trans(ctx.spec(fb_comm, a0), ha0))
    with ctx.focus():
        ctx.exact(fb_comm)


# --- quotient commutative rings and First Isomorphism Theorem for rings ----------------


def _r_add_g(r: CommRing) -> Group:
    return Group(r.carrier, r.add, r.zero, r.neg)


def _r_add_hg(ctx: ProofContext, r: CommRing, hr: Fact) -> Fact:
    return r.part(ctx, hr, "add_group")


@quotient.theorem
def ideal_rel_equiv() -> Prop:
    return R1.forall(
        ForAll(
            I_set,
            is_ideal(R1.add, R1.mul, R1.zero, R1.neg, I_set)
            >> is_equivalence(ideal_rel(R1.add, R1.neg, I_set)),
        )
    )


@quotient.proof(ideal_rel_equiv)
def _prove_ideal_rel_equiv(ctx: ProofContext) -> None:
    r, hr = RG._open(ctx, CommRing, A)
    i0 = ctx.intro()
    hid = ctx.intro()
    i_zero = ctx.and_left(ctx.and_left(ctx.and_left(hid)))
    i_add = ctx.and_right(ctx.and_left(ctx.and_left(hid)))
    i_neg = ctx.and_right(ctx.and_left(hid))
    ctx.split()
    ctx.split()
    with ctx.focus():  # reflexive: a + (-a) = 0 ∈ I
        a0 = ctx.intro()
        eq0 = ctx.have(Eq(_app2(r.add, a0, _app(r.neg, a0)), r.zero))
        with ctx.focus():
            ctx.ring(using=hr)
        ctx.exact(ctx.subst(ctx.symm(eq0), i_zero, (c_v, mem(c_v, i0))))
    with ctx.focus():  # symmetric: a + (-b) ∈ I → -(a + (-b)) = b + (-a) ∈ I
        a0, b0 = ctx.intro(), ctx.intro()
        hab = ctx.intro()
        neg_in = ctx.mp(ctx.spec(i_neg, _app2(r.add, a0, _app(r.neg, b0))), hab)
        eq_s = ctx.have(
            Eq(_app(r.neg, _app2(r.add, a0, _app(r.neg, b0))), _app2(r.add, b0, _app(r.neg, a0)))
        )
        with ctx.focus():
            ctx.ring(using=hr)
        ctx.exact(ctx.subst(eq_s, neg_in, (c_v, mem(c_v, i0))))
    with ctx.focus():  # transitive: (a - b) + (b - c) = a - c ∈ I
        a0, b0, c0 = ctx.intro(), ctx.intro(), ctx.intro()
        hab, hbc = ctx.intro(), ctx.intro()
        sum_in = ctx.mp(
            ctx.mp(
                ctx.spec(
                    i_add, _app2(r.add, a0, _app(r.neg, b0)), _app2(r.add, b0, _app(r.neg, c0))
                ),
                hab,
            ),
            hbc,
        )
        eq_t = ctx.have(
            Eq(
                _app2(r.add, _app2(r.add, a0, _app(r.neg, b0)), _app2(r.add, b0, _app(r.neg, c0))),
                _app2(r.add, a0, _app(r.neg, c0)),
            )
        )
        with ctx.focus():
            ctx.ring(using=hr)
        ctx.exact(ctx.subst(eq_t, sum_in, (c_v, mem(c_v, i0))))


@quotient.theorem
def ideal_rel_add_respects() -> Prop:
    return R1.forall(
        ForAll(
            I_set,
            is_ideal(R1.add, R1.mul, R1.zero, R1.neg, I_set)
            >> respects2(ideal_rel(R1.add, R1.neg, I_set), R1.add),
        )
    )


@quotient.proof(ideal_rel_add_respects)
def _prove_ideal_rel_add_respects(ctx: ProofContext) -> None:
    r, hr = RG._open(ctx, CommRing, A)
    i0 = ctx.intro()
    hid = ctx.intro()
    i_add = ctx.and_right(ctx.and_left(ctx.and_left(hid)))
    x1, x2, y1, y2 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    sum_in = ctx.mp(
        ctx.mp(
            ctx.spec(i_add, _app2(r.add, x1, _app(r.neg, y1)), _app2(r.add, x2, _app(r.neg, y2))),
            h1,
        ),
        h2,
    )
    eq_a = ctx.have(
        Eq(
            _app2(r.add, _app2(r.add, x1, _app(r.neg, y1)), _app2(r.add, x2, _app(r.neg, y2))),
            _app2(r.add, _app2(r.add, x1, x2), _app(r.neg, _app2(r.add, y1, y2))),
        )
    )
    with ctx.focus():
        ctx.ring(using=hr)
    ctx.exact(ctx.subst(eq_a, sum_in, (c_v, mem(c_v, i0))))


@quotient.theorem
def ideal_rel_mul_respects() -> Prop:
    return R1.forall(
        ForAll(
            I_set,
            is_ideal(R1.add, R1.mul, R1.zero, R1.neg, I_set)
            >> respects2(ideal_rel(R1.add, R1.neg, I_set), R1.mul),
        )
    )


@quotient.proof(ideal_rel_mul_respects)
def _prove_ideal_rel_mul_respects(ctx: ProofContext) -> None:
    r, hr = RG._open(ctx, CommRing, A)
    i0 = ctx.intro()
    hid = ctx.intro()
    i_add = ctx.and_right(ctx.and_left(ctx.and_left(hid)))
    i_abs = ctx.and_right(hid)
    x1, x2, y1, y2 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    # x1*x2 - y1*y2 = x2*(x1 - y1) + y1*(x2 - y2) ∈ I
    p1 = ctx.mp(ctx.spec(i_abs, x2, _app2(r.add, x1, _app(r.neg, y1))), h1)
    p2 = ctx.mp(ctx.spec(i_abs, y1, _app2(r.add, x2, _app(r.neg, y2))), h2)
    sum_in = ctx.mp(
        ctx.mp(
            ctx.spec(
                i_add,
                _app2(r.mul, x2, _app2(r.add, x1, _app(r.neg, y1))),
                _app2(r.mul, y1, _app2(r.add, x2, _app(r.neg, y2))),
            ),
            p1,
        ),
        p2,
    )
    eq_m = ctx.have(
        Eq(
            _app2(
                r.add,
                _app2(r.mul, x2, _app2(r.add, x1, _app(r.neg, y1))),
                _app2(r.mul, y1, _app2(r.add, x2, _app(r.neg, y2))),
            ),
            _app2(r.add, _app2(r.mul, x1, x2), _app(r.neg, _app2(r.mul, y1, y2))),
        )
    )
    with ctx.focus():
        ctx.ring(using=hr)
    ctx.exact(ctx.subst(eq_m, sum_in, (c_v, mem(c_v, i0))))


@quotient.theorem
def ideal_rel_neg_respects() -> Prop:
    return R1.forall(
        ForAll(
            [I_set, a_v, b_v],
            is_ideal(R1.add, R1.mul, R1.zero, R1.neg, I_set)
            >> (
                _rel_app(ideal_rel(R1.add, R1.neg, I_set), a_v, b_v)
                >> _rel_app(ideal_rel(R1.add, R1.neg, I_set), R1.neg(a_v), R1.neg(b_v))
            ),
        )
    )


@quotient.proof(ideal_rel_neg_respects)
def _prove_ideal_rel_neg_respects(ctx: ProofContext) -> None:
    r, hr = RG._open(ctx, CommRing, A)
    i0, a0, b0 = ctx.intro(), ctx.intro(), ctx.intro()
    hid, hab = ctx.intro(), ctx.intro()
    i_neg = ctx.and_right(ctx.and_left(hid))
    neg_in = ctx.mp(ctx.spec(i_neg, _app2(r.add, a0, _app(r.neg, b0))), hab)
    eq_n = ctx.have(
        Eq(
            _app(r.neg, _app2(r.add, a0, _app(r.neg, b0))),
            _app2(r.add, _app(r.neg, a0), _app(r.neg, _app(r.neg, b0))),
        )
    )
    with ctx.focus():
        ctx.ring(using=hr)
    ctx.exact(ctx.subst(eq_n, neg_in, (c_v, mem(c_v, i0))))


@quotient.theorem
def quotient_ring_exists() -> Prop:
    return R1.forall(
        ForAll(
            [I_set, proj_v],
            is_ideal(R1.add, R1.mul, R1.zero, R1.neg, I_set)
            >> (
                is_quotient(ideal_rel(R1.add, R1.neg, I_set), proj_v)
                >> Exists(
                    [add_q_v, mul_q_v, neg_q_v],
                    And(
                        And(
                            _rename_q(
                                is_comm_ring(
                                    add_q_v,
                                    mul_q_v,
                                    _app(proj_v, R1.zero),
                                    _app(proj_v, R1.one),
                                    neg_q_v,
                                )
                            ),
                            is_ring_hom(
                                R1.add,
                                R1.mul,
                                R1.one,
                                add_q_v,
                                mul_q_v,
                                _app(proj_v, R1.one),
                                proj_v,
                            ),
                        ),
                        And(
                            ForAll(
                                a_v, Eq(_app(neg_q_v, _app(proj_v, a_v)), _app(proj_v, R1.neg(a_v)))
                            ),
                            Eq(kernel(proj_v, _app(proj_v, R1.zero)), I_set),
                        ),
                    ),
                )
            ),
        )
    )


@quotient.proof(quotient_ring_exists)
def _prove_quotient_ring_exists(ctx: ProofContext) -> None:
    r, hr = RG._open(ctx, CommRing, A)
    i0, p0 = ctx.intro(), ctx.intro()
    hid, hq = ctx.intro(), ctx.intro()
    hsurj, hiff = ctx.and_left(hq), ctx.and_right(hq)
    irel = ideal_rel(r.add, r.neg, i0)
    aq, haq = ctx.obtain(
        ctx.mp(
            ctx.mp(
                ctx.spec(ctx.thm(quotient_lift2_exists, sorts={A: A, Q: Q}), irel, p0, r.add), hq
            ),
            ctx.mp(ctx.spec(r.use(ctx, ideal_rel_add_respects, hr), i0), hid),
        )
    )
    mq, hmq = ctx.obtain(
        ctx.mp(
            ctx.mp(
                ctx.spec(ctx.thm(quotient_lift2_exists, sorts={A: A, Q: Q}), irel, p0, r.mul), hq
            ),
            ctx.mp(ctx.spec(r.use(ctx, ideal_rel_mul_respects, hr), i0), hid),
        )
    )
    neg_fn = Lam(a_v, _app(p0, _app(r.neg, a_v)))
    hresp_neg = ctx.have(respects(irel, neg_fn))
    with ctx.focus():
        a0, b0 = ctx.intro(), ctx.intro()
        hab = ctx.intro()
        rn = ctx.mp(ctx.mp(ctx.spec(r.use(ctx, ideal_rel_neg_respects, hr), i0, a0, b0), hid), hab)
        ctx.exact(ctx.mp(ctx.and_right(ctx.spec(hiff, _app(r.neg, a0), _app(r.neg, b0))), rn))
    nq, hnq = ctx.obtain(
        ctx.mp(
            ctx.mp(
                ctx.spec(ctx.thm(quotient_lift_exists, sorts={A: A, B: Q, Q: Q}), irel, p0, neg_fn),
                hq,
            ),
            hresp_neg,
        )
    )

    def _by_ring_law(n_vars: int) -> None:
        qs = [ctx.intro() for _ in range(n_vars)]
        reps = [ctx.obtain(ctx.spec(hsurj, q_)) for q_ in qs]
        for a_, ha_ in reps:
            ctx.rewrite(ctx.symm(ha_))

        # Push proj out of aq, mq, nq using haq, hmq, hnq
        # Target is Eq(lhs, rhs) where both reduce to p0(expr)
        def _unwrap_p0(t: Term) -> Term:
            assert t._node[0] == "call" and t._node[1] == p0
            res = t._node[2][0]
            assert isinstance(res, Term)
            return res

        def _push_proj(t: Term) -> Fact:
            node = t._node
            if node[0] == "call" and node[1] == p0:
                return ctx.refl(t)
            if node[0] == "call" and node[1] == nq:
                arg = node[2][0]
                assert isinstance(arg, Term)
                f1 = _push_proj(arg)
                x1 = _unwrap_p0(f1.prop.sides[1])
                return chain(ctx, congr_args(ctx, nq, (arg,), (f1,)), ctx.spec(hnq, x1))
            if node[0] == "call" and node[1] == aq:
                arg1, arg2 = node[2][0], node[2][1]
                assert isinstance(arg1, Term) and isinstance(arg2, Term)
                f1, f2 = _push_proj(arg1), _push_proj(arg2)
                x1, x2 = _unwrap_p0(f1.prop.sides[1]), _unwrap_p0(f2.prop.sides[1])
                return chain(
                    ctx, congr_args(ctx, aq, (arg1, arg2), (f1, f2)), ctx.spec(haq, x1, x2)
                )
            if node[0] == "call" and node[1] == mq:
                arg1, arg2 = node[2][0], node[2][1]
                assert isinstance(arg1, Term) and isinstance(arg2, Term)
                f1, f2 = _push_proj(arg1), _push_proj(arg2)
                x1, x2 = _unwrap_p0(f1.prop.sides[1]), _unwrap_p0(f2.prop.sides[1])
                return chain(
                    ctx, congr_args(ctx, mq, (arg1, arg2), (f1, f2)), ctx.spec(hmq, x1, x2)
                )
            return ctx.refl(t)

        lhs_t, rhs_t = ctx.goals[0].target.sides
        fl, fr = _push_proj(lhs_t), _push_proj(rhs_t)
        al, ar = _unwrap_p0(fl.prop.sides[1]), _unwrap_p0(fr.prop.sides[1])
        eq_base = ctx.have(Eq(al, ar))
        with ctx.focus():
            ctx.ring(using=hr)
        ctx.exact(chain(ctx, fl, ctx.congr(eq_base, (a_v, _app(p0, a_v))), ctx.symm(fr)))

    ctx.exists(aq)
    ctx.exists(mq)
    ctx.exists(nq)
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():  # is_comm_ring = ((comm_group ∧ comm_monoid) ∧ left_distrib)
            ctx.split()
            with ctx.focus():  # comm_group ∧ comm_monoid
                ctx.split()
                with ctx.focus():  # comm_group = (group ∧ comm)
                    ctx.split()
                    with ctx.focus():  # group = ((monoid ∧ neg_add) ∧ add_neg)
                        ctx.split()
                        with ctx.focus():
                            ctx.split()
                            with ctx.focus():
                                ctx.split()
                                with ctx.focus():
                                    ctx.split()
                                    with ctx.focus():
                                        _by_ring_law(3)
                                    with ctx.focus():
                                        _by_ring_law(1)
                                with ctx.focus():
                                    _by_ring_law(1)
                            with ctx.focus():
                                _by_ring_law(1)
                        with ctx.focus():
                            _by_ring_law(1)
                    with ctx.focus():
                        _by_ring_law(2)
                with ctx.focus():  # comm_monoid = (((assoc ∧ lid) ∧ rid) ∧ comm)
                    ctx.split()
                    with ctx.focus():
                        ctx.split()
                        with ctx.focus():
                            ctx.split()
                            with ctx.focus():
                                _by_ring_law(3)
                            with ctx.focus():
                                _by_ring_law(1)
                        with ctx.focus():
                            _by_ring_law(1)
                    with ctx.focus():
                        _by_ring_law(2)
            with ctx.focus():  # left_distrib
                _by_ring_law(3)
        with ctx.focus():  # is_ring_hom
            ctx.split()
            with ctx.focus():
                ctx.split()
                with ctx.focus():
                    a0, b0 = ctx.intro(), ctx.intro()
                    ctx.exact(ctx.symm(ctx.spec(haq, a0, b0)))
                with ctx.focus():
                    a0, b0 = ctx.intro(), ctx.intro()
                    ctx.exact(ctx.symm(ctx.spec(hmq, a0, b0)))
            with ctx.focus():
                ctx.rfl()
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.exact(hnq)
        with ctx.focus():  # kernel(p0, p0(0)) = i0
            ctx.apply(ctx.thm(set_ext, sorts={A: A}))
            a0 = ctx.intro()
            ia = ctx.spec(hiff, a0, r.zero)
            eq_a0 = ctx.have(Eq(_app2(r.add, a0, _app(r.neg, r.zero)), a0))
            with ctx.focus():
                ctx.ring(using=hr)
            ctx.split()
            with ctx.focus():
                hker = ctx.intro()
                ctx.exact(ctx.subst(eq_a0, ctx.mp(ctx.and_left(ia), hker), (c_v, mem(c_v, i0))))
            with ctx.focus():
                ha_i = ctx.intro()
                ctx.exact(
                    ctx.mp(ctx.and_right(ia), ctx.subst(ctx.symm(eq_a0), ha_i, (c_v, mem(c_v, i0))))
                )


@quotient.theorem
def quotient_ring_ump() -> Prop:
    return R1.forall(
        R2.forall(
            ForAll(
                [I_set, proj_v, add_q_v, mul_q_v, phi],
                is_ideal(R1.add, R1.mul, R1.zero, R1.neg, I_set)
                >> (
                    is_quotient(ideal_rel(R1.add, R1.neg, I_set), proj_v)
                    >> (
                        is_ring_hom(
                            R1.add, R1.mul, R1.one, add_q_v, mul_q_v, _app(proj_v, R1.one), proj_v
                        )
                        >> (
                            is_ring_hom(R1.add, R1.mul, R1.one, R2.add, R2.mul, R2.one, phi)
                            >> (
                                subset(I_set, kernel(phi, R2.zero))
                                >> Exists(
                                    fb_qb,
                                    And(
                                        And(
                                            is_ring_hom(
                                                add_q_v,
                                                mul_q_v,
                                                _app(proj_v, R1.one),
                                                R2.add,
                                                R2.mul,
                                                R2.one,
                                                fb_qb,
                                            ),
                                            ForAll(
                                                a_v,
                                                Eq(_app(fb_qb, _app(proj_v, a_v)), _app(phi, a_v)),
                                            ),
                                        ),
                                        ForAll(
                                            fb2_qb,
                                            ForAll(
                                                a_v,
                                                Eq(_app(fb2_qb, _app(proj_v, a_v)), _app(phi, a_v)),
                                            )
                                            >> Eq(fb2_qb, fb_qb),
                                        ),
                                    ),
                                )
                            )
                        )
                    )
                ),
            )
        )
    )


@quotient.proof(quotient_ring_ump)
def _prove_quotient_ring_ump(ctx: ProofContext) -> None:
    r1, hr1 = RG._open(ctx, CommRing, A)
    r2, hr2 = RG._open(ctx, CommRing, B)
    i0, p0, _aq0, _mq0, phi0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    _hid, hq, hphom, hhom, hsub_ker = (
        ctx.intro(),
        ctx.intro(),
        ctx.intro(),
        ctx.intro(),
        ctx.intro(),
    )
    hsurj = ctx.and_left(hq)
    irel = ideal_rel(r1.add, r1.neg, i0)
    hresp = ctx.have(respects(irel, phi0))
    with ctx.focus():
        a0, b0 = ctx.intro(), ctx.intro()
        hab = ctx.intro()
        phi_diff = ctx.mp(ctx.spec(hsub_ker, _app2(r1.add, a0, _app(r1.neg, b0))), hab)
        hom_neg_b = ctx.spec(
            ctx.mp(
                ctx.spec(
                    ctx.mp(
                        ctx.spec(
                            ctx.mp(
                                ctx.spec(ctx.thm(RG.ring_hom_neg, sorts={A: A, B: B}), *r1.ops), hr1
                            ),
                            *r2.ops,
                        ),
                        hr2,
                    ),
                    phi0,
                ),
                hhom,
            ),
            b0,
        )
        add_hom = ctx.and_left(ctx.and_left(hhom))
        eq_diff = chain(
            ctx,
            ctx.congr(ctx.symm(hom_neg_b), (y_b, _app2(r2.add, _app(phi0, a0), y_b))),
            ctx.symm(ctx.spec(add_hom, a0, _app(r1.neg, b0))),
            phi_diff,
        )
        eq_ab = ctx.have(
            Eq(
                _app(phi0, a0),
                _app2(
                    r2.add,
                    _app2(r2.add, _app(phi0, a0), _app(r2.neg, _app(phi0, b0))),
                    _app(phi0, b0),
                ),
            )
        )
        with ctx.focus():
            ctx.ring(using=hr2)
        eq_0b = ctx.have(Eq(_app2(r2.add, r2.zero, _app(phi0, b0)), _app(phi0, b0)))
        with ctx.focus():
            ctx.ring(using=hr2)
        ctx.exact(
            chain(
                ctx,
                eq_ab,
                ctx.congr(eq_diff, (y_b, _app2(r2.add, y_b, _app(phi0, b0)))),
                eq_0b,
            )
        )
    fb0, hfb = ctx.obtain(
        ctx.mp(
            ctx.mp(
                ctx.spec(ctx.thm(quotient_lift_exists, sorts={A: A, B: B, Q: Q}), irel, p0, phi0),
                hq,
            ),
            hresp,
        )
    )
    ctx.exists(fb0)
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():  # is_ring_hom
            ctx.split()
            with ctx.focus():
                ctx.split()
                with ctx.focus():  # add
                    x_q, y_q = ctx.intro(), ctx.intro()
                    a0, ha0 = ctx.obtain(ctx.spec(hsurj, x_q))
                    b0, hb0 = ctx.obtain(ctx.spec(hsurj, y_q))
                    ctx.rewrite(ctx.symm(ha0))
                    ctx.rewrite(ctx.symm(hb0))
                    ctx.rewrite(ctx.symm(ctx.spec(ctx.and_left(ctx.and_left(hphom)), a0, b0)))
                    ctx.rewrite(ctx.spec(hfb, _app2(r1.add, a0, b0)))
                    ctx.rewrite(ctx.spec(hfb, a0))
                    ctx.rewrite(ctx.spec(hfb, b0))
                    ctx.exact(ctx.spec(ctx.and_left(ctx.and_left(hhom)), a0, b0))
                with ctx.focus():  # mul
                    x_q, y_q = ctx.intro(), ctx.intro()
                    a0, ha0 = ctx.obtain(ctx.spec(hsurj, x_q))
                    b0, hb0 = ctx.obtain(ctx.spec(hsurj, y_q))
                    ctx.rewrite(ctx.symm(ha0))
                    ctx.rewrite(ctx.symm(hb0))
                    ctx.rewrite(ctx.symm(ctx.spec(ctx.and_right(ctx.and_left(hphom)), a0, b0)))
                    ctx.rewrite(ctx.spec(hfb, _app2(r1.mul, a0, b0)))
                    ctx.rewrite(ctx.spec(hfb, a0))
                    ctx.rewrite(ctx.spec(hfb, b0))
                    ctx.exact(ctx.spec(ctx.and_right(ctx.and_left(hhom)), a0, b0))
            with ctx.focus():  # one
                ctx.exact(ctx.trans(ctx.spec(hfb, r1.one), ctx.and_right(hhom)))
        with ctx.focus():
            ctx.exact(hfb)
    with ctx.focus():
        fb2 = ctx.intro()
        hfb2 = ctx.intro()
        ctx.exact(
            ctx.mp(
                ctx.mp(
                    ctx.mp(
                        ctx.spec(
                            ctx.thm(quotient_lift_unique, sorts={A: A, B: B, Q: Q}),
                            irel,
                            p0,
                            phi0,
                            fb2,
                            fb0,
                        ),
                        hq,
                    ),
                    hfb2,
                ),
                hfb,
            )
        )


@quotient.theorem
def ring_first_isomorphism() -> Prop:
    return R1.forall(
        R2.forall(
            ForAll(
                [proj_v, add_q_v, mul_q_v, phi],
                is_ring_hom(R1.add, R1.mul, R1.one, R2.add, R2.mul, R2.one, phi)
                >> (
                    surjective(phi)
                    >> (
                        is_quotient(ideal_rel(R1.add, R1.neg, kernel(phi, R2.zero)), proj_v)
                        >> (
                            is_ring_hom(
                                R1.add,
                                R1.mul,
                                R1.one,
                                add_q_v,
                                mul_q_v,
                                _app(proj_v, R1.one),
                                proj_v,
                            )
                            >> Exists(
                                fb_qb,
                                And(
                                    And(
                                        is_ring_hom(
                                            add_q_v,
                                            mul_q_v,
                                            _app(proj_v, R1.one),
                                            R2.add,
                                            R2.mul,
                                            R2.one,
                                            fb_qb,
                                        ),
                                        bijective(fb_qb),
                                    ),
                                    ForAll(a_v, Eq(_app(fb_qb, _app(proj_v, a_v)), _app(phi, a_v))),
                                ),
                            )
                        )
                    )
                ),
            )
        )
    )


@quotient.proof(ring_first_isomorphism)
def _prove_ring_first_isomorphism(ctx: ProofContext) -> None:
    r1, hr1 = RG._open(ctx, CommRing, A)
    r2, hr2 = RG._open(ctx, CommRing, B)
    p0, aq0, mq0, phi0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hhom, hsurj_phi, hq, hphom = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hsurj_p, hiff = ctx.and_left(hq), ctx.and_right(hq)
    ker_phi = kernel(phi0, r2.zero)
    hid = ctx.mp(
        ctx.spec(
            ctx.mp(
                ctx.spec(
                    ctx.mp(ctx.spec(ctx.thm(RG.kernel_ideal, sorts={A: A, B: B}), *r1.ops), hr1),
                    *r2.ops,
                ),
                hr2,
            ),
            phi0,
        ),
        hhom,
    )
    hsub_refl = ctx.have(subset(ker_phi, ker_phi))
    with ctx.focus():
        _x = ctx.intro()
        ctx.exact(ctx.intro())
    fb0, hfb_all = ctx.obtain(
        ctx.mp(
            ctx.mp(
                ctx.mp(
                    ctx.mp(
                        ctx.mp(
                            ctx.spec(
                                ctx.mp(
                                    ctx.spec(
                                        ctx.mp(
                                            ctx.spec(
                                                ctx.thm(
                                                    quotient_ring_ump, sorts={A: A, B: B, Q: Q}
                                                ),
                                                *r1.ops,
                                            ),
                                            hr1,
                                        ),
                                        *r2.ops,
                                    ),
                                    hr2,
                                ),
                                ker_phi,
                                p0,
                                aq0,
                                mq0,
                                phi0,
                            ),
                            hid,
                        ),
                        hq,
                    ),
                    hphom,
                ),
                hhom,
            ),
            hsub_refl,
        )
    )
    fb_hom = ctx.and_left(ctx.and_left(hfb_all))
    fb_comm = ctx.and_right(ctx.and_left(hfb_all))
    ctx.exists(fb0)
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.exact(fb_hom)
        with ctx.focus():
            ctx.split()
            with ctx.focus():  # injective
                x_q, y_q = ctx.intro(), ctx.intro()
                heq = ctx.intro()
                a0, ha0 = ctx.obtain(ctx.spec(hsurj_p, x_q))
                b0, hb0 = ctx.obtain(ctx.spec(hsurj_p, y_q))
                phi_eq = chain(
                    ctx,
                    ctx.symm(ctx.spec(fb_comm, a0)),
                    ctx.congr(ha0, (q1, _app(fb0, q1))),
                    heq,
                    ctx.congr(ctx.symm(hb0), (q1, _app(fb0, q1))),
                    ctx.spec(fb_comm, b0),
                )
                hom_neg_b = ctx.spec(
                    ctx.mp(
                        ctx.spec(
                            ctx.mp(
                                ctx.spec(
                                    ctx.mp(
                                        ctx.spec(
                                            ctx.thm(RG.ring_hom_neg, sorts={A: A, B: B}), *r1.ops
                                        ),
                                        hr1,
                                    ),
                                    *r2.ops,
                                ),
                                hr2,
                            ),
                            phi0,
                        ),
                        hhom,
                    ),
                    b0,
                )
                add_hom = ctx.and_left(ctx.and_left(hhom))
                eq_zero = ctx.have(
                    Eq(_app2(r2.add, _app(phi0, b0), _app(r2.neg, _app(phi0, b0))), r2.zero)
                )
                with ctx.focus():
                    ctx.ring(using=hr2)
                in_ker = chain(
                    ctx,
                    ctx.spec(add_hom, a0, _app(r1.neg, b0)),
                    ctx.congr(hom_neg_b, (y_b, _app2(r2.add, _app(phi0, a0), y_b))),
                    ctx.congr(phi_eq, (y_b, _app2(r2.add, y_b, _app(r2.neg, _app(phi0, b0))))),
                    eq_zero,
                )
                p_eq = ctx.mp(ctx.and_right(ctx.spec(hiff, a0, b0)), in_ker)
                ctx.exact(chain(ctx, ctx.symm(ha0), p_eq, hb0))
            with ctx.focus():  # surjective
                y0 = ctx.intro()
                a0, ha0 = ctx.obtain(ctx.spec(hsurj_phi, y0))
                ctx.exists(_app(p0, a0))
                ctx.exact(ctx.trans(ctx.spec(fb_comm, a0), ha0))
    with ctx.focus():
        ctx.exact(fb_comm)


# --- non-commutative rings and subrings ------------------------------------------------


@quotient.theorem
def comm_ring_is_ring() -> Prop:
    return R1.forall(is_ring(R1.add, R1.mul, R1.zero, R1.one, R1.neg))


@quotient.proof(comm_ring_is_ring)
def _prove_comm_ring_is_ring(ctx: ProofContext) -> None:
    _r, hr = RG._open(ctx, CommRing, A)
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.exact(ctx.and_left(ctx.and_left(hr)))
        with ctx.focus():
            ctx.exact(ctx.and_left(ctx.and_right(ctx.and_left(hr))))
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.exact(ctx.and_right(hr))
        with ctx.focus():
            ctx.intro()
            ctx.intro()
            ctx.intro()
            ctx.ring(using=hr)


@quotient.theorem
def ring_zero_mul() -> Prop:
    return ForAll(
        [*R1.ops, a_v],
        is_ring(R1.add, R1.mul, R1.zero, R1.one, R1.neg) >> Eq(R1.mul(R1.zero, a_v), R1.zero),
    )


@quotient.proof(ring_zero_mul)
def _prove_ring_zero_mul(ctx: ProofContext) -> None:
    add0, mul0, zero0, _one0, neg0, a0 = (ctx.intro() for _ in range(6))
    hr = ctx.intro()
    hcg = ctx.and_left(ctx.and_left(hr))
    hg = CommGroup(A, add0, zero0, neg0).part(ctx, hcg, "group")
    ag = Group(A, add0, zero0, neg0)
    rdist = ctx.and_right(ctx.and_right(hr))
    # 0*a + 0*a = (0 + 0)*a = 0*a = 0*a + 0 => 0*a = 0
    z_a = _app2(mul0, zero0, a0)
    eq1 = chain(
        ctx,
        ctx.symm(ctx.spec(rdist, zero0, zero0, a0)),
        ctx.congr(_gm_law(ctx, ag, hg, G.one_mul, zero0), (c_v, _app2(mul0, c_v, a0))),
        ctx.symm(_gm_law(ctx, ag, hg, G.mul_one, z_a)),
    )
    ctx.exact(ctx.mp(_g_law(ctx, ag, hg, G.mul_left_cancel, z_a, z_a, zero0), eq1))


@quotient.theorem
def ring_mul_zero() -> Prop:
    return ForAll(
        [*R1.ops, a_v],
        is_ring(R1.add, R1.mul, R1.zero, R1.one, R1.neg) >> Eq(R1.mul(a_v, R1.zero), R1.zero),
    )


@quotient.proof(ring_mul_zero)
def _prove_ring_mul_zero(ctx: ProofContext) -> None:
    add0, mul0, zero0, _one0, neg0, a0 = (ctx.intro() for _ in range(6))
    hr = ctx.intro()
    hcg = ctx.and_left(ctx.and_left(hr))
    hg = CommGroup(A, add0, zero0, neg0).part(ctx, hcg, "group")
    ag = Group(A, add0, zero0, neg0)
    ldist = ctx.and_left(ctx.and_right(hr))
    a_z = _app2(mul0, a0, zero0)
    eq1 = chain(
        ctx,
        ctx.symm(ctx.spec(ldist, a0, zero0, zero0)),
        ctx.congr(_gm_law(ctx, ag, hg, G.one_mul, zero0), (c_v, _app2(mul0, a0, c_v))),
        ctx.symm(_gm_law(ctx, ag, hg, G.mul_one, a_z)),
    )
    ctx.exact(ctx.mp(_g_law(ctx, ag, hg, G.mul_left_cancel, a_z, a_z, zero0), eq1))


@quotient.theorem
def ring_neg_mul() -> Prop:
    return ForAll(
        [*R1.ops, a_v, b_v],
        is_ring(R1.add, R1.mul, R1.zero, R1.one, R1.neg)
        >> Eq(R1.mul(R1.neg(a_v), b_v), R1.neg(R1.mul(a_v, b_v))),
    )


@quotient.proof(ring_neg_mul)
def _prove_ring_neg_mul(ctx: ProofContext) -> None:
    add0, mul0, zero0, one0, neg0, a0, b0 = (ctx.intro() for _ in range(7))
    hr = ctx.intro()
    hcg = ctx.and_left(ctx.and_left(hr))
    hg = CommGroup(A, add0, zero0, neg0).part(ctx, hcg, "group")
    ag = Group(A, add0, zero0, neg0)
    rdist = ctx.and_right(ctx.and_right(hr))
    zm = ctx.mp(
        ctx.spec(ctx.thm(ring_zero_mul, sorts={A: A}), add0, mul0, zero0, one0, neg0, b0), hr
    )
    eq0 = chain(
        ctx,
        ctx.symm(ctx.spec(rdist, a0, _app(neg0, a0), b0)),
        ctx.congr(_g_law(ctx, ag, hg, G.mul_inv_cancel, a0), (c_v, _app2(mul0, c_v, b0))),
        zm,
    )
    ctx.exact(
        ctx.mp(
            _g_law(ctx, ag, hg, G.inv_unique, _app2(mul0, a0, b0), _app2(mul0, _app(neg0, a0), b0)),
            eq0,
        )
    )


@quotient.theorem
def ring_mul_neg() -> Prop:
    return ForAll(
        [*R1.ops, a_v, b_v],
        is_ring(R1.add, R1.mul, R1.zero, R1.one, R1.neg)
        >> Eq(R1.mul(a_v, R1.neg(b_v)), R1.neg(R1.mul(a_v, b_v))),
    )


@quotient.proof(ring_mul_neg)
def _prove_ring_mul_neg(ctx: ProofContext) -> None:
    add0, mul0, zero0, one0, neg0, a0, b0 = (ctx.intro() for _ in range(7))
    hr = ctx.intro()
    hcg = ctx.and_left(ctx.and_left(hr))
    hg = CommGroup(A, add0, zero0, neg0).part(ctx, hcg, "group")
    ag = Group(A, add0, zero0, neg0)
    ldist = ctx.and_left(ctx.and_right(hr))
    mz = ctx.mp(
        ctx.spec(ctx.thm(ring_mul_zero, sorts={A: A}), add0, mul0, zero0, one0, neg0, a0), hr
    )
    eq0 = chain(
        ctx,
        ctx.symm(ctx.spec(ldist, a0, b0, _app(neg0, b0))),
        ctx.congr(_g_law(ctx, ag, hg, G.mul_inv_cancel, b0), (c_v, _app2(mul0, a0, c_v))),
        mz,
    )
    ctx.exact(
        ctx.mp(
            _g_law(ctx, ag, hg, G.inv_unique, _app2(mul0, a0, b0), _app2(mul0, a0, _app(neg0, b0))),
            eq0,
        )
    )


@quotient.theorem
def subring_univ() -> Prop:
    return ForAll(
        [*R1.ops],
        is_subring(R1.add, R1.mul, R1.zero, R1.one, R1.neg, univ(A)),
    )


@quotient.proof(subring_univ)
def _prove_subring_univ(ctx: ProofContext) -> None:
    add0, _mul0, zero0, _one0, neg0 = (ctx.intro() for _ in range(5))
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.exact(ctx.spec(ctx.thm(G.subgroup_univ, sorts={A: A}), add0, zero0, neg0))
        with ctx.focus():
            ctx.exact(ctx.intro())
    with ctx.focus():
        for _ in range(4):
            ctx.intro()
        ctx.exact(ctx.intro())


@quotient.theorem
def subring_inter() -> Prop:
    return ForAll(
        [*R1.ops, S_sub, T_sub],
        is_subring(R1.add, R1.mul, R1.zero, R1.one, R1.neg, S_sub)
        >> (
            is_subring(R1.add, R1.mul, R1.zero, R1.one, R1.neg, T_sub)
            >> is_subring(R1.add, R1.mul, R1.zero, R1.one, R1.neg, inter(S_sub, T_sub))
        ),
    )


@quotient.proof(subring_inter)
def _prove_subring_inter(ctx: ProofContext) -> None:
    add0, _mul0, zero0, _one0, neg0, s0, t0 = (ctx.intro() for _ in range(7))
    hs, ht = ctx.intro(), ctx.intro()
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.exact(
                ctx.mp(
                    ctx.mp(
                        ctx.spec(
                            ctx.thm(G.subgroup_inter, sorts={A: A}), add0, zero0, neg0, s0, t0
                        ),
                        ctx.and_left(ctx.and_left(hs)),
                    ),
                    ctx.and_left(ctx.and_left(ht)),
                )
            )
        with ctx.focus():
            ctx.exact(
                ctx.and_intro(ctx.and_right(ctx.and_left(hs)), ctx.and_right(ctx.and_left(ht)))
            )
    with ctx.focus():
        x0, y0 = ctx.intro(), ctx.intro()
        hx, hy = ctx.intro(), ctx.intro()
        ctx.exact(
            ctx.and_intro(
                ctx.mp(
                    ctx.mp(ctx.spec(ctx.and_right(hs), x0, y0), ctx.and_left(hx)), ctx.and_left(hy)
                ),
                ctx.mp(
                    ctx.mp(ctx.spec(ctx.and_right(ht), x0, y0), ctx.and_right(hx)),
                    ctx.and_right(hy),
                ),
            )
        )
