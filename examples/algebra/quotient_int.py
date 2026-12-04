"""Quotient of Int by the principal ideal 2Z using L4T typedef and alg.quotient (M19).

Run: uv run axw check examples/algebra/quotient_int.py --policy extensional
"""

from axiomweave import And, Eq, Exists, ForAll, Fun, Lam, ProofContext, Prop, Term, Theory, Var
from axiomweave.core.expressions import _rename_bound
from axiomweave.lib.algebra import instances as I
from axiomweave.lib.algebra import quotient as Q
from axiomweave.lib.algebra.structures import is_comm_ring, is_ideal, is_ring_hom, kernel
from axiomweave.lib.hol.relation import equiv_class, equiv_class_eq_iff
from axiomweave.lib.hol.set import Set
from axiomweave.lib.numbers import integer as Z

thy = Theory("examples.quotient_int", imports=[Q.quotient, I.instances])

x, y, k, k1, k2 = (Var(n, Z.Int) for n in ("x", "y", "k", "k1", "k2"))
two_z = Z.add(Z.one, Z.one)
even_ideal = Lam(x, Exists(k, Eq(x, Z.mul(two_z, k))))
z_add, z_mul, z_zero, z_one, z_neg = I.INT.ring.ops
rel_2z = Q.ideal_rel(z_add, z_neg, even_ideal)


@thy.theorem
def even_is_ideal() -> Prop:
    return is_ideal(z_add, z_mul, z_zero, z_neg, even_ideal)


@thy.proof(even_is_ideal)
def _prove_even_is_ideal(ctx: ProofContext) -> None:
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.split()
            with ctx.focus():  # 0 = 2 * 0
                ctx.exists(Z.zero)
                ctx.ring()
            with ctx.focus():  # closed under add
                _a0, _b0 = ctx.intro(), ctx.intro()
                ha, hb = ctx.intro(), ctx.intro()
                ka, hka = ctx.obtain(ha)
                kb, hkb = ctx.obtain(hb)
                ctx.exists(Z.add(ka, kb))
                ctx.rewrite(hka)
                ctx.rewrite(hkb)
                ctx.ring()
        with ctx.focus():  # closed under neg
            ctx.intro()
            ha = ctx.intro()
            ka, hka = ctx.obtain(ha)
            ctx.exists(Z.neg(ka))
            ctx.rewrite(hka)
            ctx.ring()
    with ctx.focus():  # absorbs mul
        r0, _a0 = ctx.intro(), ctx.intro()
        ha = ctx.intro()
        ka, hka = ctx.obtain(ha)
        ctx.exists(Z.mul(r0, ka))
        ctx.rewrite(hka)
        ctx.ring()


@thy.theorem
def rel_2z_equiv() -> Prop:
    from axiomweave.lib.hol.relation import is_equivalence

    return is_equivalence(rel_2z)


@thy.proof(rel_2z_equiv)
def _prove_rel_2z_equiv(ctx: ProofContext) -> None:
    ctx.exact(
        ctx.mp(
            ctx.spec(I.INT.ring.use(ctx, Q.ideal_rel_equiv, ctx.thm(I.int_comm_ring)), even_ideal),
            ctx.thm(even_is_ideal),
        )
    )


C_set = Var("C_set", Set(Z.Int))


ZMod2 = thy.typedef(
    "ZMod2",
    Set(Z.Int),
    Lam(C_set, Exists(x, Eq(C_set, equiv_class(rel_2z, x)))),
)


def _as_term(v: object) -> Term:
    assert isinstance(v, Term)
    return v


@thy.theorem
def mk_z2_exists() -> Prop:
    g = Var("g", Fun(Z.Int, ZMod2))
    return Exists(g, ForAll(x, Eq(_as_term(ZMod2.rep(_as_term(g(x)))), equiv_class(rel_2z, x))))


@thy.proof(mk_z2_exists)
def _prove_mk_z2_exists(ctx: ProofContext) -> None:
    lift = ctx.lift(ZMod2, Lam(x, equiv_class(rel_2z, x)))
    closed = ctx.have(lift.prop.left)
    with ctx.focus():
        x0 = ctx.intro()
        ctx.exists(x0)
        ctx.rfl()
    ctx.exact(ctx.mp(lift, closed))


mk_z2_spec = thy.specify("mk_z2", mk_z2_exists)
x_z = Var("x_z", Z.Int)
mk_z2 = Lam(x_z, _as_term(mk_z2_spec(x_z)))


@thy.theorem
def mk_z2_is_quotient() -> Prop:
    return Q.is_quotient(rel_2z, mk_z2)


@thy.proof(mk_z2_is_quotient)
def _prove_mk_z2_is_quotient(ctx: ProofContext) -> None:
    ctx.split()
    with ctx.focus():  # surjective(mk_z2)
        q0 = ctx.intro()
        x0, hx0 = ctx.obtain(ctx.spec(ctx.thm(ZMod2.pred_law), q0))
        ctx.exists(x0)
        rep_eq = ctx.trans(ctx.spec(ctx.thm(mk_z2_spec), x0), ctx.symm(hx0))
        ctx.exact(ctx.mp(ctx.spec(ctx.thm(ZMod2.inj_law), _as_term(mk_z2_spec(x0)), q0), rep_eq))
    with ctx.focus():  # mk_z2(a) = mk_z2(b) ↔ rel_2z(a, b)
        a0, b0 = ctx.intro(), ctx.intro()
        eq_cl_iff = ctx.mp(
            ctx.spec(ctx.thm(equiv_class_eq_iff, sorts={Q.A: Z.Int}), rel_2z, a0, b0),
            ctx.thm(rel_2z_equiv),
        )
        rep_a = ctx.spec(ctx.thm(mk_z2_spec), a0)
        rep_b = ctx.spec(ctx.thm(mk_z2_spec), b0)
        ctx.split()
        with ctx.focus():
            heq = ctx.intro()
            q_v = Var("_q", ZMod2)
            cl_eq = ctx.trans(
                ctx.trans(ctx.symm(rep_a), ctx.congr(heq, (q_v, _as_term(ZMod2.rep(q_v))))),
                rep_b,
            )
            ctx.exact(ctx.mp(ctx.and_left(eq_cl_iff), cl_eq))
        with ctx.focus():
            hr = ctx.intro()
            cl_eq = ctx.mp(ctx.and_right(eq_cl_iff), hr)
            rep_eq = ctx.trans(ctx.trans(rep_a, cl_eq), ctx.symm(rep_b))
            ctx.exact(
                ctx.mp(
                    ctx.spec(
                        ctx.thm(ZMod2.inj_law), _as_term(mk_z2_spec(a0)), _as_term(mk_z2_spec(b0))
                    ),
                    rep_eq,
                )
            )


add_q = Var("add_q", Fun(ZMod2, ZMod2, ZMod2))
mul_q = Var("mul_q", Fun(ZMod2, ZMod2, ZMod2))
neg_q = Var("neg_q", Fun(ZMod2, ZMod2))


@thy.theorem
def zmod2_quotient_ring() -> Prop:
    """Z / 2Z carries a commutative ring structure with canonical quotient hom mk_z2."""
    cr_q = is_comm_ring(add_q, mul_q, _as_term(mk_z2(Z.zero)), _as_term(mk_z2(Z.one)), neg_q)
    cr_q_ren = _rename_bound(
        cr_q, {"x", "y", "z"}, (cr_q._names or {}).keys() | {"x", "y", "z", "x1", "y1", "z1"}
    )
    assert isinstance(cr_q_ren, Prop)
    return Exists(
        [add_q, mul_q, neg_q],
        And(
            And(
                cr_q_ren,
                is_ring_hom(z_add, z_mul, z_one, add_q, mul_q, _as_term(mk_z2(Z.one)), mk_z2),
            ),
            And(
                ForAll(x_z, Eq(_as_term(neg_q(_as_term(mk_z2(x_z)))), _as_term(mk_z2(Z.neg(x_z))))),
                Eq(kernel(mk_z2, _as_term(mk_z2(Z.zero))), even_ideal),
            ),
        ),
    )


@thy.proof(zmod2_quotient_ring)
def _prove_zmod2_quotient_ring(ctx: ProofContext) -> None:
    inst = ctx.spec(
        ctx.mp(
            ctx.spec(
                ctx.thm(Q.quotient_ring_exists, sorts={Q.A: Z.Int, Q.Q: ZMod2}), *I.INT.ring.ops
            ),
            ctx.thm(I.int_comm_ring),
        ),
        even_ideal,
        mk_z2,
    )
    ctx.exact(ctx.mp(ctx.mp(inst, ctx.thm(even_is_ideal)), ctx.thm(mk_z2_is_quotient)))
