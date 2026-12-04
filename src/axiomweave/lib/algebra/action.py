"""Cyclic groups and group actions (`alg.action`, M19).

Builds on `alg.group`, `alg.binomial.cpow`, and `hol.relation`:
- Cyclic groups: `is_cyclic`, power commutativity laws, and `cyclic_is_comm_group`
  (every cyclic group is abelian).
- Group actions: `is_group_action`, `orbit`, `orbit_rel`, `stabilizer`,
  `act_inv_cancel`, `orbit_rel_equiv`, `stabilizer_subgroup`,
  `action_left_mul_is_action`, and `action_conj_is_action`.
"""

from axiomweave import And, Eq, Exists, ForAll, Fun, Lam, Or, Prop, SortParam, Term, Theory, Var
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.algebra import binomial as BN
from axiomweave.lib.algebra import group as G
from axiomweave.lib.algebra.structures import (
    Group,
    Monoid,
    _carrier,
    _vars,
    is_comm_group,
    is_subgroup,
)
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.hol.relation import is_equivalence, relation
from axiomweave.lib.numbers.quotient import chain

action = Theory("alg.action", imports=[BN.binomial, relation])

A, X = SortParam("A"), SortParam("X")


def _app(f: Term, t: Term) -> Term:
    res = f(t)
    assert isinstance(res, Term)
    return res


def _app2(f: Term, t1: Term, t2: Term) -> Term:
    res = f(t1, t2)
    assert isinstance(res, Term)
    return res


# --- meta-level cyclic group and group action predicates -------------------------------


def is_cyclic(mul: Term, one: Term, inv: Term) -> Prop:
    """∃g. ∀x. ∃n:Nat. x = g^n ∨ x = (g^n)⁻¹."""
    dom = _carrier(("bin", mul), ("const", one), ("un", inv))
    g, x = _vars(dom, (mul, one, inv), "cg", "cx")
    (n,) = _vars(N.Nat, (mul, one, inv), "cn")
    gn = BN.cpow[dom](mul, one, g, n)
    return Exists(g, ForAll(x, Exists(n, Or(Eq(x, gn), Eq(x, _app(inv, gn))))))


def is_group_action(mul: Term, one: Term, act: Term) -> Prop:
    """Left action `act : A → X → X`: act(1, x) = x and act(g1·g2, x) = act(g1, act(g2, x))."""
    dom = _carrier(("bin", mul), ("const", one))
    assert isinstance(act.sort, Fun) and isinstance(act.sort.codomain, Fun)
    x_sort = act.sort.codomain.domain
    g1, g2 = _vars(dom, (mul, one, act), "ag1", "ag2")
    (x,) = _vars(x_sort, (mul, one, act), "ax")
    return And(
        ForAll(x, Eq(_app2(act, one, x), x)),
        ForAll(
            [g1, g2, x], Eq(_app2(act, _app2(mul, g1, g2), x), _app2(act, g1, _app2(act, g2, x)))
        ),
    )


def orbit(act: Term, x: Term) -> Term:
    """Orbit G · x = λy. ∃g. act(g, x) = y."""
    assert isinstance(act.sort, Fun) and isinstance(act.sort.codomain, Fun)
    g_sort = act.sort.domain
    x_sort = act.sort.codomain.domain
    (g,) = _vars(g_sort, (act, x), "og")
    (y,) = _vars(x_sort, (act, x), "oy")
    return Lam(y, Exists(g, Eq(_app2(act, g, x), y)))


def orbit_rel(act: Term) -> Term:
    """Orbit equivalence relation: λx y. ∃g. act(g, x) = y."""
    assert isinstance(act.sort, Fun) and isinstance(act.sort.codomain, Fun)
    g_sort = act.sort.domain
    x_sort = act.sort.codomain.domain
    (g,) = _vars(g_sort, (act,), "rg")
    x, y = _vars(x_sort, (act,), "rx", "ry")
    return Lam([x, y], Exists(g, Eq(_app2(act, g, x), y)))


def stabilizer(act: Term, x: Term) -> Term:
    """Stabilizer G_x = λg. act(g, x) = x."""
    assert isinstance(act.sort, Fun)
    g_sort = act.sort.domain
    (g,) = _vars(g_sort, (act, x), "sg")
    return Lam(g, Eq(_app2(act, g, x), x))


# --- shared variables ------------------------------------------------------------------

M1 = Monoid.over(A)
G1 = Group.over(A)
a, b, g_v = Var("a", A), Var("b", A), Var("g", A)
m, n = Var("m", N.Nat), Var("n", N.Nat)
act_v = Var("act", Fun(A, X, X))
x_v = Var("x_s", X)


def _g_law(ctx: ProofContext, g: Group, hg: Fact, law: object, *terms: Term) -> Fact:
    return g.use(ctx, law, hg, *terms)


def _gm_law(ctx: ProofContext, g: Group, hg: Fact, law: object, *terms: Term) -> Fact:
    return g.monoid.use(ctx, law, g.part(ctx, hg, "monoid"), *terms)


# --- cyclic group theorems -------------------------------------------------------------


@action.theorem
def cpow_add() -> Prop:
    return M1.forall(
        ForAll(
            [g_v, m, n],
            Eq(
                BN.cpow[A](M1.mul, M1.one, g_v, N.add(m, n)),
                M1.mul(BN.cpow[A](M1.mul, M1.one, g_v, m), BN.cpow[A](M1.mul, M1.one, g_v, n)),
            ),
        )
    )


@action.proof(cpow_add)
def _prove_cpow_add(ctx: ProofContext) -> None:
    mon, hm = G._open(ctx, Monoid, A)
    g0 = ctx.intro()
    ctx.induction()
    with ctx.focus():
        n0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(N.zero_add), n0))
        ctx.rewrite(ctx.spec(ctx.thm(BN.cpow_zero, sorts={A: A}), mon.mul, mon.one, g0))
        ctx.exact(ctx.symm(mon.use(ctx, G.one_mul, hm, BN.cpow[A](mon.mul, mon.one, g0, n0))))
    with ctx.focus():
        m0, ih = ctx.intro(), ctx.intro()
        n0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(N.succ_add), m0, n0))
        ctx.rewrite(
            ctx.spec(ctx.thm(BN.cpow_succ, sorts={A: A}), mon.mul, mon.one, g0, N.add(m0, n0))
        )
        ctx.rewrite(ctx.spec(ctx.thm(BN.cpow_succ, sorts={A: A}), mon.mul, mon.one, g0, m0))
        ctx.rewrite(ctx.spec(ih, n0))
        ctx.exact(
            ctx.symm(
                mon.use(
                    ctx,
                    G.mul_assoc,
                    hm,
                    g0,
                    BN.cpow[A](mon.mul, mon.one, g0, m0),
                    BN.cpow[A](mon.mul, mon.one, g0, n0),
                )
            )
        )


@action.theorem
def cpow_comm() -> Prop:
    return M1.forall(
        ForAll(
            [g_v, m, n],
            Eq(
                M1.mul(BN.cpow[A](M1.mul, M1.one, g_v, m), BN.cpow[A](M1.mul, M1.one, g_v, n)),
                M1.mul(BN.cpow[A](M1.mul, M1.one, g_v, n), BN.cpow[A](M1.mul, M1.one, g_v, m)),
            ),
        )
    )


@action.proof(cpow_comm)
def _prove_cpow_comm(ctx: ProofContext) -> None:
    mon, hm = G._open(ctx, Monoid, A)
    g0, m0, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.exact(
        chain(
            ctx,
            ctx.symm(mon.use(ctx, cpow_add, hm, g0, m0, n0)),
            ctx.congr(
                ctx.spec(ctx.thm(N.add_comm), m0, n0),
                (n, BN.cpow[A](mon.mul, mon.one, g0, n)),
            ),
            mon.use(ctx, cpow_add, hm, g0, n0, m0),
        )
    )


@action.theorem
def comm_inv_right() -> Prop:
    """In any group, if a·b = b·a then a·b⁻¹ = b⁻¹·a."""
    return G1.forall(
        ForAll(
            [a, b],
            Eq(G1.mul(a, b), G1.mul(b, a)) >> Eq(G1.mul(a, G1.inv(b)), G1.mul(G1.inv(b), a)),
        )
    )


@action.proof(comm_inv_right)
def _prove_comm_inv_right(ctx: ProofContext) -> None:
    grp, hg = G._open(ctx, Group, A)
    a0, b0 = ctx.intro(), ctx.intro()
    hcomm = ctx.intro()
    ib = _app(grp.inv, b0)
    # b⁻¹·(a·b)·b⁻¹ = b⁻¹·(b·a)·b⁻¹ => a·b⁻¹ = b⁻¹·a
    u = Var("_u", A)
    lhs_simp = chain(
        ctx,
        ctx.symm(_gm_law(ctx, grp, hg, G.one_mul, _app2(grp.mul, a0, ib))),
        ctx.congr(
            ctx.symm(_g_law(ctx, grp, hg, G.inv_mul_cancel, b0)),
            (u, _app2(grp.mul, u, _app2(grp.mul, a0, ib))),
        ),
        _gm_law(ctx, grp, hg, G.mul_assoc, ib, b0, _app2(grp.mul, a0, ib)),
        ctx.congr(
            ctx.symm(_gm_law(ctx, grp, hg, G.mul_assoc, b0, a0, ib)), (u, _app2(grp.mul, ib, u))
        ),
        ctx.congr(ctx.symm(hcomm), (u, _app2(grp.mul, ib, _app2(grp.mul, u, ib)))),
        ctx.congr(_gm_law(ctx, grp, hg, G.mul_assoc, a0, b0, ib), (u, _app2(grp.mul, ib, u))),
        ctx.congr(
            _g_law(ctx, grp, hg, G.mul_inv_cancel, b0),
            (u, _app2(grp.mul, ib, _app2(grp.mul, a0, u))),
        ),
        ctx.congr(_gm_law(ctx, grp, hg, G.mul_one, a0), (u, _app2(grp.mul, ib, u))),
    )
    ctx.exact(lhs_simp)


@action.theorem
def cyclic_is_comm_group() -> Prop:
    """Every cyclic group is commutative."""
    return G1.forall(is_cyclic(G1.mul, G1.one, G1.inv) >> is_comm_group(G1.mul, G1.one, G1.inv))


@action.proof(cyclic_is_comm_group)
def _prove_cyclic_is_comm_group(ctx: ProofContext) -> None:
    grp, hg = G._open(ctx, Group, A)
    hm = grp.part(ctx, hg, "monoid")
    hcyc = ctx.intro()
    g0, hgen = ctx.obtain(hcyc)
    ctx.split()
    with ctx.focus():
        ctx.exact(hg)
    with ctx.focus():
        x0, y0 = ctx.intro(), ctx.intro()
        m0, hm0 = ctx.obtain(ctx.spec(hgen, x0))
        n0, hn0 = ctx.obtain(ctx.spec(hgen, y0))
        gm = BN.cpow[A](grp.mul, grp.one, g0, m0)
        gn = BN.cpow[A](grp.mul, grp.one, g0, n0)
        comm_mn = grp.monoid.use(ctx, cpow_comm, hm, g0, m0, n0)
        hx_pos, hx_neg = ctx.cases(hm0)
        with ctx.focus():
            ctx.rewrite(hx_pos)
            hy_pos, hy_neg = ctx.cases(hn0)
            with ctx.focus():
                ctx.rewrite(hy_pos)
                ctx.exact(comm_mn)
            with ctx.focus():
                ctx.rewrite(hy_neg)
                ctx.exact(ctx.mp(_g_law(ctx, grp, hg, comm_inv_right, gm, gn), comm_mn))
        with ctx.focus():
            ctx.rewrite(hx_neg)
            hy_pos, hy_neg = ctx.cases(hn0)
            with ctx.focus():
                ctx.rewrite(hy_pos)
                ctx.exact(
                    ctx.symm(
                        ctx.mp(_g_law(ctx, grp, hg, comm_inv_right, gn, gm), ctx.symm(comm_mn))
                    )
                )
            with ctx.focus():
                ctx.rewrite(hy_neg)
                # gm⁻¹·gn⁻¹ = (gn·gm)⁻¹ = (gm·gn)⁻¹ = gn⁻¹·gm⁻¹
                ctx.exact(
                    chain(
                        ctx,
                        ctx.symm(_g_law(ctx, grp, hg, G.mul_inv_rev, gn, gm)),
                        ctx.congr(ctx.symm(comm_mn), (a, _app(grp.inv, a))),
                        _g_law(ctx, grp, hg, G.mul_inv_rev, gm, gn),
                    )
                )


# --- group action theorems -------------------------------------------------------------


@action.theorem
def act_inv_cancel() -> Prop:
    return G1.forall(
        ForAll(
            [act_v, g_v, x_v],
            is_group_action(G1.mul, G1.one, act_v)
            >> Eq(_app2(act_v, G1.inv(g_v), _app2(act_v, g_v, x_v)), x_v),
        )
    )


@action.proof(act_inv_cancel)
def _prove_act_inv_cancel(ctx: ProofContext) -> None:
    grp, hg = G._open(ctx, Group, A)
    act0, g0, x0 = ctx.intro(), ctx.intro(), ctx.intro()
    hact = ctx.intro()
    h1, hmul = ctx.and_left(hact), ctx.and_right(hact)
    ctx.exact(
        chain(
            ctx,
            ctx.symm(ctx.spec(hmul, _app(grp.inv, g0), g0, x0)),
            ctx.congr(_g_law(ctx, grp, hg, G.inv_mul_cancel, g0), (a, _app2(act0, a, x0))),
            ctx.spec(h1, x0),
        )
    )


@action.theorem
def orbit_rel_equiv() -> Prop:
    return G1.forall(
        ForAll(act_v, is_group_action(G1.mul, G1.one, act_v) >> is_equivalence(orbit_rel(act_v)))
    )


@action.proof(orbit_rel_equiv)
def _prove_orbit_rel_equiv(ctx: ProofContext) -> None:
    grp, hg = G._open(ctx, Group, A)
    act0 = ctx.intro()
    hact = ctx.intro()
    h1, hmul = ctx.and_left(hact), ctx.and_right(hact)
    ctx.split()
    ctx.split()
    with ctx.focus():  # reflexive: act(1, x) = x
        x0 = ctx.intro()
        ctx.exists(grp.one)
        ctx.exact(ctx.spec(h1, x0))
    with ctx.focus():  # symmetric: act(g, x) = y → act(g⁻¹, y) = x
        x0, _y0 = ctx.intro(), ctx.intro()
        hxy = ctx.intro()
        g0, hg0 = ctx.obtain(hxy)
        ctx.exists(_app(grp.inv, g0))
        ctx.exact(
            chain(
                ctx,
                ctx.congr(ctx.symm(hg0), (x_v, _app2(act0, _app(grp.inv, g0), x_v))),
                ctx.mp(
                    ctx.spec(
                        ctx.mp(ctx.spec(ctx.thm(act_inv_cancel, sorts={A: A, X: X}), *grp.ops), hg),
                        act0,
                        g0,
                        x0,
                    ),
                    hact,
                ),
            )
        )
    with ctx.focus():  # transitive: act(g1, x) = y ∧ act(g2, y) = z → act(g2·g1, x) = z
        x0, _y0, _z0 = ctx.intro(), ctx.intro(), ctx.intro()
        hxy, hyz = ctx.intro(), ctx.intro()
        g1, hg1 = ctx.obtain(hxy)
        g2, hg2 = ctx.obtain(hyz)
        ctx.exists(_app2(grp.mul, g2, g1))
        ctx.exact(
            chain(
                ctx,
                ctx.spec(hmul, g2, g1, x0),
                ctx.congr(hg1, (x_v, _app2(act0, g2, x_v))),
                hg2,
            )
        )


@action.theorem
def stabilizer_subgroup() -> Prop:
    return G1.forall(
        ForAll(
            [act_v, x_v],
            is_group_action(G1.mul, G1.one, act_v)
            >> is_subgroup(G1.mul, G1.one, G1.inv, stabilizer(act_v, x_v)),
        )
    )


@action.proof(stabilizer_subgroup)
def _prove_stabilizer_subgroup(ctx: ProofContext) -> None:
    grp, hg = G._open(ctx, Group, A)
    act0, x0 = ctx.intro(), ctx.intro()
    hact = ctx.intro()
    h1, hmul = ctx.and_left(hact), ctx.and_right(hact)
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():  # 1 ∈ stab
            ctx.exact(ctx.spec(h1, x0))
        with ctx.focus():  # closed under mul
            g1, g2 = ctx.intro(), ctx.intro()
            hg1, hg2 = ctx.intro(), ctx.intro()
            ctx.exact(
                chain(
                    ctx,
                    ctx.spec(hmul, g1, g2, x0),
                    ctx.congr(hg2, (x_v, _app2(act0, g1, x_v))),
                    hg1,
                )
            )
    with ctx.focus():  # closed under inv
        g0 = ctx.intro()
        hg0 = ctx.intro()
        ctx.exact(
            chain(
                ctx,
                ctx.congr(ctx.symm(hg0), (x_v, _app2(act0, _app(grp.inv, g0), x_v))),
                ctx.mp(
                    ctx.spec(
                        ctx.mp(ctx.spec(ctx.thm(act_inv_cancel, sorts={A: A, X: X}), *grp.ops), hg),
                        act0,
                        g0,
                        x0,
                    ),
                    hact,
                ),
            )
        )


@action.theorem
def action_left_mul_is_action() -> Prop:
    return G1.forall(is_group_action(G1.mul, G1.one, G1.mul))


@action.proof(action_left_mul_is_action)
def _prove_action_left_mul_is_action(ctx: ProofContext) -> None:
    grp, hg = G._open(ctx, Group, A)
    ctx.split()
    with ctx.focus():
        x0 = ctx.intro()
        ctx.exact(_gm_law(ctx, grp, hg, G.one_mul, x0))
    with ctx.focus():
        g1, g2, x0 = ctx.intro(), ctx.intro(), ctx.intro()
        ctx.exact(_gm_law(ctx, grp, hg, G.mul_assoc, g1, g2, x0))


@action.theorem
def action_conj_is_action() -> Prop:
    return G1.forall(
        is_group_action(G1.mul, G1.one, Lam([g_v, a], G1.mul(G1.mul(g_v, a), G1.inv(g_v))))
    )


@action.proof(action_conj_is_action)
def _prove_action_conj_is_action(ctx: ProofContext) -> None:
    grp, hg = G._open(ctx, Group, A)
    ctx.split()
    with ctx.focus():
        x0 = ctx.intro()
        u = Var("_u", A)
        ctx.exact(
            chain(
                ctx,
                ctx.congr(
                    _gm_law(ctx, grp, hg, G.one_mul, x0),
                    (u, _app2(grp.mul, u, _app(grp.inv, grp.one))),
                ),
                ctx.congr(_g_law(ctx, grp, hg, G.inv_one), (u, _app2(grp.mul, x0, u))),
                _gm_law(ctx, grp, hg, G.mul_one, x0),
            )
        )
    with ctx.focus():
        g1, g2, x0 = ctx.intro(), ctx.intro(), ctx.intro()
        u = Var("_u", A)
        # ((g1·g2)·x)·(g1·g2)⁻¹ = (g1·(g2·x))·(g2⁻¹·g1⁻¹) = (g1·((g2·x)·g2⁻¹))·g1⁻¹
        ctx.exact(
            chain(
                ctx,
                ctx.congr(
                    _gm_law(ctx, grp, hg, G.mul_assoc, g1, g2, x0),
                    (u, _app2(grp.mul, u, _app(grp.inv, _app2(grp.mul, g1, g2)))),
                ),
                ctx.congr(
                    _g_law(ctx, grp, hg, G.mul_inv_rev, g1, g2),
                    (u, _app2(grp.mul, _app2(grp.mul, g1, _app2(grp.mul, g2, x0)), u)),
                ),
                ctx.symm(
                    _gm_law(
                        ctx,
                        grp,
                        hg,
                        G.mul_assoc,
                        _app2(grp.mul, g1, _app2(grp.mul, g2, x0)),
                        _app(grp.inv, g2),
                        _app(grp.inv, g1),
                    )
                ),
                ctx.congr(
                    _gm_law(
                        ctx, grp, hg, G.mul_assoc, g1, _app2(grp.mul, g2, x0), _app(grp.inv, g2)
                    ),
                    (u, _app2(grp.mul, u, _app(grp.inv, g1))),
                ),
            )
        )
