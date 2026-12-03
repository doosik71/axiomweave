"""Finite groups, left cosets, and Lagrange's theorem (`alg.finite`, M14d, language-spec §26).

Uses `alg.group` for group laws and `data.finset` for finite cardinality. Every coset has
the same cardinality as the subgroup `H` (`lcoset_card`, intuitionistic), intersecting
cosets coincide (`lcoset_eq_of_mem`, intuitionistic), and any finite group decomposes into
disjoint left cosets (`lagrange`, using `classical.em` to pick representatives).
"""

from axiomweave import (
    And,
    Eq,
    Exists,
    Falsehood,
    ForAll,
    Fun,
    Iff,
    Lam,
    Not,
    Prop,
    SortParam,
    Term,
    Theory,
    Truth,
    Var,
)
from axiomweave.core.expressions import Sort, _fresh_name
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.algebra.group import (
    group,
    mul_assoc,
    mul_left_cancel,
    mul_one,
    one_mul,
)
from axiomweave.lib.algebra.structures import Group, is_subgroup
from axiomweave.lib.arithmetic.divisibility import divisibility, dvd
from axiomweave.lib.arithmetic.peano import (
    Nat,
    add_comm,
    mul_succ,
    mul_zero,
)
from axiomweave.lib.arithmetic.peano import mul as nat_mul
from axiomweave.lib.data.finset import (
    finset_thy,
    has_card,
    has_card_image_inj,
    has_card_unique,
    mem_map,
    nodup,
    nodup_append,
    nodup_map_inj,
    nodup_nil,
    represents,
    subset_finite,
)
from axiomweave.lib.data.list import (
    List,
    append,
    cons,
    foldr,
    foldr_cons,
    foldr_nil,
    length,
    length_append,
    length_cons,
    length_map,
    length_nil,
    map_list,
    mem,
    mem_append,
    mem_cons,
    mem_nil,
    nil,
)
from axiomweave.lib.hol.function import injective
from axiomweave.lib.hol.hol import iff_of_eq
from axiomweave.lib.hol.set import Set, image, univ
from axiomweave.lib.hol.set import mem as set_mem
from axiomweave.lib.logic.classical import P as EM_P
from axiomweave.lib.logic.classical import em
from axiomweave.lib.numbers.quotient import chain

finite_group = Theory("alg.finite", imports=[group, finset_thy, divisibility])

A = SortParam("A")
G = Group.over(A)
a, b, g, g1, g2, h_el, r, r2, x, y = (
    Var(name, A) for name in ("a", "b", "g", "g1", "g2", "h_el", "r", "r2", "x", "y")
)
H = Var("H", Set(A))
xs, hs, rs, acc = (Var(name, List(A)) for name in ("xs", "hs", "rs", "acc"))
k, n = Var("k", Nat), Var("n", Nat)
mul_v = Var("mul_v", Fun(A, A, A))
ih_p = Var("ih", Prop)


def _fresh(base: str, sort: Sort, *avoid: Term) -> Term:
    taken = {name for t in avoid for name in (t._names or ())}
    name = base if base not in taken else _fresh_name(base, taken)
    return Var(name, sort)


def lcoset(mul_op: Term, elem: Term, sub: Term) -> Term:
    """Left coset `elem · sub` = `{elem · h | h ∈ sub}`."""
    assert isinstance(sub.sort, Fun)
    carrier = sub.sort.domain
    hv = _fresh("hc", carrier, mul_op, elem, sub)
    return image(Lam(hv, mul_op(elem, hv)), sub)


def flatten_cosets(mul_op: Term, sub_list: Term, reps: Term) -> Term:
    """Concatenation of `map(λh. r · h, sub_list)` for `r` in `reps`."""
    assert isinstance(mul_op.sort, Fun)
    carrier = mul_op.sort.domain
    rv = _fresh("rc", carrier, mul_op, sub_list, reps)
    hv = _fresh("hc", carrier, mul_op, sub_list, reps, rv)
    av = _fresh("ac", List(carrier), mul_op, sub_list, reps)
    return foldr[carrier, List(carrier)](
        Lam(
            [rv, av],
            append[carrier](map_list[carrier, carrier](Lam(hv, mul_op(rv, hv)), sub_list), av),
        ),
        nil[carrier](),
        reps,
    )


coset_nodup = finite_group.define_ind(
    "coset_nodup",
    [Fun(A, A, A), Set(A), List(A)],
    Prop,
    {
        "nil": lambda mul_op, sub: Truth,
        "cons": lambda mul_op, sub, r0, rs0, ih: And(
            ForAll(r2, mem[A](r2, rs0) >> Not(set_mem(r0, lcoset(mul_op, r2, sub)))),
            ih,
        ),
    },
    params=[A],
)


# --- helpers ----------------------------------------------------------------------------


def _iff_of_eq(ctx: ProofContext, lhs: Prop, rhs: Prop, eq_fact: Fact) -> Fact:
    return ctx.mp(ctx.spec(ctx.thm(iff_of_eq), lhs, rhs), eq_fact)


def _mem_cons_iff(ctx: ProofContext, elem: Term, head: Term, tail: Term) -> Fact:
    eq = ctx.spec(ctx.thm(mem_cons, sorts={A: A}), elem, head, tail)
    return _iff_of_eq(
        ctx, mem[A](elem, cons[A](head, tail)), Eq(elem, head) | mem[A](elem, tail), eq
    )


def _mem_nil_iff(ctx: ProofContext, elem: Term) -> Fact:
    eq = ctx.spec(ctx.thm(mem_nil, sorts={A: A}), elem)
    return _iff_of_eq(ctx, mem[A](elem, nil[A]()), Falsehood, eq)


def _truth_proof(ctx: ProofContext) -> Fact:
    h = ctx.have(Truth)
    with ctx.focus():
        f_bot = ctx.intro()
        ctx.exact(f_bot)
    return h


def _open_group(ctx: ProofContext) -> tuple[Group, Fact]:
    ops = [ctx.intro() for _ in Group.names]
    return Group(A, *ops), ctx.intro()


# --- coset_nodup defining equations -----------------------------------------------------


@finite_group.theorem
def coset_nodup_nil() -> Prop:
    return ForAll([mul_v, H], Eq(coset_nodup[A](mul_v, H, nil[A]()), Truth))


@finite_group.proof(coset_nodup_nil)
def _prove_coset_nodup_nil(ctx: ProofContext) -> None:
    m0, h0 = ctx.intro(), ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(coset_nodup, sorts={A: A}), m0, h0, nil[A]()))
    rec_nil = ctx.thm(List.rec_law("nil"), sorts={"A": A, "R": Prop})
    step = Lam(
        [r, rs, ih_p],
        And(ForAll(r2, mem[A](r2, rs) >> Not(set_mem(r, lcoset(m0, r2, h0)))), ih_p),
    )
    ctx.exact(ctx.spec(rec_nil, Truth, step))


@finite_group.theorem
def coset_nodup_cons() -> Prop:
    return ForAll(
        [mul_v, H, r, rs],
        Eq(
            coset_nodup[A](mul_v, H, cons[A](r, rs)),
            And(
                ForAll(r2, mem[A](r2, rs) >> Not(set_mem(r, lcoset(mul_v, r2, H)))),
                coset_nodup[A](mul_v, H, rs),
            ),
        ),
    )


@finite_group.proof(coset_nodup_cons)
def _prove_coset_nodup_cons(ctx: ProofContext) -> None:
    m0, h0, r0, rs0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(coset_nodup, sorts={A: A}), m0, h0, cons[A](r0, rs0)))
    ctx.rewrite(ctx.spec(ctx.thm(coset_nodup, sorts={A: A}), m0, h0, rs0))
    rec_cons = ctx.thm(List.rec_law("cons"), sorts={"A": A, "R": Prop})
    step = Lam(
        [r, rs, ih_p],
        And(ForAll(r2, mem[A](r2, rs) >> Not(set_mem(r, lcoset(m0, r2, h0)))), ih_p),
    )
    ctx.exact(ctx.spec(rec_cons, Truth, step, r0, rs0))


# --- coset properties (intuitionistic) --------------------------------------------------


@finite_group.theorem
def mem_lcoset_self() -> Prop:
    return G.forall(
        ForAll(
            [H, g],
            is_subgroup(G.mul, G.one, G.inv, H) >> set_mem(g, lcoset(G.mul, g, H)),
        )
    )


@finite_group.proof(mem_lcoset_self)
def _prove_mem_lcoset_self(ctx: ProofContext) -> None:
    grp, hg = _open_group(ctx)
    _sub, g0 = ctx.intro(), ctx.intro()
    h_sub = ctx.intro()
    one_in_sub = ctx.and_left(ctx.and_left(h_sub))
    hm = grp.part(ctx, hg, "monoid")
    ctx.exists(grp.one)
    ctx.exact(ctx.and_intro(one_in_sub, grp.monoid.use(ctx, mul_one, hm, g0)))


@finite_group.theorem
def lcoset_eq_of_mem() -> Prop:
    return G.forall(
        ForAll(
            [H, g1, g2, x],
            is_subgroup(G.mul, G.one, G.inv, H)
            >> (
                set_mem(x, lcoset(G.mul, g1, H))
                >> (
                    set_mem(x, lcoset(G.mul, g2, H))
                    >> ForAll(
                        y,
                        Iff(
                            set_mem(y, lcoset(G.mul, g1, H)),
                            set_mem(y, lcoset(G.mul, g2, H)),
                        ),
                    )
                )
            ),
        )
    )


@finite_group.proof(lcoset_eq_of_mem)
def _prove_lcoset_eq_of_mem(ctx: ProofContext) -> None:
    grp, hg = _open_group(ctx)
    _sub, g10, g20, _x0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    h_sub = ctx.intro()
    hx1, hx2 = ctx.intro(), ctx.intro()
    h1, hh1 = ctx.obtain(hx1)
    h2, hh2 = ctx.obtain(hx2)
    h1_in, eq1 = ctx.and_left(hh1), ctx.and_right(hh1)  # g1·h1 = x0
    h2_in, eq2 = ctx.and_left(hh2), ctx.and_right(hh2)  # g2·h2 = x0
    closed_mul = ctx.and_right(ctx.and_left(h_sub))
    closed_inv = ctx.and_right(h_sub)
    hm = grp.part(ctx, hg, "monoid")
    u = Var("_u", A)

    def _transfer(
        ga: Term,
        gb: Term,
        ha: Term,
        hb: Term,
        ha_in: Fact,
        hb_in: Fact,
        ga_ha_eq_gb_hb: Fact,
        y0: Term,
        hy: Fact,
    ) -> None:
        hc, hhc = ctx.obtain(hy)
        hc_in, eq_y = ctx.and_left(hhc), ctx.and_right(hhc)  # ga·hc = y0
        inv_ha_in = ctx.mp(ctx.spec(closed_inv, ha), ha_in)
        t_el = grp.mul(hb, grp.mul(grp.inv(ha), hc))
        t_in = ctx.mp(
            ctx.mp(ctx.spec(closed_mul, hb, grp.mul(grp.inv(ha), hc)), hb_in),
            ctx.mp(ctx.mp(ctx.spec(closed_mul, grp.inv(ha), hc), inv_ha_in), hc_in),
        )
        # gb · (hb · (ha⁻¹ · hc)) = (gb · hb) · (ha⁻¹ · hc) = (ga · ha) · (ha⁻¹ · hc)
        #   = ga · (ha · (ha⁻¹ · hc)) = ga · ((ha · ha⁻¹) · hc) = ga · (1 · hc) = ga · hc = y0
        eq_final = chain(
            ctx,
            ctx.symm(grp.monoid.use(ctx, mul_assoc, hm, gb, hb, grp.mul(grp.inv(ha), hc))),
            ctx.congr(ctx.symm(ga_ha_eq_gb_hb), (u, grp.mul(u, grp.mul(grp.inv(ha), hc)))),
            grp.monoid.use(ctx, mul_assoc, hm, ga, ha, grp.mul(grp.inv(ha), hc)),
            ctx.congr(
                ctx.symm(grp.monoid.use(ctx, mul_assoc, hm, ha, grp.inv(ha), hc)),
                (u, grp.mul(ga, u)),
            ),
            ctx.congr(
                ctx.and_right(hg) if False else ctx.spec(ctx.and_right(hg), ha),
                (u, grp.mul(ga, grp.mul(u, hc))),
            ),
            ctx.congr(grp.monoid.use(ctx, one_mul, hm, hc), (u, grp.mul(ga, u))),
            eq_y,
        )
        ctx.exists(t_el)
        ctx.exact(ctx.and_intro(t_in, eq_final))

    g1h1_eq_g2h2 = ctx.trans(eq1, ctx.symm(eq2))
    y0 = ctx.intro()
    ctx.split()
    with ctx.focus():
        hy = ctx.intro()
        _transfer(g10, g20, h1, h2, h1_in, h2_in, g1h1_eq_g2h2, y0, hy)
    with ctx.focus():
        hy = ctx.intro()
        _transfer(g20, g10, h2, h1, h2_in, h1_in, ctx.symm(g1h1_eq_g2h2), y0, hy)


@finite_group.theorem
def lcoset_card() -> Prop:
    return G.forall(ForAll([H, g, k], has_card(H, k) >> has_card(lcoset(G.mul, g, H), k)))


@finite_group.proof(lcoset_card)
def _prove_lcoset_card(ctx: ProofContext) -> None:
    grp, hg = _open_group(ctx)
    sub, g0, k0 = ctx.intro(), ctx.intro(), ctx.intro()
    hc = ctx.intro()
    fn = Lam(h_el, grp.mul(g0, h_el))
    h_inj = ctx.have(injective(fn))
    with ctx.focus():
        x0, y0 = ctx.intro(), ctx.intro()
        heq = ctx.intro()
        ctx.exact(ctx.mp(grp.use(ctx, mul_left_cancel, hg, g0, x0, y0), heq))
    ctx.exact(
        ctx.mp(
            ctx.mp(
                ctx.spec(ctx.thm(has_card_image_inj, sorts={A: A, SortParam("B"): A}), fn, sub, k0),
                h_inj,
            ),
            hc,
        )
    )


# --- coset representatives (uses classical.em) ------------------------------------------


@finite_group.theorem
def coset_reps_exist() -> Prop:
    return G.forall(
        ForAll(
            [H, xs],
            is_subgroup(G.mul, G.one, G.inv, H)
            >> Exists(
                rs,
                And(
                    coset_nodup[A](G.mul, H, rs),
                    ForAll(
                        a,
                        mem[A](a, xs)
                        >> Exists(r, And(mem[A](r, rs), set_mem(a, lcoset(G.mul, r, H)))),
                    ),
                ),
            ),
        )
    )


@finite_group.proof(coset_reps_exist)
def _prove_coset_reps_exist(ctx: ProofContext) -> None:
    grp, hg = _open_group(ctx)
    sub = ctx.intro()
    ctx.induction()
    with ctx.focus():
        _ = ctx.intro()
        ctx.exists(nil[A]())
        ctx.split()
        with ctx.focus():
            eq_nil = ctx.spec(ctx.thm(coset_nodup_nil, sorts={A: A}), grp.mul, sub)
            ctx.exact(
                ctx.mp(
                    ctx.and_right(
                        _iff_of_eq(ctx, coset_nodup[A](grp.mul, sub, nil[A]()), Truth, eq_nil)
                    ),
                    _truth_proof(ctx),
                )
            )
        with ctx.focus():
            a0 = ctx.intro()
            ha = ctx.intro()
            ctx.exact(
                ctx.absurd(ctx.mp(ctx.and_left(_mem_nil_iff(ctx, a0)), ha), ctx.goals[0].target)
            )
    with ctx.focus():
        x0, xs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        h_sub = ctx.intro()
        rs0, hrs0 = ctx.obtain(ctx.mp(ih, h_sub))
        nd_rs, cov_rs = ctx.and_left(hrs0), ctx.and_right(hrs0)
        covered_x = Exists(r, And(mem[A](r, rs0), set_mem(x0, lcoset(grp.mul, r, sub))))
        h_yes, h_no = ctx.cases(ctx.thm(em, {EM_P: covered_x}))
        with ctx.focus():  # x0 already covered by rs0
            ctx.exists(rs0)
            ctx.split()
            with ctx.focus():
                ctx.exact(nd_rs)
            with ctx.focus():
                a0 = ctx.intro()
                ha = ctx.intro()
                h1, h2 = ctx.cases(ctx.mp(ctx.and_left(_mem_cons_iff(ctx, a0, x0, xs0)), ha))
                with ctx.focus():
                    ctx.exact(
                        ctx.subst(
                            ctx.symm(h1),
                            h_yes,
                            (
                                b,
                                Exists(r, And(mem[A](r, rs0), set_mem(b, lcoset(grp.mul, r, sub)))),
                            ),
                        )
                    )
                with ctx.focus():
                    ctx.exact(ctx.mp(ctx.spec(cov_rs, a0), h2))
        with ctx.focus():  # x0 starts a new coset → cons(x0, rs0)
            ctx.exists(cons[A](x0, rs0))
            ctx.split()
            with ctx.focus():
                cn_eq = ctx.spec(ctx.thm(coset_nodup_cons, sorts={A: A}), grp.mul, sub, x0, rs0)
                cn_iff = _iff_of_eq(
                    ctx,
                    coset_nodup[A](grp.mul, sub, cons[A](x0, rs0)),
                    And(
                        ForAll(r2, mem[A](r2, rs0) >> Not(set_mem(x0, lcoset(grp.mul, r2, sub)))),
                        coset_nodup[A](grp.mul, sub, rs0),
                    ),
                    cn_eq,
                )
                h_fresh = ctx.have(
                    ForAll(r2, mem[A](r2, rs0) >> Not(set_mem(x0, lcoset(grp.mul, r2, sub))))
                )
                with ctx.focus():
                    r20 = ctx.intro()
                    hr20 = ctx.intro()
                    hx_in = ctx.intro()
                    ex = ctx.have(covered_x)
                    with ctx.focus():
                        ctx.exists(r20)
                        ctx.exact(ctx.and_intro(hr20, hx_in))
                    ctx.exact(ctx.mp(h_no, ex))
                ctx.exact(ctx.mp(ctx.and_right(cn_iff), ctx.and_intro(h_fresh, nd_rs)))
            with ctx.focus():
                a0 = ctx.intro()
                ha = ctx.intro()
                h1, h2 = ctx.cases(ctx.mp(ctx.and_left(_mem_cons_iff(ctx, a0, x0, xs0)), ha))
                with ctx.focus():
                    ctx.exists(x0)
                    in_c = ctx.mp(
                        ctx.and_right(_mem_cons_iff(ctx, x0, x0, rs0)),
                        ctx.or_inl(ctx.refl(x0), mem[A](x0, rs0)),
                    )
                    x0_self = ctx.mp(grp.use(ctx, mem_lcoset_self, hg, sub, x0), h_sub)
                    a0_in = ctx.subst(
                        ctx.symm(h1), x0_self, (b, set_mem(b, lcoset(grp.mul, x0, sub)))
                    )
                    ctx.exact(ctx.and_intro(in_c, a0_in))
                with ctx.focus():
                    r0, hr0 = ctx.obtain(ctx.mp(ctx.spec(cov_rs, a0), h2))
                    ctx.exists(r0)
                    in_c = ctx.mp(
                        ctx.and_right(_mem_cons_iff(ctx, r0, x0, rs0)),
                        ctx.or_inr(Eq(r0, x0), ctx.and_left(hr0)),
                    )
                    ctx.exact(ctx.and_intro(in_c, ctx.and_right(hr0)))


# --- flattening disjoint cosets (intuitionistic) ----------------------------------------


@finite_group.theorem
def flatten_cosets_props() -> Prop:
    return G.forall(
        ForAll(
            [H, hs, rs],
            is_subgroup(G.mul, G.one, G.inv, H)
            >> (
                represents(hs, H)
                >> (
                    coset_nodup[A](G.mul, H, rs)
                    >> And(
                        And(
                            nodup[A](flatten_cosets(G.mul, hs, rs)),
                            Eq(
                                length[A](flatten_cosets(G.mul, hs, rs)),
                                nat_mul(length[A](hs), length[A](rs)),
                            ),
                        ),
                        ForAll(
                            a,
                            Iff(
                                mem[A](a, flatten_cosets(G.mul, hs, rs)),
                                Exists(r, And(mem[A](r, rs), set_mem(a, lcoset(G.mul, r, H)))),
                            ),
                        ),
                    )
                )
            ),
        )
    )


@finite_group.proof(flatten_cosets_props)
def _prove_flatten_cosets_props(ctx: ProofContext) -> None:
    grp, hg = _open_group(ctx)
    sub, hs0 = ctx.intro(), ctx.intro()
    step_fn = Lam(
        [r, acc],
        append[A](map_list[A, A](Lam(h_el, grp.mul(r, h_el)), hs0), acc),
    )
    ctx.induction()
    with ctx.focus():
        _ = ctx.intro()
        _ = ctx.intro()
        _ = ctx.intro()
        f_nil = ctx.spec(
            ctx.thm(foldr_nil, sorts={A: A, SortParam("B"): List(A)}), step_fn, nil[A]()
        )
        ctx.rewrite(f_nil)
        ctx.split()
        with ctx.focus():
            ctx.split()
            with ctx.focus():
                eq_nil = ctx.thm(nodup_nil, sorts={A: A})
                ctx.exact(
                    ctx.mp(
                        ctx.and_right(_iff_of_eq(ctx, nodup[A](nil[A]()), Truth, eq_nil)),
                        _truth_proof(ctx),
                    )
                )
            with ctx.focus():
                ctx.rewrite(ctx.thm(length_nil, sorts={A: A}))
                ctx.exact(ctx.symm(ctx.spec(ctx.thm(mul_zero), length[A](hs0))))
        with ctx.focus():
            a0 = ctx.intro()
            mn = _mem_nil_iff(ctx, a0)
            ctx.split()
            with ctx.focus():
                h = ctx.intro()
                ctx.exact(ctx.absurd(ctx.mp(ctx.and_left(mn), h), ctx.goals[0].target))
            with ctx.focus():
                h = ctx.intro()
                r0, hr0 = ctx.obtain(h)
                ctx.exact(
                    ctx.absurd(
                        ctx.mp(ctx.and_left(_mem_nil_iff(ctx, r0)), ctx.and_left(hr0)),
                        ctx.goals[0].target,
                    )
                )
    with ctx.focus():
        r0, rs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        h_sub = ctx.intro()
        h_rep = ctx.intro()
        h_cnd = ctx.intro()
        nd_hs, iff_hs = ctx.and_left(h_rep), ctx.and_right(h_rep)
        cn_eq = ctx.spec(ctx.thm(coset_nodup_cons, sorts={A: A}), grp.mul, sub, r0, rs0)
        cn_pair = ctx.mp(
            ctx.and_left(
                _iff_of_eq(
                    ctx,
                    coset_nodup[A](grp.mul, sub, cons[A](r0, rs0)),
                    And(
                        ForAll(r2, mem[A](r2, rs0) >> Not(set_mem(r0, lcoset(grp.mul, r2, sub)))),
                        coset_nodup[A](grp.mul, sub, rs0),
                    ),
                    cn_eq,
                )
            ),
            h_cnd,
        )
        h_fresh, cnd_tail = ctx.and_left(cn_pair), ctx.and_right(cn_pair)
        ih_res = ctx.mp(ctx.mp(ctx.mp(ih, h_sub), h_rep), cnd_tail)
        ih_nd_len, ih_mem = ctx.and_left(ih_res), ctx.and_right(ih_res)
        ih_nd, ih_len = ctx.and_left(ih_nd_len), ctx.and_right(ih_nd_len)

        coset_r0 = map_list[A, A](Lam(h_el, grp.mul(r0, h_el)), hs0)
        flat_tail = flatten_cosets(grp.mul, hs0, rs0)
        f_cons = ctx.spec(
            ctx.thm(foldr_cons, sorts={A: A, SortParam("B"): List(A)}), step_fn, nil[A](), r0, rs0
        )
        ctx.rewrite(f_cons)

        # Helper: mem(y, coset_r0) ↔ set_mem(y, lcoset(r0, sub))
        coset_r0_iff = ctx.have(
            ForAll(y, Iff(mem[A](y, coset_r0), set_mem(y, lcoset(grp.mul, r0, sub))))
        )
        with ctx.focus():
            y0 = ctx.intro()
            mm = ctx.spec(
                ctx.thm(mem_map, sorts={A: A, SortParam("B"): A}),
                Lam(h_el, grp.mul(r0, h_el)),
                hs0,
                y0,
            )
            ctx.split()
            with ctx.focus():
                h = ctx.intro()
                e0, he0 = ctx.obtain(ctx.mp(ctx.and_left(mm), h))
                ctx.exists(e0)
                ctx.exact(
                    ctx.and_intro(
                        ctx.mp(ctx.and_left(ctx.spec(iff_hs, e0)), ctx.and_left(he0)),
                        ctx.and_right(he0),
                    )
                )
            with ctx.focus():
                h = ctx.intro()
                e0, he0 = ctx.obtain(h)
                in_hs = ctx.mp(ctx.and_right(ctx.spec(iff_hs, e0)), ctx.and_left(he0))
                ex = ctx.have(Exists(a, And(mem[A](a, hs0), Eq(grp.mul(r0, a), y0))))
                with ctx.focus():
                    ctx.exists(e0)
                    ctx.exact(ctx.and_intro(in_hs, ctx.and_right(he0)))
                ctx.exact(ctx.mp(ctx.and_right(mm), ex))

        ctx.split()
        with ctx.focus():
            ctx.split()
            with ctx.focus():  # nodup(append(coset_r0, flat_tail))
                fn_r0 = Lam(h_el, grp.mul(r0, h_el))
                h_inj = ctx.have(injective(fn_r0))
                with ctx.focus():
                    x0, y0 = ctx.intro(), ctx.intro()
                    heq = ctx.intro()
                    ctx.exact(ctx.mp(grp.use(ctx, mul_left_cancel, hg, r0, x0, y0), heq))
                nd_r0 = ctx.mp(
                    ctx.mp(
                        ctx.spec(
                            ctx.thm(nodup_map_inj, sorts={A: A, SortParam("B"): A}), fn_r0, hs0
                        ),
                        h_inj,
                    ),
                    nd_hs,
                )
                h_disj = ctx.have(ForAll(a, mem[A](a, coset_r0) >> Not(mem[A](a, flat_tail))))
                with ctx.focus():
                    a0 = ctx.intro()
                    h_in_r0 = ctx.intro()
                    h_in_tail = ctx.intro()
                    a0_in_lr0 = ctx.mp(ctx.and_left(ctx.spec(coset_r0_iff, a0)), h_in_r0)
                    r20, hr20 = ctx.obtain(ctx.mp(ctx.and_left(ctx.spec(ih_mem, a0)), h_in_tail))
                    r20_in_rs, a0_in_lr2 = ctx.and_left(hr20), ctx.and_right(hr20)
                    eq_iff = ctx.mp(
                        ctx.mp(
                            ctx.mp(grp.use(ctx, lcoset_eq_of_mem, hg, sub, r0, r20, a0), h_sub),
                            a0_in_lr0,
                        ),
                        a0_in_lr2,
                    )
                    r0_self = ctx.mp(grp.use(ctx, mem_lcoset_self, hg, sub, r0), h_sub)
                    r0_in_lr2 = ctx.mp(ctx.and_left(ctx.spec(eq_iff, r0)), r0_self)
                    ctx.exact(ctx.mp(ctx.mp(ctx.spec(h_fresh, r20), r20_in_rs), r0_in_lr2))
                ctx.exact(
                    ctx.mp(
                        ctx.mp(
                            ctx.mp(
                                ctx.spec(ctx.thm(nodup_append, sorts={A: A}), coset_r0, flat_tail),
                                nd_r0,
                            ),
                            ih_nd,
                        ),
                        h_disj,
                    )
                )
            with ctx.focus():  # length(append(coset_r0, flat_tail)) = length(hs0) * S(length(rs0))
                ctx.rewrite(ctx.spec(ctx.thm(length_append, sorts={A: A}), coset_r0, flat_tail))
                ctx.rewrite(
                    ctx.spec(
                        ctx.thm(length_map, sorts={A: A, SortParam("B"): A}),
                        hs0,
                        Lam(h_el, grp.mul(r0, h_el)),
                    )
                )
                ctx.rewrite(ih_len)
                ctx.rewrite(ctx.spec(ctx.thm(length_cons, sorts={A: A}), r0, rs0))
                ctx.rewrite(ctx.spec(ctx.thm(mul_succ), length[A](hs0), length[A](rs0)))
                ctx.exact(
                    ctx.spec(
                        ctx.thm(add_comm), length[A](hs0), nat_mul(length[A](hs0), length[A](rs0))
                    )
                )
        with (
            ctx.focus()
        ):  # mem(a, append(coset_r0, flat_tail)) ↔ ∃r ∈ cons(r0, rs0). a ∈ lcoset(r, sub)
            a0 = ctx.intro()
            app_iff = ctx.spec(ctx.thm(mem_append, sorts={A: A}), coset_r0, flat_tail, a0)
            ctx.split()
            with ctx.focus():
                h = ctx.intro()
                h1, h2 = ctx.cases(ctx.mp(ctx.and_left(app_iff), h))
                with ctx.focus():
                    ctx.exists(r0)
                    in_c = ctx.mp(
                        ctx.and_right(_mem_cons_iff(ctx, r0, r0, rs0)),
                        ctx.or_inl(ctx.refl(r0), mem[A](r0, rs0)),
                    )
                    a0_in_lr0 = ctx.mp(ctx.and_left(ctx.spec(coset_r0_iff, a0)), h1)
                    ctx.exact(ctx.and_intro(in_c, a0_in_lr0))
                with ctx.focus():
                    r20, hr20 = ctx.obtain(ctx.mp(ctx.and_left(ctx.spec(ih_mem, a0)), h2))
                    ctx.exists(r20)
                    in_c = ctx.mp(
                        ctx.and_right(_mem_cons_iff(ctx, r20, r0, rs0)),
                        ctx.or_inr(Eq(r20, r0), ctx.and_left(hr20)),
                    )
                    ctx.exact(ctx.and_intro(in_c, ctx.and_right(hr20)))
            with ctx.focus():
                h = ctx.intro()
                r20, hr20 = ctx.obtain(h)
                in_c, a0_in_lr2 = ctx.and_left(hr20), ctx.and_right(hr20)
                h1, h2 = ctx.cases(ctx.mp(ctx.and_left(_mem_cons_iff(ctx, r20, r0, rs0)), in_c))
                with ctx.focus():
                    a0_in_lr0 = ctx.subst(h1, a0_in_lr2, (b, set_mem(a0, lcoset(grp.mul, b, sub))))
                    in_r0 = ctx.mp(ctx.and_right(ctx.spec(coset_r0_iff, a0)), a0_in_lr0)
                    ctx.exact(
                        ctx.mp(ctx.and_right(app_iff), ctx.or_inl(in_r0, mem[A](a0, flat_tail)))
                    )
                with ctx.focus():
                    ex = ctx.have(
                        Exists(r, And(mem[A](r, rs0), set_mem(a0, lcoset(grp.mul, r, sub))))
                    )
                    with ctx.focus():
                        ctx.exists(r20)
                        ctx.exact(ctx.and_intro(h2, a0_in_lr2))
                    in_tail = ctx.mp(ctx.and_right(ctx.spec(ih_mem, a0)), ex)
                    ctx.exact(
                        ctx.mp(ctx.and_right(app_iff), ctx.or_inr(mem[A](a0, coset_r0), in_tail))
                    )


# --- Lagrange's theorem -----------------------------------------------------------------


@finite_group.theorem
def lagrange() -> Prop:
    """Lagrange's theorem: in a finite group of order n, the order k of any subgroup divides n."""
    return G.forall(
        ForAll(
            [H, n, k],
            is_subgroup(G.mul, G.one, G.inv, H)
            >> (has_card(univ(A), n) >> (has_card(H, k) >> dvd(k, n))),
        )
    )


@finite_group.proof(lagrange)
def _prove_lagrange(ctx: ProofContext) -> None:
    grp, hg = _open_group(ctx)
    sub, n0, k0 = ctx.intro(), ctx.intro(), ctx.intro()
    h_sub, h_gcard, h_hcard = ctx.intro(), ctx.intro(), ctx.intro()
    gs0, hgs0 = ctx.obtain(h_gcard)
    rep_g, _ = ctx.and_left(hgs0), ctx.and_right(hgs0)
    _, iff_g = ctx.and_left(rep_g), ctx.and_right(rep_g)
    hs0, hhs0 = ctx.obtain(h_hcard)
    rep_h, len_h = ctx.and_left(hhs0), ctx.and_right(hhs0)
    rs0, hrs0 = ctx.obtain(ctx.mp(grp.use(ctx, coset_reps_exist, hg, sub, gs0), h_sub))
    cnd_rs, cov_gs = ctx.and_left(hrs0), ctx.and_right(hrs0)
    props = ctx.mp(
        ctx.mp(ctx.mp(grp.use(ctx, flatten_cosets_props, hg, sub, hs0, rs0), h_sub), rep_h),
        cnd_rs,
    )
    nd_len, flat_mem = ctx.and_left(props), ctx.and_right(props)
    flat_nd, flat_len = ctx.and_left(nd_len), ctx.and_right(nd_len)
    flat = flatten_cosets(grp.mul, hs0, rs0)

    # Show has_card(univ(A), nat_mul(k0, length(rs0)))
    hc_prod = ctx.have(has_card(univ(A), nat_mul(k0, length[A](rs0))))
    with ctx.focus():
        ctx.exists(flat)
        ctx.split()
        with ctx.focus():
            ctx.split()
            with ctx.focus():
                ctx.exact(flat_nd)
            with ctx.focus():
                a0 = ctx.intro()
                ctx.split()
                with ctx.focus():
                    _ = ctx.intro()
                    ctx.exact(_truth_proof(ctx))
                with ctx.focus():
                    h_tr = ctx.intro()
                    a0_in_gs = ctx.mp(ctx.and_right(ctx.spec(iff_g, a0)), h_tr)
                    ex_r = ctx.mp(ctx.spec(cov_gs, a0), a0_in_gs)
                    ctx.exact(ctx.mp(ctx.and_right(ctx.spec(flat_mem, a0)), ex_r))
        with ctx.focus():
            ctx.rewrite(flat_len)
            ctx.rewrite(len_h)
            ctx.rfl()

    eq_n = ctx.mp(
        ctx.mp(
            ctx.spec(
                ctx.thm(has_card_unique, sorts={A: A}), univ(A), nat_mul(k0, length[A](rs0)), n0
            ),
            hc_prod,
        ),
        h_gcard,
    )
    ctx.exists(length[A](rs0))
    ctx.exact(eq_n)


@finite_group.theorem
def subgroup_has_card() -> Prop:
    """Every subgroup (in fact every subset) of a finite carrier has a finite cardinality."""
    return ForAll([H, n], has_card(univ(A), n) >> Exists(k, has_card(H, k)))


@finite_group.proof(subgroup_has_card)
def _prove_subgroup_has_card(ctx: ProofContext) -> None:
    sub, _n0 = ctx.intro(), ctx.intro()
    hc = ctx.intro()
    gs0, hgs0 = ctx.obtain(hc)
    h_fin = ctx.have(Exists(xs, represents(xs, univ(A))))
    with ctx.focus():
        ctx.exists(gs0)
        ctx.exact(ctx.and_left(hgs0))
    h_sub_u = ctx.have(ForAll(a, set_mem(a, sub) >> set_mem(a, univ(A))))
    with ctx.focus():
        _ = ctx.intro()
        _ = ctx.intro()
        ctx.exact(_truth_proof(ctx))
    ls0, hls0 = ctx.obtain(
        ctx.mp(
            ctx.mp(ctx.spec(ctx.thm(subset_finite, sorts={A: A}), univ(A), sub), h_fin),
            h_sub_u,
        )
    )
    ctx.exists(length[A](ls0))
    ctx.exists(ls0)
    ctx.exact(ctx.and_intro(hls0, ctx.refl(length[A](ls0))))


@finite_group.theorem
def lagrange_index() -> Prop:
    """Lagrange's theorem without assuming `has_card(H, k)` up front."""
    return G.forall(
        ForAll(
            [H, n],
            is_subgroup(G.mul, G.one, G.inv, H)
            >> (has_card(univ(A), n) >> Exists(k, And(has_card(H, k), dvd(k, n)))),
        )
    )


@finite_group.proof(lagrange_index)
def _prove_lagrange_index(ctx: ProofContext) -> None:
    grp, hg = _open_group(ctx)
    sub, n0 = ctx.intro(), ctx.intro()
    h_sub, h_gcard = ctx.intro(), ctx.intro()
    k0, hk0 = ctx.obtain(
        ctx.mp(ctx.spec(ctx.thm(subgroup_has_card, sorts={A: A}), sub, n0), h_gcard)
    )
    h_dvd = ctx.mp(
        ctx.mp(ctx.mp(grp.use(ctx, lagrange, hg, sub, n0, k0), h_sub), h_gcard),
        hk0,
    )
    ctx.exists(k0)
    ctx.exact(ctx.and_intro(hk0, h_dvd))
