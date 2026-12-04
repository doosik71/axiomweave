"""Finite-index big operations, product cardinality, double-sum swap and ranges (`data.fin_bigop`, M18).

Reuses predicate sets (`hol.set.Set`) and duplicate-free representative lists (`data.finset`)
without altering existing theories:
- Representative-list invariance: `bigop_nodup_equiv` and finset sum uniqueness
  `finset_bigop_unique`.
- Partitioning and reindexing: `bigop_split_filter`, `bigop_disjoint_union`,
  `bigop_reindex_bij`.
- Finite products and double sums: `product_list`, `card_prod`, `bigop_product`,
  `bigop_swap`.
- Finite Nat ranges: `range_list(n)` (`[0, 1, …, n-1]`), `length_range`,
  `mem_range_iff`, `nodup_range`, `bigop_range_succ`, `bigop_range_succ_shift`.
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
    Truth,
    Var,
)
from axiomweave.core.expressions import Sort
from axiomweave.language.inductive import make_nat_rec
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.algebra.group import mul_assoc, mul_comm
from axiomweave.lib.algebra.structures import CommMonoid, Monoid
from axiomweave.lib.arithmetic.order import (
    le_lt_or_eq,
    lt,
    lt_irrefl,
    lt_succ,
    lt_trans,
    not_lt_zero,
)
from axiomweave.lib.arithmetic.peano import (
    Nat,
    add_comm,
    add_succ,
    add_zero,
    succ,
    succ_mul,
    zero,
    zero_mul,
)
from axiomweave.lib.arithmetic.peano import mul as nat_mul
from axiomweave.lib.data.bigop import (
    bigop,
    bigop_append,
    bigop_congr,
    bigop_cons,
    bigop_const_id,
    bigop_map,
    bigop_nil,
    bigop_op,
    bigop_singleton,
    bigop_thy,
)
from axiomweave.lib.data.finset import (
    _iff_of_eq,
    _mem_cons_iff,
    _mem_nil_iff,
    _nodup_cons_iff,
    _truth_proof,
    finset_thy,
    has_card,
    list_filter_exists,
    mem_map,
    mem_split,
    nodup,
    nodup_append,
    nodup_map_inj,
    nodup_nil,
    represents,
)
from axiomweave.lib.data.list import (
    List,
    append,
    append_cons,
    append_nil_left,
    cons,
    length,
    length_append,
    length_cons,
    length_map,
    length_nil,
    map_list,
    mem,
    mem_append,
    nil,
)
from axiomweave.lib.data.prod import (
    Prod,
    fst,
    fst_pair,
    pair,
    pair_eta,
    pair_inj,
    prod,
    snd,
    snd_pair,
)
from axiomweave.lib.hol.function import injective
from axiomweave.lib.hol.relation import relation
from axiomweave.lib.hol.set import Set, compl
from axiomweave.lib.hol.set import mem as set_mem
from axiomweave.lib.logic.classical import P as EM_P
from axiomweave.lib.logic.classical import em
from axiomweave.lib.numbers.quotient import chain

fin_bigop_thy = Theory("data.fin_bigop", imports=[bigop_thy, finset_thy, prod, relation])

A, B, C = SortParam("A"), SortParam("B"), SortParam("C")


def _app(f: Term, x_: Term) -> Term:
    res = f(x_)
    assert isinstance(res, Term)
    return res


def _app2(f: Term, x_: Term, y_: Term) -> Term:
    res = f(x_, y_)
    assert isinstance(res, Term)
    return res


def _elem_sort(s: Term) -> Sort:
    assert isinstance(s.sort, Fun)
    return s.sort.domain


# --- product_list and range_list definitions -------------------------------------------

_b_var = Var("b_p", B)
product_list = fin_bigop_thy.define_ind(
    "product_list",
    [List(A), List(B)],
    List(Prod(A, B)),
    {
        "nil": lambda ys_: nil[Prod(A, B)](),
        "cons": lambda ys_, x_, xs_, ih: append[Prod(A, B)](
            map_list[B, Prod(A, B)](Lam(_b_var, pair[A, B](x_, _b_var)), ys_), ih
        ),
    },
    on=0,
    params=[A, B],
)

_, _nat_rec_zero, _nat_rec_succ = make_nat_rec(Nat, zero, succ)

range_list = fin_bigop_thy.define_ind(
    "range_list",
    [Nat],
    List(Nat),
    {
        "zero": lambda: nil[Nat](),
        "succ": lambda n_, ih: append[Nat](ih, cons[Nat](n_, nil[Nat]())),
    },
    on=0,
)


def prod_set(s: Term, t: Term) -> Term:
    """Cartesian product of two predicate sets: λp. fst(p) ∈ s ∧ snd(p) ∈ t."""
    sa, sb = _elem_sort(s), _elem_sort(t)
    p = Var("p_ab", Prod(sa, sb))
    return Lam(p, And(set_mem(fst[sa, sb](p), s), set_mem(snd[sa, sb](p), t)))


def finset_bigop(op_: Term, e_: Term, f_: Term, s: Term, val: Term) -> Prop:
    """`val` is the `bigop` of `f_` over a duplicate-free representative list of `s`."""
    sa = _elem_sort(s)
    assert isinstance(f_.sort, Fun)
    sb = f_.sort.codomain
    ls = Var("ls_rep", List(sa))
    return Exists(ls, And(represents(ls, s), Eq(bigop[sa, sb](op_, e_, f_, ls), val)))


# --- shared variables ------------------------------------------------------------------

a, x, y = Var("a", A), Var("x", A), Var("y", A)
b, b2 = Var("b", B), Var("b2", B)
c_v, v1, v2 = Var("c", C), Var("v1", C), Var("v2", C)
xs, ys, zs, l1, l2 = (Var(n_, List(A)) for n_ in ("xs", "ys", "zs", "l1", "l2"))
ys_b = Var("ys_b", List(B))
p_ab = Var("p_ab", Prod(A, B))
f_ab = Var("f_ab", Fun(A, B))
f_ac = Var("f_ac", Fun(A, C))
g_bc = Var("g_bc", Fun(B, C))
g_prod = Var("g_prod", Fun(Prod(A, B), C))
g_curried = Var("g_curried", Fun(A, B, C))
f_nat = Var("f_nat", Fun(Nat, C))
S, P_pred = Var("S", Set(A)), Var("P_pred", Set(A))
T_b = Var("T_b", Set(B))
k, m, n = Var("k", Nat), Var("m", Nat), Var("n", Nat)

M_C = Monoid.over(C)
CM_C = CommMonoid.over(C)


# --- helpers ---------------------------------------------------------------------------


def _mem_append_iff(ctx: ProofContext, elem: Term, left: Term, right: Term, sort: Sort = A) -> Fact:
    return ctx.spec(ctx.thm(mem_append, sorts={A: sort}), left, right, elem)


# --- nodup removal and representative-list invariance ----------------------------------


@fin_bigop_thy.theorem
def nodup_remove_mid() -> Prop:
    return ForAll(
        [l1, x, l2],
        nodup[A](append[A](l1, cons[A](x, l2)))
        >> And(Not(mem[A](x, append[A](l1, l2))), nodup[A](append[A](l1, l2))),
    )


@fin_bigop_thy.proof(nodup_remove_mid)
def _prove_nodup_remove_mid(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        x0, l20 = ctx.intro(), ctx.intro()
        h = ctx.intro()
        h1 = ctx.subst(
            ctx.spec(ctx.thm(append_nil_left, sorts={A: A}), cons[A](x0, l20)),
            h,
            (xs, nodup[A](xs)),
        )
        pair_nd = ctx.mp(ctx.and_left(_nodup_cons_iff(ctx, x0, l20)), h1)
        ctx.rewrite(ctx.spec(ctx.thm(append_nil_left, sorts={A: A}), l20))
        ctx.exact(pair_nd)
    with ctx.focus():
        y0, l10 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        x0, l20 = ctx.intro(), ctx.intro()
        h = ctx.intro()
        h1 = ctx.subst(
            ctx.spec(ctx.thm(append_cons, sorts={A: A}), y0, l10, cons[A](x0, l20)),
            h,
            (xs, nodup[A](xs)),
        )
        pair_y = ctx.mp(
            ctx.and_left(_nodup_cons_iff(ctx, y0, append[A](l10, cons[A](x0, l20)))), h1
        )
        y_not_in, nd_tail = ctx.and_left(pair_y), ctx.and_right(pair_y)
        ih_res = ctx.mp(ctx.spec(ih, x0, l20), nd_tail)
        x_not_in_tail, nd_rem = ctx.and_left(ih_res), ctx.and_right(ih_res)
        ctx.rewrite(ctx.spec(ctx.thm(append_cons, sorts={A: A}), y0, l10, l20))
        ctx.split()
        with ctx.focus():
            hx = ctx.intro()
            h_eq, h_in = ctx.cases(
                ctx.mp(ctx.and_left(_mem_cons_iff(ctx, x0, y0, append[A](l10, l20))), hx)
            )
            with ctx.focus():
                # x0 = y0, but y0 ∉ append(l10, cons(x0, l20)) while x0 ∈ append(l10, cons(x0, l20))
                x_in_c = ctx.mp(
                    ctx.and_right(_mem_cons_iff(ctx, x0, x0, l20)),
                    ctx.or_inl(ctx.refl(x0), mem[A](x0, l20)),
                )
                x_in_app = ctx.mp(
                    ctx.and_right(_mem_append_iff(ctx, x0, l10, cons[A](x0, l20))),
                    ctx.or_inr(mem[A](x0, l10), x_in_c),
                )
                y_in_app = ctx.subst(
                    h_eq, x_in_app, (a, mem[A](a, append[A](l10, cons[A](x0, l20))))
                )
                ctx.exact(ctx.mp(y_not_in, y_in_app))
            with ctx.focus():
                ctx.exact(ctx.mp(x_not_in_tail, h_in))
        with ctx.focus():
            y_not_in_rem = ctx.have(Not(mem[A](y0, append[A](l10, l20))))
            with ctx.focus():
                hy = ctx.intro()
                h_l1, h_l2 = ctx.cases(ctx.mp(ctx.and_left(_mem_append_iff(ctx, y0, l10, l20)), hy))
                with ctx.focus():
                    y_in_full = ctx.mp(
                        ctx.and_right(_mem_append_iff(ctx, y0, l10, cons[A](x0, l20))),
                        ctx.or_inl(h_l1, mem[A](y0, cons[A](x0, l20))),
                    )
                    ctx.exact(ctx.mp(y_not_in, y_in_full))
                with ctx.focus():
                    y_in_c = ctx.mp(
                        ctx.and_right(_mem_cons_iff(ctx, y0, x0, l20)),
                        ctx.or_inr(Eq(y0, x0), h_l2),
                    )
                    y_in_full = ctx.mp(
                        ctx.and_right(_mem_append_iff(ctx, y0, l10, cons[A](x0, l20))),
                        ctx.or_inr(mem[A](y0, l10), y_in_c),
                    )
                    ctx.exact(ctx.mp(y_not_in, y_in_full))
            ctx.exact(
                ctx.mp(
                    ctx.and_right(_nodup_cons_iff(ctx, y0, append[A](l10, l20))),
                    ctx.and_intro(y_not_in_rem, nd_rem),
                )
            )


@fin_bigop_thy.theorem
def bigop_nodup_equiv() -> Prop:
    return CM_C.forall(
        ForAll(
            [f_ac, xs, ys],
            nodup[A](xs)
            >> (
                nodup[A](ys)
                >> (
                    ForAll(a, Iff(mem[A](a, xs), mem[A](a, ys)))
                    >> Eq(
                        bigop[A, C](CM_C.mul, CM_C.one, f_ac, xs),
                        bigop[A, C](CM_C.mul, CM_C.one, f_ac, ys),
                    )
                )
            ),
        )
    )


@fin_bigop_thy.proof(bigop_nodup_equiv)
def _prove_bigop_nodup_equiv(ctx: ProofContext) -> None:
    op0, e0 = ctx.intro(), ctx.intro()
    h_cm = ctx.intro()
    f0 = ctx.intro()
    cm_c = CommMonoid(C, op0, e0)
    m_c = cm_c.monoid
    h_m = cm_c.part(ctx, h_cm, "monoid")
    ctx.induction()
    with ctx.focus():
        ctx.induction()
        with ctx.focus():
            _nd_nil, _nd_ys, _h_iff = ctx.intro(), ctx.intro(), ctx.intro()
            ctx.rfl()
        with ctx.focus():
            y0, ys_t = ctx.intro(), ctx.intro()
            _ih_ys = ctx.intro()
            _nd_nil, _nd_ys, h_iff = ctx.intro(), ctx.intro(), ctx.intro()
            y_in = ctx.mp(
                ctx.and_right(_mem_cons_iff(ctx, y0, y0, ys_t)),
                ctx.or_inl(ctx.refl(y0), mem[A](y0, ys_t)),
            )
            y_in_nil = ctx.mp(ctx.and_right(ctx.spec(h_iff, y0)), y_in)
            ctx.exact(
                ctx.absurd(
                    ctx.mp(ctx.and_left(_mem_nil_iff(ctx, y0)), y_in_nil), ctx.goals[0].target
                )
            )
    with ctx.focus():
        x0, xs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        ys0 = ctx.intro()
        h_nd_cx, h_nd_ys, h_iff = ctx.intro(), ctx.intro(), ctx.intro()
        pair_x = ctx.mp(ctx.and_left(_nodup_cons_iff(ctx, x0, xs0)), h_nd_cx)
        x_not_in_xs, nd_xs = ctx.and_left(pair_x), ctx.and_right(pair_x)
        x_in_cx = ctx.mp(
            ctx.and_right(_mem_cons_iff(ctx, x0, x0, xs0)),
            ctx.or_inl(ctx.refl(x0), mem[A](x0, xs0)),
        )
        x_in_ys = ctx.mp(ctx.and_left(ctx.spec(h_iff, x0)), x_in_cx)
        l10, h1 = ctx.obtain(ctx.mp(ctx.spec(ctx.thm(mem_split, sorts={A: A}), ys0, x0), x_in_ys))
        l20, ys_eq = ctx.obtain(h1)
        ys_rem = append[A](l10, l20)
        nd_split = ctx.subst(ys_eq, h_nd_ys, (ys, nodup[A](ys)))
        rem_pair = ctx.mp(ctx.spec(ctx.thm(nodup_remove_mid, sorts={A: A}), l10, x0, l20), nd_split)
        x_not_in_rem, nd_rem = ctx.and_left(rem_pair), ctx.and_right(rem_pair)
        # Prove ∀a. mem(a, xs0) ↔ mem(a, ys_rem)
        iff_rem = ctx.have(ForAll(a, Iff(mem[A](a, xs0), mem[A](a, ys_rem))))
        with ctx.focus():
            a0 = ctx.intro()
            ia = ctx.spec(h_iff, a0)
            ctx.split()
            with ctx.focus():
                ha_xs = ctx.intro()
                ha_cx = ctx.mp(
                    ctx.and_right(_mem_cons_iff(ctx, a0, x0, xs0)),
                    ctx.or_inr(Eq(a0, x0), ha_xs),
                )
                ha_ys = ctx.mp(ctx.and_left(ia), ha_cx)
                ha_sp = ctx.subst(ys_eq, ha_ys, (ys, mem[A](a0, ys)))
                h_l1, h_cl2 = ctx.cases(
                    ctx.mp(ctx.and_left(_mem_append_iff(ctx, a0, l10, cons[A](x0, l20))), ha_sp)
                )
                with ctx.focus():
                    ctx.exact(
                        ctx.mp(
                            ctx.and_right(_mem_append_iff(ctx, a0, l10, l20)),
                            ctx.or_inl(h_l1, mem[A](a0, l20)),
                        )
                    )
                with ctx.focus():
                    h_eq, h_l2 = ctx.cases(
                        ctx.mp(ctx.and_left(_mem_cons_iff(ctx, a0, x0, l20)), h_cl2)
                    )
                    with ctx.focus():
                        x_in_xs = ctx.subst(h_eq, ha_xs, (y, mem[A](y, xs0)))
                        ctx.exact(ctx.absurd(ctx.mp(x_not_in_xs, x_in_xs), mem[A](a0, ys_rem)))
                    with ctx.focus():
                        ctx.exact(
                            ctx.mp(
                                ctx.and_right(_mem_append_iff(ctx, a0, l10, l20)),
                                ctx.or_inr(mem[A](a0, l10), h_l2),
                            )
                        )
            with ctx.focus():
                ha_rem = ctx.intro()
                ha_sp = ctx.have(mem[A](a0, append[A](l10, cons[A](x0, l20))))
                with ctx.focus():
                    h_l1_b, h_l2_b = ctx.cases(
                        ctx.mp(ctx.and_left(_mem_append_iff(ctx, a0, l10, l20)), ha_rem)
                    )
                    with ctx.focus():
                        ctx.exact(
                            ctx.mp(
                                ctx.and_right(_mem_append_iff(ctx, a0, l10, cons[A](x0, l20))),
                                ctx.or_inl(h_l1_b, mem[A](a0, cons[A](x0, l20))),
                            )
                        )
                    with ctx.focus():
                        in_c = ctx.mp(
                            ctx.and_right(_mem_cons_iff(ctx, a0, x0, l20)),
                            ctx.or_inr(Eq(a0, x0), h_l2_b),
                        )
                        ctx.exact(
                            ctx.mp(
                                ctx.and_right(_mem_append_iff(ctx, a0, l10, cons[A](x0, l20))),
                                ctx.or_inr(mem[A](a0, l10), in_c),
                            )
                        )
                ha_ys = ctx.subst(ctx.symm(ys_eq), ha_sp, (ys, mem[A](a0, ys)))
                ha_cx = ctx.mp(ctx.and_right(ia), ha_ys)
                h_eq, h_xs = ctx.cases(ctx.mp(ctx.and_left(_mem_cons_iff(ctx, a0, x0, xs0)), ha_cx))
                with ctx.focus():
                    x_in_rem = ctx.subst(h_eq, ha_rem, (y, mem[A](y, ys_rem)))
                    ctx.exact(ctx.absurd(ctx.mp(x_not_in_rem, x_in_rem), mem[A](a0, xs0)))
                with ctx.focus():
                    ctx.exact(h_xs)
        ih_eq = ctx.mp(ctx.mp(ctx.mp(ctx.spec(ih, ys_rem), nd_xs), nd_rem), iff_rem)
        # bigop(cons(x0, xs0)) = op0(f0(x0), bigop(xs0)) = op0(f0(x0), op0(bigop(l10), bigop(l20)))
        #                      = op0(bigop(l10), op0(f0(x0), bigop(l20))) = bigop(ys0)
        b_app = ctx.mp(ctx.spec(ctx.thm(bigop_append, sorts={A: A, B: C}), op0, e0), h_m)
        ctx.rewrite(ys_eq)
        ctx.rewrite(ctx.spec(ctx.thm(bigop_cons, sorts={A: A, B: C}), op0, e0, f0, x0, xs0))
        ctx.rewrite(ih_eq)
        ctx.rewrite(ctx.spec(b_app, f0, l10, l20))
        ctx.rewrite(ctx.spec(b_app, f0, l10, cons[A](x0, l20)))
        ctx.rewrite(ctx.spec(ctx.thm(bigop_cons, sorts={A: A, B: C}), op0, e0, f0, x0, l20))
        fx = _app(f0, x0)
        bl1 = bigop[A, C](op0, e0, f0, l10)
        bl2 = bigop[A, C](op0, e0, f0, l20)
        u = Var("_u", C)
        ctx.exact(
            chain(
                ctx,
                ctx.symm(m_c.use(ctx, mul_assoc, h_m, fx, bl1, bl2)),
                ctx.congr(cm_c.use(ctx, mul_comm, h_cm, fx, bl1), (u, _app2(op0, u, bl2))),
                m_c.use(ctx, mul_assoc, h_m, bl1, fx, bl2),
            )
        )


@fin_bigop_thy.theorem
def finset_bigop_unique() -> Prop:
    return CM_C.forall(
        ForAll(
            [f_ac, S, v1, v2],
            finset_bigop(CM_C.mul, CM_C.one, f_ac, S, v1)
            >> (finset_bigop(CM_C.mul, CM_C.one, f_ac, S, v2) >> Eq(v1, v2)),
        )
    )


@fin_bigop_thy.proof(finset_bigop_unique)
def _prove_finset_bigop_unique(ctx: ProofContext) -> None:
    op0, e0 = ctx.intro(), ctx.intro()
    h_cm = ctx.intro()
    f0, _s0, _v1, _v2 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hv1, hv2 = ctx.intro(), ctx.intro()
    l10, hl1 = ctx.obtain(hv1)
    l20, hl2 = ctx.obtain(hv2)
    rep1, eq1 = ctx.and_left(hl1), ctx.and_right(hl1)
    rep2, eq2 = ctx.and_left(hl2), ctx.and_right(hl2)
    nd1, iff1 = ctx.and_left(rep1), ctx.and_right(rep1)
    nd2, iff2 = ctx.and_left(rep2), ctx.and_right(rep2)
    same = ctx.have(ForAll(a, Iff(mem[A](a, l10), mem[A](a, l20))))
    with ctx.focus():
        a0 = ctx.intro()
        i1, i2 = ctx.spec(iff1, a0), ctx.spec(iff2, a0)
        ctx.split()
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(ctx.mp(ctx.and_right(i2), ctx.mp(ctx.and_left(i1), h)))
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(ctx.mp(ctx.and_right(i1), ctx.mp(ctx.and_left(i2), h)))
    eq_b = ctx.mp(
        ctx.mp(
            ctx.mp(
                ctx.spec(
                    ctx.mp(ctx.spec(ctx.thm(bigop_nodup_equiv, sorts={A: A, C: C}), op0, e0), h_cm),
                    f0,
                    l10,
                    l20,
                ),
                nd1,
            ),
            nd2,
        ),
        same,
    )
    ctx.exact(chain(ctx, ctx.symm(eq1), eq_b, eq2))


# --- disjoint union, filter split, and bijective reindexing ----------------------------


@fin_bigop_thy.theorem
def bigop_disjoint_union() -> Prop:
    return CM_C.forall(
        ForAll(
            [f_ac, xs, ys, zs],
            nodup[A](xs)
            >> (
                nodup[A](ys)
                >> (
                    nodup[A](zs)
                    >> (
                        ForAll(a, mem[A](a, xs) >> Not(mem[A](a, ys)))
                        >> (
                            ForAll(a, Iff(mem[A](a, zs), Or(mem[A](a, xs), mem[A](a, ys))))
                            >> Eq(
                                bigop[A, C](CM_C.mul, CM_C.one, f_ac, zs),
                                CM_C.mul(
                                    bigop[A, C](CM_C.mul, CM_C.one, f_ac, xs),
                                    bigop[A, C](CM_C.mul, CM_C.one, f_ac, ys),
                                ),
                            )
                        )
                    )
                )
            ),
        )
    )


@fin_bigop_thy.proof(bigop_disjoint_union)
def _prove_bigop_disjoint_union(ctx: ProofContext) -> None:
    op0, e0 = ctx.intro(), ctx.intro()
    h_cm = ctx.intro()
    f0, xs0, ys0, zs0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    nd_xs, nd_ys, nd_zs = ctx.intro(), ctx.intro(), ctx.intro()
    h_disj, h_iff = ctx.intro(), ctx.intro()
    cm_c = CommMonoid(C, op0, e0)
    h_m = cm_c.part(ctx, h_cm, "monoid")
    nd_app = ctx.mp(
        ctx.mp(ctx.mp(ctx.spec(ctx.thm(nodup_append, sorts={A: A}), xs0, ys0), nd_xs), nd_ys),
        h_disj,
    )
    same = ctx.have(ForAll(a, Iff(mem[A](a, zs0), mem[A](a, append[A](xs0, ys0)))))
    with ctx.focus():
        a0 = ctx.intro()
        iz = ctx.spec(h_iff, a0)
        ia = _mem_append_iff(ctx, a0, xs0, ys0)
        ctx.split()
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(ctx.mp(ctx.and_right(ia), ctx.mp(ctx.and_left(iz), h)))
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(ctx.mp(ctx.and_right(iz), ctx.mp(ctx.and_left(ia), h)))
    eq_equiv = ctx.mp(
        ctx.mp(
            ctx.mp(
                ctx.spec(
                    ctx.mp(ctx.spec(ctx.thm(bigop_nodup_equiv, sorts={A: A, C: C}), op0, e0), h_cm),
                    f0,
                    zs0,
                    append[A](xs0, ys0),
                ),
                nd_zs,
            ),
            nd_app,
        ),
        same,
    )
    eq_app = ctx.spec(
        ctx.mp(ctx.spec(ctx.thm(bigop_append, sorts={A: A, B: C}), op0, e0), h_m), f0, xs0, ys0
    )
    ctx.exact(ctx.trans(eq_equiv, eq_app))


@fin_bigop_thy.theorem
def bigop_split_filter() -> Prop:
    return CM_C.forall(
        ForAll(
            [f_ac, P_pred, xs],
            nodup[A](xs)
            >> Exists(
                [ys, zs],
                And(
                    And(
                        And(
                            nodup[A](ys),
                            ForAll(a, Iff(mem[A](a, ys), And(mem[A](a, xs), set_mem(a, P_pred)))),
                        ),
                        And(
                            nodup[A](zs),
                            ForAll(
                                a, Iff(mem[A](a, zs), And(mem[A](a, xs), Not(set_mem(a, P_pred))))
                            ),
                        ),
                    ),
                    Eq(
                        bigop[A, C](CM_C.mul, CM_C.one, f_ac, xs),
                        CM_C.mul(
                            bigop[A, C](CM_C.mul, CM_C.one, f_ac, ys),
                            bigop[A, C](CM_C.mul, CM_C.one, f_ac, zs),
                        ),
                    ),
                ),
            ),
        )
    )


@fin_bigop_thy.proof(bigop_split_filter)
def _prove_bigop_split_filter(ctx: ProofContext) -> None:
    op0, e0 = ctx.intro(), ctx.intro()
    h_cm = ctx.intro()
    f0, p0, xs0 = ctx.intro(), ctx.intro(), ctx.intro()
    nd_xs = ctx.intro()
    ys0, hys = ctx.obtain(
        ctx.mp(ctx.spec(ctx.thm(list_filter_exists, sorts={A: A}), p0, xs0), nd_xs)
    )
    zs0, hzs = ctx.obtain(
        ctx.mp(ctx.spec(ctx.thm(list_filter_exists, sorts={A: A}), compl(p0), xs0), nd_xs)
    )
    nd_ys, iff_ys = ctx.and_left(hys), ctx.and_right(hys)
    nd_zs, iff_zs = ctx.and_left(hzs), ctx.and_right(hzs)
    h_disj = ctx.have(ForAll(a, mem[A](a, ys0) >> Not(mem[A](a, zs0))))
    with ctx.focus():
        a0 = ctx.intro()
        hy = ctx.intro()
        hz = ctx.intro()
        pa = ctx.and_right(ctx.mp(ctx.and_left(ctx.spec(iff_ys, a0)), hy))
        npa = ctx.and_right(ctx.mp(ctx.and_left(ctx.spec(iff_zs, a0)), hz))
        ctx.exact(ctx.mp(npa, pa))
    h_union = ctx.have(ForAll(a, Iff(mem[A](a, xs0), Or(mem[A](a, ys0), mem[A](a, zs0)))))
    with ctx.focus():
        a0 = ctx.intro()
        iy, iz = ctx.spec(iff_ys, a0), ctx.spec(iff_zs, a0)
        ctx.split()
        with ctx.focus():
            hx = ctx.intro()
            h_p, h_np = ctx.cases(ctx.thm(em, {EM_P: set_mem(a0, p0)}))
            with ctx.focus():
                ctx.left()
                ctx.exact(ctx.mp(ctx.and_right(iy), ctx.and_intro(hx, h_p)))
            with ctx.focus():
                ctx.right()
                ctx.exact(ctx.mp(ctx.and_right(iz), ctx.and_intro(hx, h_np)))
        with ctx.focus():
            h_or = ctx.intro()
            h1, h2 = ctx.cases(h_or)
            with ctx.focus():
                ctx.exact(ctx.and_left(ctx.mp(ctx.and_left(iy), h1)))
            with ctx.focus():
                ctx.exact(ctx.and_left(ctx.mp(ctx.and_left(iz), h2)))
    eq_split = ctx.mp(
        ctx.mp(
            ctx.mp(
                ctx.mp(
                    ctx.mp(
                        ctx.spec(
                            ctx.mp(
                                ctx.spec(
                                    ctx.thm(bigop_disjoint_union, sorts={A: A, C: C}), op0, e0
                                ),
                                h_cm,
                            ),
                            f0,
                            ys0,
                            zs0,
                            xs0,
                        ),
                        nd_ys,
                    ),
                    nd_zs,
                ),
                nd_xs,
            ),
            h_disj,
        ),
        h_union,
    )
    ctx.exists(ys0)
    ctx.exists(zs0)
    ctx.exact(ctx.and_intro(ctx.and_intro(hys, hzs), eq_split))


@fin_bigop_thy.theorem
def bigop_reindex_bij() -> Prop:
    return CM_C.forall(
        ForAll(
            [f_ab, g_bc, xs, ys_b],
            nodup[A](xs)
            >> (
                nodup[B](ys_b)
                >> (
                    injective(f_ab)
                    >> (
                        ForAll(a, mem[A](a, xs) >> mem[B](_app(f_ab, a), ys_b))
                        >> (
                            ForAll(
                                b,
                                mem[B](b, ys_b)
                                >> Exists(a, And(mem[A](a, xs), Eq(_app(f_ab, a), b))),
                            )
                            >> Eq(
                                bigop[B, C](CM_C.mul, CM_C.one, g_bc, ys_b),
                                bigop[A, C](
                                    CM_C.mul, CM_C.one, Lam(a, _app(g_bc, _app(f_ab, a))), xs
                                ),
                            )
                        )
                    )
                )
            ),
        )
    )


@fin_bigop_thy.proof(bigop_reindex_bij)
def _prove_bigop_reindex_bij(ctx: ProofContext) -> None:
    op0, e0 = ctx.intro(), ctx.intro()
    h_cm = ctx.intro()
    f0, g0, xs0, ys0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    nd_xs, nd_ys, h_inj, h_into, h_onto = (
        ctx.intro(),
        ctx.intro(),
        ctx.intro(),
        ctx.intro(),
        ctx.intro(),
    )
    mapped = map_list[A, B](f0, xs0)
    nd_map = ctx.mp(
        ctx.mp(ctx.spec(ctx.thm(nodup_map_inj, sorts={A: A, B: B}), f0, xs0), h_inj), nd_xs
    )
    same = ctx.have(ForAll(b, Iff(mem[B](b, ys0), mem[B](b, mapped))))
    with ctx.focus():
        b0 = ctx.intro()
        mm = ctx.spec(ctx.thm(mem_map, sorts={A: A, B: B}), f0, xs0, b0)
        ctx.split()
        with ctx.focus():
            hb = ctx.intro()
            ctx.exact(ctx.mp(ctx.and_right(mm), ctx.mp(ctx.spec(h_onto, b0), hb)))
        with ctx.focus():
            hb = ctx.intro()
            a0, ha = ctx.obtain(ctx.mp(ctx.and_left(mm), hb))
            fa_in = ctx.mp(ctx.spec(h_into, a0), ctx.and_left(ha))
            ctx.exact(ctx.subst(ctx.and_right(ha), fa_in, (b2, mem[B](b2, ys0))))
    eq_equiv = ctx.mp(
        ctx.mp(
            ctx.mp(
                ctx.spec(
                    ctx.mp(ctx.spec(ctx.thm(bigop_nodup_equiv, sorts={A: B, C: C}), op0, e0), h_cm),
                    g0,
                    ys0,
                    mapped,
                ),
                nd_ys,
            ),
            nd_map,
        ),
        same,
    )
    eq_map = ctx.spec(ctx.thm(bigop_map, sorts={A: A, B: B, C: C}), op0, e0, g0, f0, xs0)
    ctx.exact(ctx.trans(eq_equiv, eq_map))


# --- product_list properties, card_prod, bigop_product and bigop_swap ------------------


@fin_bigop_thy.theorem
def product_nil() -> Prop:
    return ForAll(ys_b, Eq(product_list[A, B](nil[A](), ys_b), nil[Prod(A, B)]()))


@fin_bigop_thy.proof(product_nil)
def _prove_product_nil(ctx: ProofContext) -> None:
    ys0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(product_list, sorts={A: A, B: B}), nil[A](), ys0))
    rec_nil = ctx.thm(List.rec_law("nil"), sorts={"A": A, "R": List(Prod(A, B))})
    ih_v = Var("ih", List(Prod(A, B)))
    ctx.exact(
        ctx.spec(
            rec_nil,
            nil[Prod(A, B)](),
            Lam(
                [x, xs, ih_v],
                append[Prod(A, B)](
                    map_list[B, Prod(A, B)](Lam(_b_var, pair[A, B](x, _b_var)), ys0), ih_v
                ),
            ),
        )
    )


@fin_bigop_thy.theorem
def product_cons() -> Prop:
    return ForAll(
        [x, xs, ys_b],
        Eq(
            product_list[A, B](cons[A](x, xs), ys_b),
            append[Prod(A, B)](
                map_list[B, Prod(A, B)](Lam(b, pair[A, B](x, b)), ys_b),
                product_list[A, B](xs, ys_b),
            ),
        ),
    )


@fin_bigop_thy.proof(product_cons)
def _prove_product_cons(ctx: ProofContext) -> None:
    x0, xs0, ys0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(product_list, sorts={A: A, B: B}), cons[A](x0, xs0), ys0))
    ctx.rewrite(ctx.spec(ctx.thm(product_list, sorts={A: A, B: B}), xs0, ys0))
    rec_cons = ctx.thm(List.rec_law("cons"), sorts={"A": A, "R": List(Prod(A, B))})
    ih_v = Var("ih", List(Prod(A, B)))
    ctx.exact(
        ctx.spec(
            rec_cons,
            nil[Prod(A, B)](),
            Lam(
                [x, xs, ih_v],
                append[Prod(A, B)](
                    map_list[B, Prod(A, B)](Lam(_b_var, pair[A, B](x, _b_var)), ys0), ih_v
                ),
            ),
            x0,
            xs0,
        )
    )


@fin_bigop_thy.theorem
def length_product() -> Prop:
    return ForAll(
        [xs, ys_b],
        Eq(
            length[Prod(A, B)](product_list[A, B](xs, ys_b)),
            nat_mul(length[A](xs), length[B](ys_b)),
        ),
    )


@fin_bigop_thy.proof(length_product)
def _prove_length_product(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ys0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(product_nil, sorts={A: A, B: B}), ys0))
        ctx.rewrite(ctx.thm(length_nil, sorts={A: Prod(A, B)}))
        ctx.rewrite(ctx.thm(length_nil, sorts={A: A}))
        ctx.exact(ctx.symm(ctx.spec(ctx.thm(zero_mul), length[B](ys0))))
    with ctx.focus():
        x0, xs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        ys0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(product_cons, sorts={A: A, B: B}), x0, xs0, ys0))
        ctx.rewrite(
            ctx.spec(
                ctx.thm(length_append, sorts={A: Prod(A, B)}),
                map_list[B, Prod(A, B)](Lam(b, pair[A, B](x0, b)), ys0),
                product_list[A, B](xs0, ys0),
            )
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(length_map, sorts={A: B, B: Prod(A, B)}), ys0, Lam(b, pair[A, B](x0, b))
            )
        )
        ctx.rewrite(ctx.spec(ih, ys0))
        ctx.rewrite(ctx.spec(ctx.thm(length_cons, sorts={A: A}), x0, xs0))
        ctx.rewrite(ctx.spec(ctx.thm(succ_mul), length[A](xs0), length[B](ys0)))
        ctx.exact(
            ctx.spec(ctx.thm(add_comm), length[B](ys0), nat_mul(length[A](xs0), length[B](ys0)))
        )


@fin_bigop_thy.theorem
def mem_product() -> Prop:
    return ForAll(
        [xs, ys_b, p_ab],
        Iff(
            mem[Prod(A, B)](p_ab, product_list[A, B](xs, ys_b)),
            And(mem[A](fst[A, B](p_ab), xs), mem[B](snd[A, B](p_ab), ys_b)),
        ),
    )


@fin_bigop_thy.proof(mem_product)
def _prove_mem_product(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ys0, p0 = ctx.intro(), ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(product_nil, sorts={A: A, B: B}), ys0))
        mn_p = _mem_nil_iff(ctx, p0, sort=Prod(A, B))
        mn_a = _mem_nil_iff(ctx, fst[A, B](p0), sort=A)
        ctx.split()
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(ctx.absurd(ctx.mp(ctx.and_left(mn_p), h), ctx.goals[0].target))
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(ctx.absurd(ctx.mp(ctx.and_left(mn_a), ctx.and_left(h)), ctx.goals[0].target))
    with ctx.focus():
        x0, xs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        ys0, p0 = ctx.intro(), ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(product_cons, sorts={A: A, B: B}), x0, xs0, ys0))
        row = map_list[B, Prod(A, B)](Lam(b, pair[A, B](x0, b)), ys0)
        ma = _mem_append_iff(ctx, p0, row, product_list[A, B](xs0, ys0), sort=Prod(A, B))
        mm = ctx.spec(
            ctx.thm(mem_map, sorts={A: B, B: Prod(A, B)}), Lam(b, pair[A, B](x0, b)), ys0, p0
        )
        mc = _mem_cons_iff(ctx, fst[A, B](p0), x0, xs0, sort=A)
        ih_p = ctx.spec(ih, ys0, p0)
        ctx.split()
        with ctx.focus():
            h = ctx.intro()
            h_row, h_rest = ctx.cases(ctx.mp(ctx.and_left(ma), h))
            with ctx.focus():
                b0, hb = ctx.obtain(ctx.mp(ctx.and_left(mm), h_row))
                b_in_ys, eq_pair = ctx.and_left(hb), ctx.and_right(hb)
                fst_eq = ctx.trans(
                    ctx.congr(ctx.symm(eq_pair), (p_ab, fst[A, B](p_ab))),
                    ctx.spec(ctx.thm(fst_pair, sorts={A: A, B: B}), x0, b0),
                )
                snd_eq = ctx.trans(
                    ctx.congr(ctx.symm(eq_pair), (p_ab, snd[A, B](p_ab))),
                    ctx.spec(ctx.thm(snd_pair, sorts={A: A, B: B}), x0, b0),
                )
                in_cx = ctx.mp(ctx.and_right(mc), ctx.or_inl(fst_eq, mem[A](fst[A, B](p0), xs0)))
                snd_in = ctx.subst(ctx.symm(snd_eq), b_in_ys, (b2, mem[B](b2, ys0)))
                ctx.exact(ctx.and_intro(in_cx, snd_in))
            with ctx.focus():
                pr = ctx.mp(ctx.and_left(ih_p), h_rest)
                in_cx = ctx.mp(
                    ctx.and_right(mc),
                    ctx.or_inr(Eq(fst[A, B](p0), x0), ctx.and_left(pr)),
                )
                ctx.exact(ctx.and_intro(in_cx, ctx.and_right(pr)))
        with ctx.focus():
            h = ctx.intro()
            h_fst, h_snd = ctx.and_left(h), ctx.and_right(h)
            h_eq, h_tail = ctx.cases(ctx.mp(ctx.and_left(mc), h_fst))
            with ctx.focus():
                ex_b = ctx.have(Exists(b, And(mem[B](b, ys0), Eq(pair[A, B](x0, b), p0))))
                with ctx.focus():
                    ctx.exists(snd[A, B](p0))
                    ctx.split()
                    with ctx.focus():
                        ctx.exact(h_snd)
                    with ctx.focus():
                        ctx.rewrite(ctx.symm(h_eq))
                        ctx.exact(ctx.spec(ctx.thm(pair_eta, sorts={A: A, B: B}), p0))
                in_row = ctx.mp(ctx.and_right(mm), ex_b)
                ctx.exact(
                    ctx.mp(
                        ctx.and_right(ma),
                        ctx.or_inl(in_row, mem[Prod(A, B)](p0, product_list[A, B](xs0, ys0))),
                    )
                )
            with ctx.focus():
                in_rest = ctx.mp(ctx.and_right(ih_p), ctx.and_intro(h_tail, h_snd))
                ctx.exact(ctx.mp(ctx.and_right(ma), ctx.or_inr(mem[Prod(A, B)](p0, row), in_rest)))


@fin_bigop_thy.theorem
def nodup_product() -> Prop:
    return ForAll(
        [xs, ys_b],
        nodup[A](xs) >> (nodup[B](ys_b) >> nodup[Prod(A, B)](product_list[A, B](xs, ys_b))),
    )


@fin_bigop_thy.proof(nodup_product)
def _prove_nodup_product(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ys0 = ctx.intro()
        _nd_nil, _nd_ys = ctx.intro(), ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(product_nil, sorts={A: A, B: B}), ys0))
        ctx.exact(
            ctx.mp(
                ctx.and_right(
                    _iff_of_eq(
                        ctx,
                        nodup[Prod(A, B)](nil[Prod(A, B)]()),
                        Truth,
                        ctx.thm(nodup_nil, sorts={A: Prod(A, B)}),
                    )
                ),
                _truth_proof(ctx),
            )
        )
    with ctx.focus():
        x0, xs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        ys0 = ctx.intro()
        nd_cx, nd_ys = ctx.intro(), ctx.intro()
        pair_x = ctx.mp(ctx.and_left(_nodup_cons_iff(ctx, x0, xs0)), nd_cx)
        x_not_in_xs, nd_xs = ctx.and_left(pair_x), ctx.and_right(pair_x)
        ctx.rewrite(ctx.spec(ctx.thm(product_cons, sorts={A: A, B: B}), x0, xs0, ys0))
        row_fn = Lam(b, pair[A, B](x0, b))
        row = map_list[B, Prod(A, B)](row_fn, ys0)
        inj_row = ctx.have(injective(row_fn))
        with ctx.focus():
            b10, b20 = ctx.intro(), ctx.intro()
            heq = ctx.intro()
            ctx.exact(
                ctx.and_right(
                    ctx.mp(ctx.spec(ctx.thm(pair_inj, sorts={A: A, B: B}), x0, b10, x0, b20), heq)
                )
            )
        nd_row = ctx.mp(
            ctx.mp(
                ctx.spec(ctx.thm(nodup_map_inj, sorts={A: B, B: Prod(A, B)}), row_fn, ys0), inj_row
            ),
            nd_ys,
        )
        nd_rest = ctx.mp(ctx.mp(ctx.spec(ih, ys0), nd_xs), nd_ys)
        disj = ctx.have(
            ForAll(
                p_ab,
                mem[Prod(A, B)](p_ab, row)
                >> Not(mem[Prod(A, B)](p_ab, product_list[A, B](xs0, ys0))),
            )
        )
        with ctx.focus():
            p0 = ctx.intro()
            h_row, h_rest = ctx.intro(), ctx.intro()
            mm = ctx.spec(ctx.thm(mem_map, sorts={A: B, B: Prod(A, B)}), row_fn, ys0, p0)
            b0, hb = ctx.obtain(ctx.mp(ctx.and_left(mm), h_row))
            fst_eq = ctx.trans(
                ctx.congr(ctx.symm(ctx.and_right(hb)), (p_ab, fst[A, B](p_ab))),
                ctx.spec(ctx.thm(fst_pair, sorts={A: A, B: B}), x0, b0),
            )
            fst_in_xs = ctx.and_left(
                ctx.mp(
                    ctx.and_left(ctx.spec(ctx.thm(mem_product, sorts={A: A, B: B}), xs0, ys0, p0)),
                    h_rest,
                )
            )
            x_in_xs = ctx.subst(fst_eq, fst_in_xs, (a, mem[A](a, xs0)))
            ctx.exact(ctx.mp(x_not_in_xs, x_in_xs))
        ctx.exact(
            ctx.mp(
                ctx.mp(
                    ctx.mp(
                        ctx.spec(
                            ctx.thm(nodup_append, sorts={A: Prod(A, B)}),
                            row,
                            product_list[A, B](xs0, ys0),
                        ),
                        nd_row,
                    ),
                    nd_rest,
                ),
                disj,
            )
        )


@fin_bigop_thy.theorem
def card_prod() -> Prop:
    return ForAll(
        [S, T_b, m, n],
        has_card(S, m) >> (has_card(T_b, n) >> has_card(prod_set(S, T_b), nat_mul(m, n))),
    )


@fin_bigop_thy.proof(card_prod)
def _prove_card_prod(ctx: ProofContext) -> None:
    _s0, _t0, _m0, _n0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hs, ht = ctx.intro(), ctx.intro()
    xs0, hxs = ctx.obtain(hs)
    ys0, hys = ctx.obtain(ht)
    rep_s, len_s = ctx.and_left(hxs), ctx.and_right(hxs)
    rep_t, len_t = ctx.and_left(hys), ctx.and_right(hys)
    nd_xs, iff_xs = ctx.and_left(rep_s), ctx.and_right(rep_s)
    nd_ys, iff_ys = ctx.and_left(rep_t), ctx.and_right(rep_t)
    ctx.exists(product_list[A, B](xs0, ys0))
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.exact(
                ctx.mp(
                    ctx.mp(ctx.spec(ctx.thm(nodup_product, sorts={A: A, B: B}), xs0, ys0), nd_xs),
                    nd_ys,
                )
            )
        with ctx.focus():
            p0 = ctx.intro()
            mp = ctx.spec(ctx.thm(mem_product, sorts={A: A, B: B}), xs0, ys0, p0)
            ix = ctx.spec(iff_xs, fst[A, B](p0))
            iy = ctx.spec(iff_ys, snd[A, B](p0))
            ctx.split()
            with ctx.focus():
                h = ctx.intro()
                pr = ctx.mp(ctx.and_left(mp), h)
                ctx.exact(
                    ctx.and_intro(
                        ctx.mp(ctx.and_left(ix), ctx.and_left(pr)),
                        ctx.mp(ctx.and_left(iy), ctx.and_right(pr)),
                    )
                )
            with ctx.focus():
                h = ctx.intro()
                ctx.exact(
                    ctx.mp(
                        ctx.and_right(mp),
                        ctx.and_intro(
                            ctx.mp(ctx.and_right(ix), ctx.and_left(h)),
                            ctx.mp(ctx.and_right(iy), ctx.and_right(h)),
                        ),
                    )
                )
    with ctx.focus():
        ctx.rewrite(ctx.spec(ctx.thm(length_product, sorts={A: A, B: B}), xs0, ys0))
        ctx.rewrite(len_s)
        ctx.rewrite(len_t)
        ctx.rfl()


@fin_bigop_thy.theorem
def bigop_product() -> Prop:
    return M_C.forall(
        ForAll(
            [g_prod, xs, ys_b],
            Eq(
                bigop[Prod(A, B), C](M_C.mul, M_C.one, g_prod, product_list[A, B](xs, ys_b)),
                bigop[A, C](
                    M_C.mul,
                    M_C.one,
                    Lam(
                        a,
                        bigop[B, C](M_C.mul, M_C.one, Lam(b, _app(g_prod, pair[A, B](a, b))), ys_b),
                    ),
                    xs,
                ),
            ),
        )
    )


@fin_bigop_thy.proof(bigop_product)
def _prove_bigop_product(ctx: ProofContext) -> None:
    op0, e0 = ctx.intro(), ctx.intro()
    h_m = ctx.intro()
    g0 = ctx.intro()
    ctx.induction()
    with ctx.focus():
        ys0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(product_nil, sorts={A: A, B: B}), ys0))
        ctx.rewrite(ctx.spec(ctx.thm(bigop_nil, sorts={A: Prod(A, B), B: C}), op0, e0, g0))
        ctx.rewrite(
            ctx.spec(
                ctx.thm(bigop_nil, sorts={A: A, B: C}),
                op0,
                e0,
                Lam(a, bigop[B, C](op0, e0, Lam(b, _app(g0, pair[A, B](a, b))), ys0)),
            )
        )
        ctx.rfl()
    with ctx.focus():
        x0, xs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        ys0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(product_cons, sorts={A: A, B: B}), x0, xs0, ys0))
        b_app = ctx.mp(ctx.spec(ctx.thm(bigop_append, sorts={A: Prod(A, B), B: C}), op0, e0), h_m)
        row = map_list[B, Prod(A, B)](Lam(b, pair[A, B](x0, b)), ys0)
        ctx.rewrite(ctx.spec(b_app, g0, row, product_list[A, B](xs0, ys0)))
        ctx.rewrite(
            ctx.spec(
                ctx.thm(bigop_map, sorts={A: B, B: Prod(A, B), C: C}),
                op0,
                e0,
                g0,
                Lam(b, pair[A, B](x0, b)),
                ys0,
            )
        )
        ctx.rewrite(ctx.spec(ih, ys0))
        ctx.rewrite(
            ctx.spec(
                ctx.thm(bigop_cons, sorts={A: A, B: C}),
                op0,
                e0,
                Lam(a, bigop[B, C](op0, e0, Lam(b, _app(g0, pair[A, B](a, b))), ys0)),
                x0,
                xs0,
            )
        )
        ctx.rfl()


@fin_bigop_thy.theorem
def bigop_swap() -> Prop:
    return CM_C.forall(
        ForAll(
            [g_curried, xs, ys_b],
            Eq(
                bigop[A, C](
                    CM_C.mul,
                    CM_C.one,
                    Lam(a, bigop[B, C](CM_C.mul, CM_C.one, Lam(b, _app2(g_curried, a, b)), ys_b)),
                    xs,
                ),
                bigop[B, C](
                    CM_C.mul,
                    CM_C.one,
                    Lam(b, bigop[A, C](CM_C.mul, CM_C.one, Lam(a, _app2(g_curried, a, b)), xs)),
                    ys_b,
                ),
            ),
        )
    )


@fin_bigop_thy.proof(bigop_swap)
def _prove_bigop_swap(ctx: ProofContext) -> None:
    op0, e0 = ctx.intro(), ctx.intro()
    h_cm = ctx.intro()
    g0 = ctx.intro()
    cm_c = CommMonoid(C, op0, e0)
    h_m = cm_c.part(ctx, h_cm, "monoid")
    ctx.induction()
    with ctx.focus():
        ys0 = ctx.intro()
        ctx.rewrite(
            ctx.spec(
                ctx.thm(bigop_nil, sorts={A: A, B: C}),
                op0,
                e0,
                Lam(a, bigop[B, C](op0, e0, Lam(b, _app2(g0, a, b)), ys0)),
            )
        )
        congr_nil = ctx.have(
            ForAll(
                b,
                mem[B](b, ys0) >> Eq(bigop[A, C](op0, e0, Lam(a, _app2(g0, a, b)), nil[A]()), e0),
            )
        )
        with ctx.focus():
            b0 = ctx.intro()
            _hb = ctx.intro()
            ctx.exact(
                ctx.spec(ctx.thm(bigop_nil, sorts={A: A, B: C}), op0, e0, Lam(a, _app2(g0, a, b0)))
            )
        eq_c = ctx.mp(
            ctx.spec(
                ctx.thm(bigop_congr, sorts={A: B, B: C}),
                op0,
                e0,
                Lam(b, bigop[A, C](op0, e0, Lam(a, _app2(g0, a, b)), nil[A]())),
                Lam(b, e0),
                ys0,
            ),
            congr_nil,
        )
        ctx.rewrite(eq_c)
        ctx.exact(
            ctx.symm(
                ctx.spec(
                    ctx.mp(ctx.spec(ctx.thm(bigop_const_id, sorts={A: B, B: C}), op0, e0), h_m),
                    ys0,
                )
            )
        )
    with ctx.focus():
        x0, xs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        ys0 = ctx.intro()
        ctx.rewrite(
            ctx.spec(
                ctx.thm(bigop_cons, sorts={A: A, B: C}),
                op0,
                e0,
                Lam(a, bigop[B, C](op0, e0, Lam(b, _app2(g0, a, b)), ys0)),
                x0,
                xs0,
            )
        )
        ctx.rewrite(ctx.spec(ih, ys0))
        ctx.rewrite(
            ctx.symm(
                ctx.spec(
                    ctx.mp(ctx.spec(ctx.thm(bigop_op, sorts={A: B, B: C}), op0, e0), h_cm),
                    Lam(b, _app2(g0, x0, b)),
                    Lam(b, bigop[A, C](op0, e0, Lam(a, _app2(g0, a, b)), xs0)),
                    ys0,
                )
            )
        )
        congr_step = ctx.have(
            ForAll(
                b,
                mem[B](b, ys0)
                >> Eq(
                    _app2(
                        op0, _app2(g0, x0, b), bigop[A, C](op0, e0, Lam(a, _app2(g0, a, b)), xs0)
                    ),
                    bigop[A, C](op0, e0, Lam(a, _app2(g0, a, b)), cons[A](x0, xs0)),
                ),
            )
        )
        with ctx.focus():
            b0 = ctx.intro()
            _hb = ctx.intro()
            ctx.exact(
                ctx.symm(
                    ctx.spec(
                        ctx.thm(bigop_cons, sorts={A: A, B: C}),
                        op0,
                        e0,
                        Lam(a, _app2(g0, a, b0)),
                        x0,
                        xs0,
                    )
                )
            )
        ctx.exact(
            ctx.mp(
                ctx.spec(
                    ctx.thm(bigop_congr, sorts={A: B, B: C}),
                    op0,
                    e0,
                    Lam(
                        b,
                        _app2(
                            op0,
                            _app2(g0, x0, b),
                            bigop[A, C](op0, e0, Lam(a, _app2(g0, a, b)), xs0),
                        ),
                    ),
                    Lam(b, bigop[A, C](op0, e0, Lam(a, _app2(g0, a, b)), cons[A](x0, xs0))),
                    ys0,
                ),
                congr_step,
            )
        )


# --- finite Nat range [0, 1, …, n - 1] -------------------------------------------------


@fin_bigop_thy.theorem
def range_zero() -> Prop:
    return Eq(range_list(zero), nil[Nat]())


@fin_bigop_thy.proof(range_zero)
def _prove_range_zero(ctx: ProofContext) -> None:
    ctx.rewrite(ctx.spec(ctx.thm(range_list), zero))
    ih_n = Var("ih", List(Nat))
    ctx.exact(
        ctx.spec(
            ctx.thm(_nat_rec_zero, sorts={"R": List(Nat)}),
            nil[Nat](),
            Lam([n, ih_n], append[Nat](ih_n, cons[Nat](n, nil[Nat]()))),
        )
    )


@fin_bigop_thy.theorem
def range_succ() -> Prop:
    return ForAll(n, Eq(range_list(succ(n)), append[Nat](range_list(n), cons[Nat](n, nil[Nat]()))))


@fin_bigop_thy.proof(range_succ)
def _prove_range_succ(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(range_list), succ(n0)))
    ctx.rewrite(ctx.spec(ctx.thm(range_list), n0))
    ih_n = Var("ih", List(Nat))
    ctx.exact(
        ctx.spec(
            ctx.thm(_nat_rec_succ, sorts={"R": List(Nat)}),
            nil[Nat](),
            Lam([n, ih_n], append[Nat](ih_n, cons[Nat](n, nil[Nat]()))),
            n0,
        )
    )


@fin_bigop_thy.theorem
def length_range() -> Prop:
    return ForAll(n, Eq(length[Nat](range_list(n)), n))


@fin_bigop_thy.proof(length_range)
def _prove_length_range(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(ctx.thm(range_zero))
        ctx.exact(ctx.thm(length_nil, sorts={A: Nat}))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(range_succ), n0))
        ctx.rewrite(
            ctx.spec(
                ctx.thm(length_append, sorts={A: Nat}), range_list(n0), cons[Nat](n0, nil[Nat]())
            )
        )
        ctx.rewrite(ih)
        ctx.rewrite(ctx.spec(ctx.thm(length_cons, sorts={A: Nat}), n0, nil[Nat]()))
        ctx.rewrite(ctx.thm(length_nil, sorts={A: Nat}))
        ctx.rewrite(ctx.spec(ctx.thm(add_succ), n0, zero))
        ctx.rewrite(ctx.spec(ctx.thm(add_zero), n0))
        ctx.rfl()


@fin_bigop_thy.theorem
def mem_range_iff() -> Prop:
    return ForAll([n, k], Iff(mem[Nat](k, range_list(n)), lt(k, n)))


@fin_bigop_thy.proof(mem_range_iff)
def _prove_mem_range_iff(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        k0 = ctx.intro()
        ctx.rewrite(ctx.thm(range_zero))
        mn = _mem_nil_iff(ctx, k0, sort=Nat)
        ctx.split()
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(ctx.absurd(ctx.mp(ctx.and_left(mn), h), lt(k0, zero)))
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(
                ctx.absurd(ctx.mp(ctx.spec(ctx.thm(not_lt_zero), k0), h), ctx.goals[0].target)
            )
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        k0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(range_succ), n0))
        ma = _mem_append_iff(ctx, k0, range_list(n0), cons[Nat](n0, nil[Nat]()), sort=Nat)
        mc = _mem_cons_iff(ctx, k0, n0, nil[Nat](), sort=Nat)
        mn = _mem_nil_iff(ctx, k0, sort=Nat)
        ih_k = ctx.spec(ih, k0)
        ctx.split()
        with ctx.focus():
            h = ctx.intro()
            h_in_r, h_in_s = ctx.cases(ctx.mp(ctx.and_left(ma), h))
            with ctx.focus():
                k_lt_n = ctx.mp(ctx.and_left(ih_k), h_in_r)
                ctx.exact(
                    ctx.mp(
                        ctx.mp(ctx.spec(ctx.thm(lt_trans), k0, n0, succ(n0)), k_lt_n),
                        ctx.spec(ctx.thm(lt_succ), n0),
                    )
                )
            with ctx.focus():
                h_eq, h_nil = ctx.cases(ctx.mp(ctx.and_left(mc), h_in_s))
                with ctx.focus():
                    ctx.rewrite(h_eq)
                    ctx.exact(ctx.spec(ctx.thm(lt_succ), n0))
                with ctx.focus():
                    ctx.exact(ctx.absurd(ctx.mp(ctx.and_left(mn), h_nil), lt(k0, succ(n0))))
        with ctx.focus():
            h_lt = ctx.intro()  # succ(k0) <= succ(n0), i.e., k0 <= n0
            # From lt(k0, succ(n0)) = le(succ(k0), succ(n0)), derive le(k0, n0)
            from axiomweave.lib.arithmetic.order import le_of_succ_le_succ

            k_le_n = ctx.mp(ctx.spec(ctx.thm(le_of_succ_le_succ), k0, n0), h_lt)
            h_k_lt, h_k_eq = ctx.cases(ctx.mp(ctx.spec(ctx.thm(le_lt_or_eq), k0, n0), k_le_n))
            with ctx.focus():
                ctx.exact(
                    ctx.mp(
                        ctx.and_right(ma),
                        ctx.or_inl(
                            ctx.mp(ctx.and_right(ih_k), h_k_lt),
                            mem[Nat](k0, cons[Nat](n0, nil[Nat]())),
                        ),
                    )
                )
            with ctx.focus():
                in_s = ctx.mp(ctx.and_right(mc), ctx.or_inl(h_k_eq, mem[Nat](k0, nil[Nat]())))
                ctx.exact(ctx.mp(ctx.and_right(ma), ctx.or_inr(mem[Nat](k0, range_list(n0)), in_s)))


@fin_bigop_thy.theorem
def nodup_range() -> Prop:
    return ForAll(n, nodup[Nat](range_list(n)))


@fin_bigop_thy.proof(nodup_range)
def _prove_nodup_range(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(ctx.thm(range_zero))
        ctx.exact(
            ctx.mp(
                ctx.and_right(
                    _iff_of_eq(
                        ctx, nodup[Nat](nil[Nat]()), Truth, ctx.thm(nodup_nil, sorts={A: Nat})
                    )
                ),
                _truth_proof(ctx),
            )
        )
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(range_succ), n0))
        nd_nil = ctx.mp(
            ctx.and_right(
                _iff_of_eq(ctx, nodup[Nat](nil[Nat]()), Truth, ctx.thm(nodup_nil, sorts={A: Nat}))
            ),
            _truth_proof(ctx),
        )
        not_in_nil = ctx.have(Not(mem[Nat](n0, nil[Nat]())))
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(ctx.mp(ctx.and_left(_mem_nil_iff(ctx, n0, sort=Nat)), h))
        nd_single = ctx.mp(
            ctx.and_right(_nodup_cons_iff(ctx, n0, nil[Nat](), sort=Nat)),
            ctx.and_intro(not_in_nil, nd_nil),
        )
        disj = ctx.have(
            ForAll(k, mem[Nat](k, range_list(n0)) >> Not(mem[Nat](k, cons[Nat](n0, nil[Nat]()))))
        )
        with ctx.focus():
            k0 = ctx.intro()
            hk_r, hk_s = ctx.intro(), ctx.intro()
            k_lt_n = ctx.mp(ctx.and_left(ctx.spec(ctx.thm(mem_range_iff), n0, k0)), hk_r)
            h_eq, h_nil = ctx.cases(
                ctx.mp(ctx.and_left(_mem_cons_iff(ctx, k0, n0, nil[Nat](), sort=Nat)), hk_s)
            )
            with ctx.focus():
                n_lt_n = ctx.subst(h_eq, k_lt_n, (m, lt(m, n0)))
                ctx.exact(ctx.mp(ctx.spec(ctx.thm(lt_irrefl), n0), n_lt_n))
            with ctx.focus():
                ctx.exact(ctx.mp(ctx.and_left(_mem_nil_iff(ctx, k0, sort=Nat)), h_nil))
        ctx.exact(
            ctx.mp(
                ctx.mp(
                    ctx.mp(
                        ctx.spec(
                            ctx.thm(nodup_append, sorts={A: Nat}),
                            range_list(n0),
                            cons[Nat](n0, nil[Nat]()),
                        ),
                        ih,
                    ),
                    nd_single,
                ),
                disj,
            )
        )


@fin_bigop_thy.theorem
def bigop_range_zero() -> Prop:
    op_c, e_c = Var("op_c", Fun(C, C, C)), Var("e_c", C)
    return ForAll([op_c, e_c, f_nat], Eq(bigop[Nat, C](op_c, e_c, f_nat, range_list(zero)), e_c))


@fin_bigop_thy.proof(bigop_range_zero)
def _prove_bigop_range_zero(ctx: ProofContext) -> None:
    op0, e0, f0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.rewrite(ctx.thm(range_zero))
    ctx.exact(ctx.spec(ctx.thm(bigop_nil, sorts={A: Nat, B: C}), op0, e0, f0))


@fin_bigop_thy.theorem
def bigop_range_succ() -> Prop:
    return M_C.forall(
        ForAll(
            [f_nat, n],
            Eq(
                bigop[Nat, C](M_C.mul, M_C.one, f_nat, range_list(succ(n))),
                M_C.mul(bigop[Nat, C](M_C.mul, M_C.one, f_nat, range_list(n)), _app(f_nat, n)),
            ),
        )
    )


@fin_bigop_thy.proof(bigop_range_succ)
def _prove_bigop_range_succ(ctx: ProofContext) -> None:
    op0, e0 = ctx.intro(), ctx.intro()
    h_m = ctx.intro()
    f0, n0 = ctx.intro(), ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(range_succ), n0))
    b_app = ctx.mp(ctx.spec(ctx.thm(bigop_append, sorts={A: Nat, B: C}), op0, e0), h_m)
    b_sing = ctx.mp(ctx.spec(ctx.thm(bigop_singleton, sorts={A: Nat, B: C}), op0, e0), h_m)
    ctx.rewrite(ctx.spec(b_app, f0, range_list(n0), cons[Nat](n0, nil[Nat]())))
    ctx.rewrite(ctx.spec(b_sing, f0, n0))
    ctx.rfl()


@fin_bigop_thy.theorem
def bigop_range_succ_shift() -> Prop:
    return M_C.forall(
        ForAll(
            [f_nat, n],
            Eq(
                bigop[Nat, C](M_C.mul, M_C.one, f_nat, range_list(succ(n))),
                M_C.mul(
                    _app(f_nat, zero),
                    bigop[Nat, C](M_C.mul, M_C.one, Lam(k, _app(f_nat, succ(k))), range_list(n)),
                ),
            ),
        )
    )


@fin_bigop_thy.proof(bigop_range_succ_shift)
def _prove_bigop_range_succ_shift(ctx: ProofContext) -> None:
    op0, e0 = ctx.intro(), ctx.intro()
    h_m = ctx.intro()
    f0 = ctx.intro()
    m_c = Monoid(C, op0, e0)
    b_succ = ctx.mp(ctx.spec(ctx.thm(bigop_range_succ, sorts={C: C}), op0, e0), h_m)
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(ctx.spec(b_succ, f0, zero))
        ctx.rewrite(ctx.spec(ctx.thm(bigop_range_zero, sorts={C: C}), op0, e0, f0))
        ctx.rewrite(
            ctx.spec(ctx.thm(bigop_range_zero, sorts={C: C}), op0, e0, Lam(k, _app(f0, succ(k))))
        )
        from axiomweave.lib.algebra.group import mul_one, one_mul

        ctx.exact(
            ctx.trans(
                m_c.use(ctx, one_mul, h_m, _app(f0, zero)),
                ctx.symm(m_c.use(ctx, mul_one, h_m, _app(f0, zero))),
            )
        )
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(ctx.spec(b_succ, f0, succ(n0)))
        ctx.rewrite(ih)
        ctx.rewrite(ctx.spec(b_succ, Lam(k, _app(f0, succ(k))), n0))
        ctx.exact(
            m_c.use(
                ctx,
                mul_assoc,
                h_m,
                _app(f0, zero),
                bigop[Nat, C](op0, e0, Lam(k, _app(f0, succ(k))), range_list(n0)),
                _app(f0, succ(n0)),
            )
        )
