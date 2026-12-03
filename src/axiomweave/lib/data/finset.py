"""The standard theory `data.finset`: finite sets and cardinality (M14d, language-spec §26).

A finite set over `A` is represented as a set `S : A → Prop` (`hol.set.Set(A)`) witnessed
by a duplicate-free list (`nodup(xs)` and `∀a. mem(a, xs) ↔ S(a)`). Every theorem except
`subset_finite` is purely intuitionistic (no `classical.em`).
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
    Or,
    Prop,
    SortParam,
    Term,
    Theory,
    Truth,
    Var,
)
from axiomweave.core.expressions import Sort, _fresh_name
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.arithmetic.order import le, le_antisymm, le_trans, lt, lt_irrefl, order
from axiomweave.lib.arithmetic.peano import (
    Nat,
    add,
    add_succ,
    succ,
    succ_add,
    zero,
    zero_add,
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
    list_thy,
    map_cons,
    map_list,
    map_nil,
    mem,
    mem_append,
    mem_cons,
    mem_nil,
    nil,
)
from axiomweave.lib.hol.function import injective
from axiomweave.lib.hol.hol import iff_of_eq
from axiomweave.lib.hol.set import Set, empty, image, union
from axiomweave.lib.hol.set import mem as set_mem
from axiomweave.lib.logic.classical import P as EM_P
from axiomweave.lib.logic.classical import classical, em
from axiomweave.lib.numbers.quotient import chain

finset_thy = Theory("data.finset", imports=[list_thy, order, classical])

A, B = SortParam("A"), SortParam("B")

nodup = finset_thy.define_ind(
    "nodup",
    [List(A)],
    Prop,
    {
        "nil": lambda: Truth,
        "cons": lambda x, xs, ih: And(Not(mem[A](x, xs)), ih),
    },
    params=[A],
)

a, b, x, y = Var("a", A), Var("b", A), Var("x", A), Var("y", A)
xs, ys, zs = Var("xs", List(A)), Var("ys", List(A)), Var("zs", List(A))
l1, l2 = Var("l1", List(A)), Var("l2", List(A))
ys_b = Var("ys_b", List(B))
f = Var("f", Fun(A, B))
S, T = Var("S", Set(A)), Var("T", Set(A))
m, n = Var("m", Nat), Var("n", Nat)
p = Var("p", Prop)
ih_p = Var("ih", Prop)


# --- meta-level finite-set predicates ---------------------------------------------------


def _fresh(base: str, sort: Sort, *avoid: Term) -> Term:
    taken = {name for t in avoid for name in (t._names or ())}
    name = base if base not in taken else _fresh_name(base, taken)
    return Var(name, sort)


def _tag(base: str, elem: Sort) -> str:
    suffix = elem.short if elem.short.isidentifier() else ""
    return f"{base}_{suffix}" if suffix else base


def _elem_sort(s: Term) -> Sort:
    assert isinstance(s.sort, Fun)
    return s.sort.domain


def represents(items: Term, s: Term) -> Prop:
    """`items` is a duplicate-free list with the exact same elements as `s`."""
    elem = _elem_sort(s)
    v = _fresh(_tag("e", elem), elem, items, s)
    return And(nodup[elem](items), ForAll(v, Iff(mem[elem](v, items), set_mem(v, s))))


def has_card(s: Term, card: Term) -> Prop:
    """`s` is finite with cardinality `card`."""
    elem = _elem_sort(s)
    items = _fresh(_tag("ls", elem), List(elem), s, card)
    return Exists(items, And(represents(items, s), Eq(length[elem](items), card)))


def is_finite(s: Term) -> Prop:
    """`s` is represented by some duplicate-free list."""
    elem = _elem_sort(s)
    items = _fresh(_tag("ls", elem), List(elem), s)
    return Exists(items, represents(items, s))


# --- helpers ----------------------------------------------------------------------------


def _iff_of_eq(ctx: ProofContext, lhs: Prop, rhs: Prop, eq_fact: Fact) -> Fact:
    return ctx.mp(ctx.spec(ctx.thm(iff_of_eq), lhs, rhs), eq_fact)


def _mem_cons_iff(ctx: ProofContext, elem: Term, head: Term, tail: Term, sort: Sort = A) -> Fact:
    eq = ctx.spec(ctx.thm(mem_cons, sorts={A: sort}), elem, head, tail)
    return _iff_of_eq(
        ctx, mem[sort](elem, cons[sort](head, tail)), Or(Eq(elem, head), mem[sort](elem, tail)), eq
    )


def _mem_nil_iff(ctx: ProofContext, elem: Term, sort: Sort = A) -> Fact:
    eq = ctx.spec(ctx.thm(mem_nil, sorts={A: sort}), elem)
    return _iff_of_eq(ctx, mem[sort](elem, nil[sort]()), Falsehood, eq)


def _nodup_cons_iff(ctx: ProofContext, head: Term, tail: Term, sort: Sort = A) -> Fact:
    eq = ctx.spec(ctx.thm(nodup_cons, sorts={A: sort}), head, tail)
    return _iff_of_eq(
        ctx,
        nodup[sort](cons[sort](head, tail)),
        And(Not(mem[sort](head, tail)), nodup[sort](tail)),
        eq,
    )


def _truth_proof(ctx: ProofContext) -> Fact:
    """Derive Truth = ¬⊥ = ⊥ → ⊥."""
    h = ctx.have(Truth)
    with ctx.focus():
        f_bot = ctx.intro()
        ctx.exact(f_bot)
    return h


# --- nodup defining equations -----------------------------------------------------------


@finset_thy.theorem
def mem_map() -> Prop:
    b_val = Var("b_val", B)
    return ForAll(
        [f, xs, b_val],
        Iff(
            mem[B](b_val, map_list[A, B](f, xs)),
            Exists(a, And(mem[A](a, xs), Eq(f(a), b_val))),
        ),
    )


@finset_thy.proof(mem_map)
def _prove_mem_map(ctx: ProofContext) -> None:
    f0 = ctx.intro()
    ctx.induction()
    with ctx.focus():
        b0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(map_nil, sorts={A: A, B: B}), f0))
        mn_b = _mem_nil_iff(ctx, b0, sort=B)
        ctx.split()
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(ctx.absurd(ctx.mp(ctx.and_left(mn_b), h), ctx.goals[0].target))
        with ctx.focus():
            h = ctx.intro()
            a0, ha = ctx.obtain(h)
            mn_a = _mem_nil_iff(ctx, a0, sort=A)
            ctx.exact(ctx.absurd(ctx.mp(ctx.and_left(mn_a), ctx.and_left(ha)), ctx.goals[0].target))
    with ctx.focus():
        x0, xs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        b0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(map_cons, sorts={A: A, B: B}), f0, x0, xs0))
        mc_b = _mem_cons_iff(ctx, b0, f0(x0), map_list[A, B](f0, xs0), sort=B)
        ih_b = ctx.spec(ih, b0)
        ctx.split()
        with ctx.focus():
            h = ctx.intro()
            h1, h2 = ctx.cases(ctx.mp(ctx.and_left(mc_b), h))
            with ctx.focus():
                ctx.exists(x0)
                in_c = ctx.mp(
                    ctx.and_right(_mem_cons_iff(ctx, x0, x0, xs0)),
                    ctx.or_inl(ctx.refl(x0), mem[A](x0, xs0)),
                )
                ctx.exact(ctx.and_intro(in_c, ctx.symm(h1)))
            with ctx.focus():
                a0, ha = ctx.obtain(ctx.mp(ctx.and_left(ih_b), h2))
                ctx.exists(a0)
                in_c = ctx.mp(
                    ctx.and_right(_mem_cons_iff(ctx, a0, x0, xs0)),
                    ctx.or_inr(Eq(a0, x0), ctx.and_left(ha)),
                )
                ctx.exact(ctx.and_intro(in_c, ctx.and_right(ha)))
        with ctx.focus():
            h = ctx.intro()
            a0, ha = ctx.obtain(h)
            in_c, fa_eq = ctx.and_left(ha), ctx.and_right(ha)
            h1, h2 = ctx.cases(ctx.mp(ctx.and_left(_mem_cons_iff(ctx, a0, x0, xs0)), in_c))
            with ctx.focus():
                # a0 = x0 and f0(a0) = b0 → b0 = f0(x0)
                b_eq = chain(ctx, ctx.symm(fa_eq), ctx.congr(h1, (a, f0(a))))
                ctx.exact(
                    ctx.mp(
                        ctx.and_right(mc_b), ctx.or_inl(b_eq, mem[B](b0, map_list[A, B](f0, xs0)))
                    )
                )
            with ctx.focus():
                ex = ctx.have(Exists(a, And(mem[A](a, xs0), Eq(f0(a), b0))))
                with ctx.focus():
                    ctx.exists(a0)
                    ctx.exact(ctx.and_intro(h2, fa_eq))
                in_tail = ctx.mp(ctx.and_right(ih_b), ex)
                ctx.exact(ctx.mp(ctx.and_right(mc_b), ctx.or_inr(Eq(b0, f0(x0)), in_tail)))


@finset_thy.theorem
def nodup_nil() -> Prop:
    return Eq(nodup[A](nil[A]()), Truth)


@finset_thy.proof(nodup_nil)
def _prove_nodup_nil(ctx: ProofContext) -> None:
    ctx.rewrite(ctx.spec(ctx.thm(nodup, sorts={A: A}), nil[A]()))
    rec_nil = ctx.thm(List.rec_law("nil"), sorts={"A": A, "R": Prop})
    ctx.exact(ctx.spec(rec_nil, Truth, Lam([x, xs, ih_p], And(Not(mem[A](x, xs)), ih_p))))


@finset_thy.theorem
def nodup_cons() -> Prop:
    return ForAll([x, xs], Eq(nodup[A](cons[A](x, xs)), And(Not(mem[A](x, xs)), nodup[A](xs))))


@finset_thy.proof(nodup_cons)
def _prove_nodup_cons(ctx: ProofContext) -> None:
    x0, xs0 = ctx.intro(), ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(nodup, sorts={A: A}), cons[A](x0, xs0)))
    ctx.rewrite(ctx.spec(ctx.thm(nodup, sorts={A: A}), xs0))
    rec_cons = ctx.thm(List.rec_law("cons"), sorts={"A": A, "R": Prop})
    ctx.exact(ctx.spec(rec_cons, Truth, Lam([x, xs, ih_p], And(Not(mem[A](x, xs)), ih_p)), x0, xs0))


# --- list splitting, nodup preservation, and length bound -------------------------------


@finset_thy.theorem
def mem_split() -> Prop:
    return ForAll(
        [xs, x],
        mem[A](x, xs) >> Exists([l1, l2], Eq(xs, append[A](l1, cons[A](x, l2)))),
    )


@finset_thy.proof(mem_split)
def _prove_mem_split(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        x0 = ctx.intro()
        h = ctx.intro()
        bot = ctx.mp(ctx.and_left(_mem_nil_iff(ctx, x0)), h)
        ctx.exact(ctx.absurd(bot, ctx.goals[0].target))
    with ctx.focus():
        y0, ys0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        x0 = ctx.intro()
        h = ctx.intro()
        disj = ctx.mp(ctx.and_left(_mem_cons_iff(ctx, x0, y0, ys0)), h)
        h_eq, h_tail = ctx.cases(disj)
        with ctx.focus():
            ctx.exists(nil[A]())
            ctx.exists(ys0)
            ctx.rewrite(ctx.spec(ctx.thm(append_nil_left, sorts={A: A}), cons[A](x0, ys0)))
            ctx.rewrite(h_eq)
            ctx.rfl()
        with ctx.focus():
            r1, h1 = ctx.obtain(ctx.mp(ctx.spec(ih, x0), h_tail))
            r2, h2 = ctx.obtain(h1)
            ctx.exists(cons[A](y0, r1))
            ctx.exists(r2)
            ctx.rewrite(ctx.spec(ctx.thm(append_cons, sorts={A: A}), y0, r1, cons[A](x0, r2)))
            ctx.rewrite(h2)
            ctx.rfl()


@finset_thy.theorem
def nodup_append() -> Prop:
    return ForAll(
        [xs, ys],
        nodup[A](xs)
        >> (
            nodup[A](ys)
            >> (ForAll(a, mem[A](a, xs) >> Not(mem[A](a, ys))) >> nodup[A](append[A](xs, ys)))
        ),
    )


@finset_thy.proof(nodup_append)
def _prove_nodup_append(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ys0 = ctx.intro()
        _ = ctx.intro()
        h_ys = ctx.intro()
        _ = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(append_nil_left, sorts={A: A}), ys0))
        ctx.exact(h_ys)
    with ctx.focus():
        x0, xs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        ys0 = ctx.intro()
        h_c = ctx.intro()
        h_ys = ctx.intro()
        h_disj = ctx.intro()
        pair = ctx.mp(ctx.and_left(_nodup_cons_iff(ctx, x0, xs0)), h_c)
        not_in_xs = ctx.and_left(pair)
        nd_xs = ctx.and_right(pair)
        ctx.rewrite(ctx.spec(ctx.thm(append_cons, sorts={A: A}), x0, xs0, ys0))
        nc_iff = _nodup_cons_iff(ctx, x0, append[A](xs0, ys0))
        # ¬mem(x0, append(xs0, ys0))
        not_in_app = ctx.have(Not(mem[A](x0, append[A](xs0, ys0))))
        with ctx.focus():
            h_in = ctx.intro()
            app_iff = ctx.spec(ctx.thm(mem_append, sorts={A: A}), xs0, ys0, x0)
            h_or = ctx.mp(ctx.and_left(app_iff), h_in)
            h1, h2 = ctx.cases(h_or)
            with ctx.focus():
                ctx.exact(ctx.mp(not_in_xs, h1))
            with ctx.focus():
                in_c = ctx.mp(
                    ctx.and_right(_mem_cons_iff(ctx, x0, x0, xs0)),
                    ctx.or_inl(ctx.refl(x0), mem[A](x0, xs0)),
                )
                not_in_ys = ctx.mp(ctx.spec(h_disj, x0), in_c)
                ctx.exact(ctx.mp(not_in_ys, h2))
        # ∀a. mem(a, xs0) → ¬mem(a, ys0)
        h_disj_tail = ctx.have(ForAll(a, mem[A](a, xs0) >> Not(mem[A](a, ys0))))
        with ctx.focus():
            a0 = ctx.intro()
            ha = ctx.intro()
            in_c = ctx.mp(
                ctx.and_right(_mem_cons_iff(ctx, a0, x0, xs0)), ctx.or_inr(Eq(a0, x0), ha)
            )
            ctx.exact(ctx.mp(ctx.spec(h_disj, a0), in_c))
        nd_tail = ctx.mp(ctx.mp(ctx.mp(ctx.spec(ih, ys0), nd_xs), h_ys), h_disj_tail)
        ctx.exact(ctx.mp(ctx.and_right(nc_iff), ctx.and_intro(not_in_app, nd_tail)))


@finset_thy.theorem
def nodup_map_inj() -> Prop:
    return ForAll(
        [f, xs],
        injective(f) >> (nodup[A](xs) >> nodup[B](map_list[A, B](f, xs))),
    )


@finset_thy.proof(nodup_map_inj)
def _prove_nodup_map_inj(ctx: ProofContext) -> None:
    f0 = ctx.intro()
    ctx.induction()
    with ctx.focus():
        _ = ctx.intro()
        _ = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(map_nil, sorts={A: A, B: B}), f0))
        eq_nil = ctx.thm(nodup_nil, sorts={A: B})
        ctx.exact(
            ctx.mp(
                ctx.and_right(_iff_of_eq(ctx, nodup[B](nil[B]()), Truth, eq_nil)), _truth_proof(ctx)
            )
        )
    with ctx.focus():
        x0, xs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        h_inj = ctx.intro()
        h_nd = ctx.intro()
        pair = ctx.mp(ctx.and_left(_nodup_cons_iff(ctx, x0, xs0)), h_nd)
        not_in_xs = ctx.and_left(pair)
        nd_xs = ctx.and_right(pair)
        ctx.rewrite(ctx.spec(ctx.thm(map_cons, sorts={A: A, B: B}), f0, x0, xs0))
        nc_b = _nodup_cons_iff(ctx, f0(x0), map_list[A, B](f0, xs0), sort=B)
        not_in_map = ctx.have(Not(mem[B](f0(x0), map_list[A, B](f0, xs0))))
        with ctx.focus():
            h_in = ctx.intro()
            mm = ctx.spec(ctx.thm(mem_map, sorts={A: A, B: B}), f0, xs0, f0(x0))
            a0, ha = ctx.obtain(ctx.mp(ctx.and_left(mm), h_in))
            a0_in_xs = ctx.and_left(ha)
            fa0_eq = ctx.and_right(ha)  # f0(a0) = f0(x0)
            a0_eq_x0 = ctx.mp(ctx.spec(h_inj, a0, x0), fa0_eq)
            x0_in_xs = ctx.subst(a0_eq_x0, a0_in_xs, (a, mem[A](a, xs0)))
            ctx.exact(ctx.mp(not_in_xs, x0_in_xs))
        nd_map = ctx.mp(ctx.mp(ih, h_inj), nd_xs)
        ctx.exact(ctx.mp(ctx.and_right(nc_b), ctx.and_intro(not_in_map, nd_map)))


@finset_thy.theorem
def nodup_length_le() -> Prop:
    return ForAll(
        [xs, ys],
        nodup[A](xs)
        >> (ForAll(a, mem[A](a, xs) >> mem[A](a, ys)) >> le(length[A](xs), length[A](ys))),
    )


@finset_thy.proof(nodup_length_le)
def _prove_nodup_length_le(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ys0 = ctx.intro()
        _ = ctx.intro()
        _ = ctx.intro()
        ctx.rewrite(ctx.thm(length_nil, sorts={A: A}))
        ctx.exists(length[A](ys0))
        ctx.exact(ctx.spec(ctx.thm(zero_add), length[A](ys0)))
    with ctx.focus():
        x0, xs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        ys0 = ctx.intro()
        h_nd = ctx.intro()
        h_sub = ctx.intro()
        pair = ctx.mp(ctx.and_left(_nodup_cons_iff(ctx, x0, xs0)), h_nd)
        not_in_xs = ctx.and_left(pair)
        nd_xs = ctx.and_right(pair)
        # x0 ∈ ys0 → ys0 = append(r1, cons(x0, r2))
        x0_in_c = ctx.mp(
            ctx.and_right(_mem_cons_iff(ctx, x0, x0, xs0)),
            ctx.or_inl(ctx.refl(x0), mem[A](x0, xs0)),
        )
        x0_in_ys = ctx.mp(ctx.spec(h_sub, x0), x0_in_c)
        r1, hr1 = ctx.obtain(ctx.mp(ctx.spec(ctx.thm(mem_split, sorts={A: A}), ys0, x0), x0_in_ys))
        r2, h_ys_eq = ctx.obtain(hr1)
        ys_prime = append[A](r1, r2)
        # ∀a. mem(a, xs0) → mem(a, append(r1, r2))
        h_sub_prime = ctx.have(ForAll(a, mem[A](a, xs0) >> mem[A](a, ys_prime)))
        with ctx.focus():
            a0 = ctx.intro()
            ha = ctx.intro()
            in_c = ctx.mp(
                ctx.and_right(_mem_cons_iff(ctx, a0, x0, xs0)), ctx.or_inr(Eq(a0, x0), ha)
            )
            in_ys = ctx.mp(ctx.spec(h_sub, a0), in_c)
            in_split = ctx.subst(h_ys_eq, in_ys, (zs, mem[A](a0, zs)))
            app1 = ctx.spec(ctx.thm(mem_append, sorts={A: A}), r1, cons[A](x0, r2), a0)
            app2 = ctx.spec(ctx.thm(mem_append, sorts={A: A}), r1, r2, a0)
            h_or1 = ctx.mp(ctx.and_left(app1), in_split)
            h_l1, h_xr2 = ctx.cases(h_or1)
            with ctx.focus():
                ctx.exact(ctx.mp(ctx.and_right(app2), ctx.or_inl(h_l1, mem[A](a0, r2))))
            with ctx.focus():
                h_or2 = ctx.mp(ctx.and_left(_mem_cons_iff(ctx, a0, x0, r2)), h_xr2)
                h_ax, h_l2 = ctx.cases(h_or2)
                with ctx.focus():
                    x0_in_xs = ctx.subst(h_ax, ha, (b, mem[A](b, xs0)))
                    ctx.exact(ctx.absurd(ctx.mp(not_in_xs, x0_in_xs), mem[A](a0, ys_prime)))
                with ctx.focus():
                    ctx.exact(ctx.mp(ctx.and_right(app2), ctx.or_inr(mem[A](a0, r1), h_l2)))
        # IH gives le(length(xs0), length(ys_prime))
        le_tail = ctx.mp(ctx.mp(ctx.spec(ih, ys_prime), nd_xs), h_sub_prime)
        k0, hk = ctx.obtain(le_tail)  # length(xs0) + k0 = length(append(r1, r2))
        # length(ys0) = S(length(append(r1, r2)))
        len_ys_eq = chain(
            ctx,
            ctx.congr(h_ys_eq, (zs, length[A](zs))),
            ctx.spec(ctx.thm(length_append, sorts={A: A}), r1, cons[A](x0, r2)),
            ctx.congr(
                ctx.spec(ctx.thm(length_cons, sorts={A: A}), x0, r2), (m, add(length[A](r1), m))
            ),
            ctx.spec(ctx.thm(add_succ), length[A](r1), length[A](r2)),
            ctx.congr(
                ctx.symm(ctx.spec(ctx.thm(length_append, sorts={A: A}), r1, r2)), (m, succ(m))
            ),
        )
        ctx.rewrite(ctx.spec(ctx.thm(length_cons, sorts={A: A}), x0, xs0))
        ctx.rewrite(len_ys_eq)
        ctx.exists(k0)
        ctx.rewrite(ctx.spec(ctx.thm(succ_add), length[A](xs0), k0))
        ctx.rewrite(hk)
        ctx.rfl()


# --- cardinality theorems ---------------------------------------------------------------


@finset_thy.theorem
def has_card_unique() -> Prop:
    return ForAll([S, m, n], has_card(S, m) >> (has_card(S, n) >> Eq(m, n)))


@finset_thy.proof(has_card_unique)
def _prove_has_card_unique(ctx: ProofContext) -> None:
    _s0, _m0, _n0 = ctx.intro(), ctx.intro(), ctx.intro()
    hm, hn = ctx.intro(), ctx.intro()
    l_m, hlm = ctx.obtain(hm)
    l_n, hln = ctx.obtain(hn)
    rep_m, len_m = ctx.and_left(hlm), ctx.and_right(hlm)
    rep_n, len_n = ctx.and_left(hln), ctx.and_right(hln)
    nd_m, iff_m = ctx.and_left(rep_m), ctx.and_right(rep_m)
    nd_n, iff_n = ctx.and_left(rep_n), ctx.and_right(rep_n)
    sub_mn = ctx.have(ForAll(a, mem[A](a, l_m) >> mem[A](a, l_n)))
    with ctx.focus():
        a0 = ctx.intro()
        ha = ctx.intro()
        ctx.exact(
            ctx.mp(
                ctx.and_right(ctx.spec(iff_n, a0)), ctx.mp(ctx.and_left(ctx.spec(iff_m, a0)), ha)
            )
        )
    sub_nm = ctx.have(ForAll(a, mem[A](a, l_n) >> mem[A](a, l_m)))
    with ctx.focus():
        a0 = ctx.intro()
        ha = ctx.intro()
        ctx.exact(
            ctx.mp(
                ctx.and_right(ctx.spec(iff_m, a0)), ctx.mp(ctx.and_left(ctx.spec(iff_n, a0)), ha)
            )
        )
    le_mn = ctx.mp(ctx.mp(ctx.spec(ctx.thm(nodup_length_le, sorts={A: A}), l_m, l_n), nd_m), sub_mn)
    le_nm = ctx.mp(ctx.mp(ctx.spec(ctx.thm(nodup_length_le, sorts={A: A}), l_n, l_m), nd_n), sub_nm)
    len_eq = ctx.mp(
        ctx.mp(ctx.spec(ctx.thm(le_antisymm), length[A](l_m), length[A](l_n)), le_mn),
        le_nm,
    )
    ctx.exact(chain(ctx, ctx.symm(len_m), len_eq, len_n))


@finset_thy.theorem
def has_card_empty() -> Prop:
    return has_card(empty(A), zero)


@finset_thy.proof(has_card_empty)
def _prove_has_card_empty(ctx: ProofContext) -> None:
    ctx.exists(nil[A]())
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
            a0 = ctx.intro()
            ctx.exact(_mem_nil_iff(ctx, a0))
    with ctx.focus():
        ctx.exact(ctx.thm(length_nil, sorts={A: A}))


@finset_thy.theorem
def has_card_singleton() -> Prop:
    return ForAll(a, has_card(Lam(x, Eq(x, a)), succ(zero)))


@finset_thy.proof(has_card_singleton)
def _prove_has_card_singleton(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    one_list = cons[A](a0, nil[A]())
    ctx.exists(one_list)
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            nc = _nodup_cons_iff(ctx, a0, nil[A]())
            not_nil = ctx.and_left(_mem_nil_iff(ctx, a0))
            eq_nil = ctx.thm(nodup_nil, sorts={A: A})
            nd_nil = ctx.mp(
                ctx.and_right(_iff_of_eq(ctx, nodup[A](nil[A]()), Truth, eq_nil)), _truth_proof(ctx)
            )
            ctx.exact(ctx.mp(ctx.and_right(nc), ctx.and_intro(not_nil, nd_nil)))
        with ctx.focus():
            x0 = ctx.intro()
            mc = _mem_cons_iff(ctx, x0, a0, nil[A]())
            mn = _mem_nil_iff(ctx, x0)
            ctx.split()
            with ctx.focus():
                h = ctx.intro()
                h1, h2 = ctx.cases(ctx.mp(ctx.and_left(mc), h))
                with ctx.focus():
                    ctx.exact(h1)
                with ctx.focus():
                    ctx.exact(ctx.absurd(ctx.mp(ctx.and_left(mn), h2), Eq(x0, a0)))
            with ctx.focus():
                h = ctx.intro()
                ctx.exact(ctx.mp(ctx.and_right(mc), ctx.or_inl(h, mem[A](x0, nil[A]()))))
    with ctx.focus():
        ctx.rewrite(ctx.spec(ctx.thm(length_cons, sorts={A: A}), a0, nil[A]()))
        ctx.rewrite(ctx.thm(length_nil, sorts={A: A}))
        ctx.rfl()


@finset_thy.theorem
def has_card_insert() -> Prop:
    return ForAll(
        [S, a, n],
        has_card(S, n)
        >> (Not(set_mem(a, S)) >> has_card(Lam(x, Or(Eq(x, a), set_mem(x, S))), succ(n))),
    )


@finset_thy.proof(has_card_insert)
def _prove_has_card_insert(ctx: ProofContext) -> None:
    _s0, a0, _n0 = ctx.intro(), ctx.intro(), ctx.intro()
    hc, h_not = ctx.intro(), ctx.intro()
    ls, hls = ctx.obtain(hc)
    rep, len_eq = ctx.and_left(hls), ctx.and_right(hls)
    nd_ls, iff_ls = ctx.and_left(rep), ctx.and_right(rep)
    ctx.exists(cons[A](a0, ls))
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            nc = _nodup_cons_iff(ctx, a0, ls)
            not_in_ls = ctx.have(Not(mem[A](a0, ls)))
            with ctx.focus():
                h_in = ctx.intro()
                ctx.exact(ctx.mp(h_not, ctx.mp(ctx.and_left(ctx.spec(iff_ls, a0)), h_in)))
            ctx.exact(ctx.mp(ctx.and_right(nc), ctx.and_intro(not_in_ls, nd_ls)))
        with ctx.focus():
            x0 = ctx.intro()
            mc = _mem_cons_iff(ctx, x0, a0, ls)
            ix = ctx.spec(iff_ls, x0)
            ctx.split()
            with ctx.focus():
                h = ctx.intro()
                h1, h2 = ctx.cases(ctx.mp(ctx.and_left(mc), h))
                with ctx.focus():
                    ctx.left()
                    ctx.exact(h1)
                with ctx.focus():
                    ctx.right()
                    ctx.exact(ctx.mp(ctx.and_left(ix), h2))
            with ctx.focus():
                h = ctx.intro()
                h1, h2 = ctx.cases(h)
                with ctx.focus():
                    ctx.exact(ctx.mp(ctx.and_right(mc), ctx.or_inl(h1, mem[A](x0, ls))))
                with ctx.focus():
                    ctx.exact(
                        ctx.mp(
                            ctx.and_right(mc), ctx.or_inr(Eq(x0, a0), ctx.mp(ctx.and_right(ix), h2))
                        )
                    )
    with ctx.focus():
        ctx.rewrite(ctx.spec(ctx.thm(length_cons, sorts={A: A}), a0, ls))
        ctx.rewrite(len_eq)
        ctx.rfl()


@finset_thy.theorem
def has_card_disjoint_union() -> Prop:
    return ForAll(
        [S, T, m, n],
        has_card(S, m)
        >> (
            has_card(T, n)
            >> (ForAll(a, set_mem(a, S) >> Not(set_mem(a, T))) >> has_card(union(S, T), add(m, n)))
        ),
    )


@finset_thy.proof(has_card_disjoint_union)
def _prove_has_card_disjoint_union(ctx: ProofContext) -> None:
    _s0, _t0, _m0, _n0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    hm, hn, h_disj = ctx.intro(), ctx.intro(), ctx.intro()
    ls, hls = ctx.obtain(hm)
    lt_, hlt = ctx.obtain(hn)
    rep_s, len_s = ctx.and_left(hls), ctx.and_right(hls)
    rep_t, len_t = ctx.and_left(hlt), ctx.and_right(hlt)
    nd_s, iff_s = ctx.and_left(rep_s), ctx.and_right(rep_s)
    nd_t, iff_t = ctx.and_left(rep_t), ctx.and_right(rep_t)
    ctx.exists(append[A](ls, lt_))
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            list_disj = ctx.have(ForAll(a, mem[A](a, ls) >> Not(mem[A](a, lt_))))
            with ctx.focus():
                a0 = ctx.intro()
                ha = ctx.intro()
                not_t = ctx.mp(ctx.spec(h_disj, a0), ctx.mp(ctx.and_left(ctx.spec(iff_s, a0)), ha))
                hb = ctx.intro()
                ctx.exact(ctx.mp(not_t, ctx.mp(ctx.and_left(ctx.spec(iff_t, a0)), hb)))
            ctx.exact(
                ctx.mp(
                    ctx.mp(
                        ctx.mp(ctx.spec(ctx.thm(nodup_append, sorts={A: A}), ls, lt_), nd_s),
                        nd_t,
                    ),
                    list_disj,
                )
            )
        with ctx.focus():
            a0 = ctx.intro()
            app_iff = ctx.spec(ctx.thm(mem_append, sorts={A: A}), ls, lt_, a0)
            is_a, it_a = ctx.spec(iff_s, a0), ctx.spec(iff_t, a0)
            ctx.split()
            with ctx.focus():
                h = ctx.intro()
                h1, h2 = ctx.cases(ctx.mp(ctx.and_left(app_iff), h))
                with ctx.focus():
                    ctx.left()
                    ctx.exact(ctx.mp(ctx.and_left(is_a), h1))
                with ctx.focus():
                    ctx.right()
                    ctx.exact(ctx.mp(ctx.and_left(it_a), h2))
            with ctx.focus():
                h = ctx.intro()
                h1, h2 = ctx.cases(h)
                with ctx.focus():
                    ctx.exact(
                        ctx.mp(
                            ctx.and_right(app_iff),
                            ctx.or_inl(ctx.mp(ctx.and_right(is_a), h1), mem[A](a0, lt_)),
                        )
                    )
                with ctx.focus():
                    ctx.exact(
                        ctx.mp(
                            ctx.and_right(app_iff),
                            ctx.or_inr(mem[A](a0, ls), ctx.mp(ctx.and_right(it_a), h2)),
                        )
                    )
    with ctx.focus():
        ctx.rewrite(ctx.spec(ctx.thm(length_append, sorts={A: A}), ls, lt_))
        ctx.rewrite(len_s)
        ctx.rewrite(len_t)
        ctx.rfl()


@finset_thy.theorem
def has_card_image_inj() -> Prop:
    return ForAll(
        [f, S, n],
        injective(f) >> (has_card(S, n) >> has_card(image(f, S), n)),
    )


@finset_thy.proof(has_card_image_inj)
def _prove_has_card_image_inj(ctx: ProofContext) -> None:
    f0, _s0, _n0 = ctx.intro(), ctx.intro(), ctx.intro()
    h_inj, hc = ctx.intro(), ctx.intro()
    ls, hls = ctx.obtain(hc)
    rep, len_eq = ctx.and_left(hls), ctx.and_right(hls)
    nd_ls, iff_ls = ctx.and_left(rep), ctx.and_right(rep)
    ctx.exists(map_list[A, B](f0, ls))
    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.exact(
                ctx.mp(
                    ctx.mp(ctx.spec(ctx.thm(nodup_map_inj, sorts={A: A, B: B}), f0, ls), h_inj),
                    nd_ls,
                )
            )
        with ctx.focus():
            b0 = ctx.intro()
            mm = ctx.spec(ctx.thm(mem_map, sorts={A: A, B: B}), f0, ls, b0)
            ctx.split()
            with ctx.focus():
                h = ctx.intro()
                a0, ha = ctx.obtain(ctx.mp(ctx.and_left(mm), h))
                ctx.exists(a0)
                ctx.exact(
                    ctx.and_intro(
                        ctx.mp(ctx.and_left(ctx.spec(iff_ls, a0)), ctx.and_left(ha)),
                        ctx.and_right(ha),
                    )
                )
            with ctx.focus():
                h = ctx.intro()
                a0, ha = ctx.obtain(h)
                in_ls = ctx.mp(ctx.and_right(ctx.spec(iff_ls, a0)), ctx.and_left(ha))
                ex = ctx.have(Exists(a, And(mem[A](a, ls), Eq(f0(a), b0))))
                with ctx.focus():
                    ctx.exists(a0)
                    ctx.exact(ctx.and_intro(in_ls, ctx.and_right(ha)))
                ctx.exact(ctx.mp(ctx.and_right(mm), ex))
    with ctx.focus():
        ctx.rewrite(ctx.spec(ctx.thm(length_map, sorts={A: A, B: B}), ls, f0))
        ctx.exact(len_eq)


@finset_thy.theorem
def pigeonhole() -> Prop:
    return ForAll(
        [f, xs, ys_b],
        nodup[A](xs)
        >> (
            lt(length[B](ys_b), length[A](xs))
            >> (ForAll(a, mem[A](a, xs) >> mem[B](f(a), ys_b)) >> Not(injective(f)))
        ),
    )


@finset_thy.proof(pigeonhole)
def _prove_pigeonhole(ctx: ProofContext) -> None:
    f0, xs0, ys0 = ctx.intro(), ctx.intro(), ctx.intro()
    h_nd, h_lt, h_maps = ctx.intro(), ctx.intro(), ctx.intro()
    h_inj = ctx.intro()
    nd_img = ctx.mp(
        ctx.mp(ctx.spec(ctx.thm(nodup_map_inj, sorts={A: A, B: B}), f0, xs0), h_inj),
        h_nd,
    )
    sub_img = ctx.have(
        ForAll(
            Var("b_", B), mem[B](Var("b_", B), map_list[A, B](f0, xs0)) >> mem[B](Var("b_", B), ys0)
        )
    )
    with ctx.focus():
        b0 = ctx.intro()
        hb = ctx.intro()
        mm = ctx.spec(ctx.thm(mem_map, sorts={A: A, B: B}), f0, xs0, b0)
        a0, ha = ctx.obtain(ctx.mp(ctx.and_left(mm), hb))
        fa_in_ys = ctx.mp(ctx.spec(h_maps, a0), ctx.and_left(ha))
        ctx.exact(ctx.subst(ctx.and_right(ha), fa_in_ys, (Var("b_", B), mem[B](Var("b_", B), ys0))))
    le_map = ctx.mp(
        ctx.mp(
            ctx.spec(ctx.thm(nodup_length_le, sorts={A: B}), map_list[A, B](f0, xs0), ys0), nd_img
        ),
        sub_img,
    )
    len_eq = ctx.spec(ctx.thm(length_map, sorts={A: A, B: B}), xs0, f0)
    le_xs_ys = ctx.subst(len_eq, le_map, (m, le(m, length[B](ys0))))
    lt_self = ctx.mp(
        ctx.mp(
            ctx.spec(ctx.thm(le_trans), succ(length[B](ys0)), length[A](xs0), length[B](ys0)), h_lt
        ),
        le_xs_ys,
    )
    ctx.exact(ctx.mp(ctx.spec(ctx.thm(lt_irrefl), length[B](ys0)), lt_self))


# --- subset of a finite set is finite (uses classical.em) -------------------------------


@finset_thy.theorem
def list_filter_exists() -> Prop:
    return ForAll(
        [T, xs],
        nodup[A](xs)
        >> Exists(
            ys,
            And(
                nodup[A](ys),
                ForAll(a, Iff(mem[A](a, ys), And(mem[A](a, xs), set_mem(a, T)))),
            ),
        ),
    )


@finset_thy.proof(list_filter_exists)
def _prove_list_filter_exists(ctx: ProofContext) -> None:
    t0 = ctx.intro()
    ctx.induction()
    with ctx.focus():
        _ = ctx.intro()
        ctx.exists(nil[A]())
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
            a0 = ctx.intro()
            mn = _mem_nil_iff(ctx, a0)
            ctx.split()
            with ctx.focus():
                h = ctx.intro()
                ctx.exact(
                    ctx.absurd(
                        ctx.mp(ctx.and_left(mn), h), And(mem[A](a0, nil[A]()), set_mem(a0, t0))
                    )
                )
            with ctx.focus():
                h = ctx.intro()
                ctx.exact(ctx.and_left(h))
    with ctx.focus():
        x0, xs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        h_nd = ctx.intro()
        pair = ctx.mp(ctx.and_left(_nodup_cons_iff(ctx, x0, xs0)), h_nd)
        not_in_xs, nd_xs = ctx.and_left(pair), ctx.and_right(pair)
        ys0, hys = ctx.obtain(ctx.mp(ih, nd_xs))
        nd_ys, iff_ys = ctx.and_left(hys), ctx.and_right(hys)
        h_in_t, h_not_t = ctx.cases(ctx.thm(em, {EM_P: set_mem(x0, t0)}))
        with ctx.focus():  # x0 ∈ T → cons(x0, ys0)
            ctx.exists(cons[A](x0, ys0))
            ctx.split()
            with ctx.focus():
                nc = _nodup_cons_iff(ctx, x0, ys0)
                not_in_ys = ctx.have(Not(mem[A](x0, ys0)))
                with ctx.focus():
                    h_in = ctx.intro()
                    ctx.exact(
                        ctx.mp(
                            not_in_xs,
                            ctx.and_left(ctx.mp(ctx.and_left(ctx.spec(iff_ys, x0)), h_in)),
                        )
                    )
                ctx.exact(ctx.mp(ctx.and_right(nc), ctx.and_intro(not_in_ys, nd_ys)))
            with ctx.focus():
                a0 = ctx.intro()
                mc_y = _mem_cons_iff(ctx, a0, x0, ys0)
                mc_x = _mem_cons_iff(ctx, a0, x0, xs0)
                iy = ctx.spec(iff_ys, a0)
                ctx.split()
                with ctx.focus():
                    h = ctx.intro()
                    h1, h2 = ctx.cases(ctx.mp(ctx.and_left(mc_y), h))
                    with ctx.focus():
                        in_cx = ctx.mp(ctx.and_right(mc_x), ctx.or_inl(h1, mem[A](a0, xs0)))
                        a0_in_t = ctx.subst(ctx.symm(h1), h_in_t, (b, set_mem(b, t0)))
                        ctx.exact(ctx.and_intro(in_cx, a0_in_t))
                    with ctx.focus():
                        p_a = ctx.mp(ctx.and_left(iy), h2)
                        in_cx = ctx.mp(
                            ctx.and_right(mc_x), ctx.or_inr(Eq(a0, x0), ctx.and_left(p_a))
                        )
                        ctx.exact(ctx.and_intro(in_cx, ctx.and_right(p_a)))
                with ctx.focus():
                    h = ctx.intro()
                    h_cx, h_at = ctx.and_left(h), ctx.and_right(h)
                    h1, h2 = ctx.cases(ctx.mp(ctx.and_left(mc_x), h_cx))
                    with ctx.focus():
                        ctx.exact(ctx.mp(ctx.and_right(mc_y), ctx.or_inl(h1, mem[A](a0, ys0))))
                    with ctx.focus():
                        in_y = ctx.mp(ctx.and_right(iy), ctx.and_intro(h2, h_at))
                        ctx.exact(ctx.mp(ctx.and_right(mc_y), ctx.or_inr(Eq(a0, x0), in_y)))
        with ctx.focus():  # x0 ∉ T → ys0
            ctx.exists(ys0)
            ctx.split()
            with ctx.focus():
                ctx.exact(nd_ys)
            with ctx.focus():
                a0 = ctx.intro()
                mc_x = _mem_cons_iff(ctx, a0, x0, xs0)
                iy = ctx.spec(iff_ys, a0)
                ctx.split()
                with ctx.focus():
                    h = ctx.intro()
                    p_a = ctx.mp(ctx.and_left(iy), h)
                    in_cx = ctx.mp(ctx.and_right(mc_x), ctx.or_inr(Eq(a0, x0), ctx.and_left(p_a)))
                    ctx.exact(ctx.and_intro(in_cx, ctx.and_right(p_a)))
                with ctx.focus():
                    h = ctx.intro()
                    h_cx, h_at = ctx.and_left(h), ctx.and_right(h)
                    h1, h2 = ctx.cases(ctx.mp(ctx.and_left(mc_x), h_cx))
                    with ctx.focus():
                        x0_in_t = ctx.subst(h1, h_at, (b, set_mem(b, t0)))
                        ctx.exact(ctx.absurd(ctx.mp(h_not_t, x0_in_t), mem[A](a0, ys0)))
                    with ctx.focus():
                        ctx.exact(ctx.mp(ctx.and_right(iy), ctx.and_intro(h2, h_at)))


@finset_thy.theorem
def subset_finite() -> Prop:
    return ForAll(
        [S, T],
        is_finite(S) >> (ForAll(a, set_mem(a, T) >> set_mem(a, S)) >> is_finite(T)),
    )


@finset_thy.proof(subset_finite)
def _prove_subset_finite(ctx: ProofContext) -> None:
    _s0, t0 = ctx.intro(), ctx.intro()
    h_fin, h_sub = ctx.intro(), ctx.intro()
    ls, hls = ctx.obtain(h_fin)
    nd_ls, iff_ls = ctx.and_left(hls), ctx.and_right(hls)
    ys0, hys = ctx.obtain(
        ctx.mp(ctx.spec(ctx.thm(list_filter_exists, sorts={A: A}), t0, ls), nd_ls)
    )
    nd_ys, iff_ys = ctx.and_left(hys), ctx.and_right(hys)
    ctx.exists(ys0)
    ctx.split()
    with ctx.focus():
        ctx.exact(nd_ys)
    with ctx.focus():
        a0 = ctx.intro()
        iy = ctx.spec(iff_ys, a0)
        is_a = ctx.spec(iff_ls, a0)
        ctx.split()
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(ctx.and_right(ctx.mp(ctx.and_left(iy), h)))
        with ctx.focus():
            h = ctx.intro()
            in_s = ctx.mp(ctx.spec(h_sub, a0), h)
            in_ls = ctx.mp(ctx.and_right(is_a), in_s)
            ctx.exact(ctx.mp(ctx.and_right(iy), ctx.and_intro(in_ls, h)))
