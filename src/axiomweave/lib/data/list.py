"""The standard theory `data.list`: finite polymorphic lists (M14c, logic-spec §20)."""

from axiomweave import (
    And,
    Eq,
    Falsehood,
    ForAll,
    Fun,
    Iff,
    Lam,
    Ne,
    Or,
    Prop,
    SortParam,
    Theory,
    Var,
)
from axiomweave.language.proof import ProofContext
from axiomweave.lib.arithmetic.peano import (
    Nat,
    add,
    add_comm,
    add_succ,
    add_zero,
    arith,
    succ,
    zero,
    zero_add,
)
from axiomweave.lib.hol.choice import choice
from axiomweave.lib.hol.hol import hol, iff_of_eq

list_thy = Theory("data.list", imports=[arith, hol, choice])

A, B, C = SortParam("A"), SortParam("B"), SortParam("C")

List = list_thy.inductive("List", [A], lambda Self: [("nil", ()), ("cons", (A, Self))])
nil = List.nil
cons = List.cons

append = list_thy.define_ind(
    "append",
    [List(A), List(A)],
    List(A),
    {"nil": lambda ys: ys, "cons": lambda ys, x, xs, ih: cons[A](x, ih)},
    on=0,
    params=[A],
)

length = list_thy.define_ind(
    "length",
    [List(A)],
    Nat,
    {"nil": lambda: zero, "cons": lambda x, xs, ih: succ(ih)},
    params=[A],
)

map_list = list_thy.define_ind(
    "map",
    [Fun(A, B), List(A)],
    List(B),
    {"nil": lambda f: nil[B](), "cons": lambda f, x, xs, ih: cons[B](f(x), ih)},
    params=[A, B],
)

foldr = list_thy.define_ind(
    "foldr",
    [Fun(A, B, B), B, List(A)],
    B,
    {"nil": lambda f, z: z, "cons": lambda f, z, x, xs, ih: f(x, ih)},
    params=[A, B],
)

reverse = list_thy.define_ind(
    "reverse",
    [List(A)],
    List(A),
    {
        "nil": lambda: nil[A](),
        "cons": lambda x, xs, ih: append[A](ih, cons[A](x, nil[A]())),
    },
    params=[A],
)

mem = list_thy.define_ind(
    "mem",
    [A, List(A)],
    Prop,
    {"nil": lambda a: Falsehood, "cons": lambda a, x, xs, ih: Or(Eq(a, x), ih)},
    params=[A],
)

a, x, y = Var("a", A), Var("x", A), Var("y", A)
xs, ys, zs = Var("xs", List(A)), Var("ys", List(A)), Var("zs", List(A))
f = Var("f", Fun(A, B))
g = Var("g", Fun(B, C))
fb = Var("fb", Fun(A, B, B))
z = Var("z", B)
n = Var("n", Nat)
p = Var("p", Prop)
ih_l = Var("ih", List(A))
ih_b = Var("ih", List(B))
ih_v = Var("ih", B)


# --- constructors -----------------------------------------------------------------------


@list_thy.theorem
def nil_ne_cons() -> Prop:
    return ForAll([x, xs], Ne(nil[A](), cons[A](x, xs)))


@list_thy.proof(nil_ne_cons)
def _prove_nil_ne_cons(ctx: ProofContext) -> None:
    ctx.exact(ctx.thm(List.distinct_law("nil", "cons"), sorts={A: A}))


@list_thy.theorem
def cons_inj() -> Prop:
    return ForAll([x, xs, y, ys], Eq(cons[A](x, xs), cons[A](y, ys)) >> And(Eq(x, y), Eq(xs, ys)))


@list_thy.proof(cons_inj)
def _prove_cons_inj(ctx: ProofContext) -> None:
    ctx.exact(ctx.thm(List.inj_law("cons"), sorts={A: A}))


# --- append -----------------------------------------------------------------------------


@list_thy.theorem
def append_nil_left() -> Prop:
    return ForAll(ys, Eq(append[A](nil[A](), ys), ys))


@list_thy.proof(append_nil_left)
def _prove_append_nil_left(ctx: ProofContext) -> None:
    ys0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(append, sorts={A: A}), nil[A](), ys0))
    rec_nil = ctx.thm(List.rec_law("nil"), sorts={"A": A, "R": List(A)})
    ctx.exact(ctx.spec(rec_nil, ys0, Lam([x, xs, ih_l], cons[A](x, ih_l))))


@list_thy.theorem
def append_cons() -> Prop:
    return ForAll([x, xs, ys], Eq(append[A](cons[A](x, xs), ys), cons[A](x, append[A](xs, ys))))


@list_thy.proof(append_cons)
def _prove_append_cons(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    xs0 = ctx.intro()
    ys0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(append, sorts={A: A}), cons[A](x0, xs0), ys0))
    ctx.rewrite(ctx.spec(ctx.thm(append, sorts={A: A}), xs0, ys0))
    rec_cons = ctx.thm(List.rec_law("cons"), sorts={"A": A, "R": List(A)})
    ctx.exact(ctx.spec(rec_cons, ys0, Lam([x, xs, ih_l], cons[A](x, ih_l)), x0, xs0))


@list_thy.theorem
def append_nil_right() -> Prop:
    return ForAll(xs, Eq(append[A](xs, nil[A]()), xs))


@list_thy.proof(append_nil_right)
def _prove_append_nil_right(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ctx.exact(ctx.spec(ctx.thm(append_nil_left, sorts={A: A}), nil[A]()))
    with ctx.focus():
        x0 = ctx.intro()
        xs0 = ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(append_cons, sorts={A: A}), x0, xs0, nil[A]()))
        ctx.rewrite(ih)
        ctx.rfl()


@list_thy.theorem
def append_assoc() -> Prop:
    return ForAll(
        [xs, ys, zs],
        Eq(append[A](append[A](xs, ys), zs), append[A](xs, append[A](ys, zs))),
    )


@list_thy.proof(append_assoc)
def _prove_append_assoc(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ys0 = ctx.intro()
        zs0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(append_nil_left, sorts={A: A}), ys0))
        ctx.rewrite(ctx.spec(ctx.thm(append_nil_left, sorts={A: A}), append[A](ys0, zs0)))
        ctx.rfl()
    with ctx.focus():
        x0 = ctx.intro()
        xs0 = ctx.intro()
        ih = ctx.intro()
        ys0 = ctx.intro()
        zs0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(append_cons, sorts={A: A}), x0, xs0, ys0))
        ctx.rewrite(ctx.spec(ctx.thm(append_cons, sorts={A: A}), x0, append[A](xs0, ys0), zs0))
        ctx.rewrite(ctx.spec(ctx.thm(append_cons, sorts={A: A}), x0, xs0, append[A](ys0, zs0)))
        ctx.rewrite(ctx.spec(ih, ys0, zs0))
        ctx.rfl()


# --- length -----------------------------------------------------------------------------


@list_thy.theorem
def length_nil() -> Prop:
    return Eq(length[A](nil[A]()), zero)


@list_thy.proof(length_nil)
def _prove_length_nil(ctx: ProofContext) -> None:
    ctx.rewrite(ctx.spec(ctx.thm(length, sorts={A: A}), nil[A]()))
    rec_nil = ctx.thm(List.rec_law("nil"), sorts={"A": A, "R": Nat})
    ctx.exact(ctx.spec(rec_nil, zero, Lam([x, xs, n], succ(n))))


@list_thy.theorem
def length_cons() -> Prop:
    return ForAll([x, xs], Eq(length[A](cons[A](x, xs)), succ(length[A](xs))))


@list_thy.proof(length_cons)
def _prove_length_cons(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    xs0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(length, sorts={A: A}), cons[A](x0, xs0)))
    ctx.rewrite(ctx.spec(ctx.thm(length, sorts={A: A}), xs0))
    rec_cons = ctx.thm(List.rec_law("cons"), sorts={"A": A, "R": Nat})
    ctx.exact(ctx.spec(rec_cons, zero, Lam([x, xs, n], succ(n)), x0, xs0))


@list_thy.theorem
def length_append() -> Prop:
    return ForAll([xs, ys], Eq(length[A](append[A](xs, ys)), add(length[A](xs), length[A](ys))))


@list_thy.proof(length_append)
def _prove_length_append(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ys0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(append_nil_left, sorts={A: A}), ys0))
        ctx.rewrite(ctx.thm(length_nil, sorts={A: A}))
        ctx.rewrite(ctx.spec(ctx.thm(zero_add), length[A](ys0)))
        ctx.rfl()
    with ctx.focus():
        x0 = ctx.intro()
        xs0 = ctx.intro()
        ih = ctx.intro()
        ys0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(append_cons, sorts={A: A}), x0, xs0, ys0))
        ctx.rewrite(ctx.spec(ctx.thm(length_cons, sorts={A: A}), x0, append[A](xs0, ys0)))
        ctx.rewrite(ctx.spec(ctx.thm(length_cons, sorts={A: A}), x0, xs0))
        ctx.rewrite(ctx.spec(ih, ys0))
        ctx.rewrite(ctx.spec(ctx.thm(add_comm), succ(length[A](xs0)), length[A](ys0)))
        ctx.rewrite(ctx.spec(ctx.thm(add_succ), length[A](ys0), length[A](xs0)))
        ctx.rewrite(ctx.spec(ctx.thm(add_comm), length[A](ys0), length[A](xs0)))
        ctx.rfl()


# --- map --------------------------------------------------------------------------------


@list_thy.theorem
def map_nil() -> Prop:
    return ForAll(f, Eq(map_list[A, B](f, nil[A]()), nil[B]()))


@list_thy.proof(map_nil)
def _prove_map_nil(ctx: ProofContext) -> None:
    f0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(map_list, sorts={A: A, B: B}), f0, nil[A]()))
    rec_nil = ctx.thm(List.rec_law("nil"), sorts={"A": A, "R": List(B)})
    ctx.exact(ctx.spec(rec_nil, nil[B](), Lam([x, xs, ih_b], cons[B](f0(x), ih_b))))


@list_thy.theorem
def map_cons() -> Prop:
    return ForAll(
        [f, x, xs], Eq(map_list[A, B](f, cons[A](x, xs)), cons[B](f(x), map_list[A, B](f, xs)))
    )


@list_thy.proof(map_cons)
def _prove_map_cons(ctx: ProofContext) -> None:
    f0 = ctx.intro()
    x0 = ctx.intro()
    xs0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(map_list, sorts={A: A, B: B}), f0, cons[A](x0, xs0)))
    ctx.rewrite(ctx.spec(ctx.thm(map_list, sorts={A: A, B: B}), f0, xs0))
    rec_cons = ctx.thm(List.rec_law("cons"), sorts={"A": A, "R": List(B)})
    ctx.exact(ctx.spec(rec_cons, nil[B](), Lam([x, xs, ih_b], cons[B](f0(x), ih_b)), x0, xs0))


@list_thy.theorem
def map_id() -> Prop:
    return ForAll(xs, Eq(map_list[A, A](Lam(x, x), xs), xs))


@list_thy.proof(map_id)
def _prove_map_id(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ctx.exact(ctx.spec(ctx.thm(map_nil, sorts={A: A, B: A}), Lam(x, x)))
    with ctx.focus():
        x0 = ctx.intro()
        xs0 = ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(map_cons, sorts={A: A, B: A}), Lam(x, x), x0, xs0))
        ctx.rewrite(ih)
        ctx.rfl()


@list_thy.theorem
def map_append() -> Prop:
    return ForAll(
        [xs, ys, f],
        Eq(
            map_list[A, B](f, append[A](xs, ys)),
            append[B](map_list[A, B](f, xs), map_list[A, B](f, ys)),
        ),
    )


@list_thy.proof(map_append)
def _prove_map_append(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ys0 = ctx.intro()
        f0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(append_nil_left, sorts={A: A}), ys0))
        ctx.rewrite(ctx.spec(ctx.thm(map_nil, sorts={A: A, B: B}), f0))
        ctx.rewrite(ctx.spec(ctx.thm(append_nil_left, sorts={A: B}), map_list[A, B](f0, ys0)))
        ctx.rfl()
    with ctx.focus():
        x0 = ctx.intro()
        xs0 = ctx.intro()
        ih = ctx.intro()
        ys0 = ctx.intro()
        f0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(append_cons, sorts={A: A}), x0, xs0, ys0))
        ctx.rewrite(ctx.spec(ctx.thm(map_cons, sorts={A: A, B: B}), f0, x0, append[A](xs0, ys0)))
        ctx.rewrite(ctx.spec(ctx.thm(map_cons, sorts={A: A, B: B}), f0, x0, xs0))
        ctx.rewrite(
            ctx.spec(
                ctx.thm(append_cons, sorts={A: B}),
                f0(x0),
                map_list[A, B](f0, xs0),
                map_list[A, B](f0, ys0),
            )
        )
        ctx.rewrite(ctx.spec(ih, ys0, f0))
        ctx.rfl()


@list_thy.theorem
def map_comp() -> Prop:
    return ForAll(
        [xs, f, g],
        Eq(map_list[B, C](g, map_list[A, B](f, xs)), map_list[A, C](Lam(x, g(f(x))), xs)),
    )


@list_thy.proof(map_comp)
def _prove_map_comp(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        f0 = ctx.intro()
        g0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(map_nil, sorts={A: A, B: B}), f0))
        ctx.rewrite(ctx.spec(ctx.thm(map_nil, sorts={A: B, B: C}), g0))
        ctx.rewrite(ctx.spec(ctx.thm(map_nil, sorts={A: A, B: C}), Lam(x, g0(f0(x)))))
        ctx.rfl()
    with ctx.focus():
        x0 = ctx.intro()
        xs0 = ctx.intro()
        ih = ctx.intro()
        f0 = ctx.intro()
        g0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(map_cons, sorts={A: A, B: B}), f0, x0, xs0))
        ctx.rewrite(
            ctx.spec(ctx.thm(map_cons, sorts={A: B, B: C}), g0, f0(x0), map_list[A, B](f0, xs0))
        )
        ctx.rewrite(ctx.spec(ctx.thm(map_cons, sorts={A: A, B: C}), Lam(x, g0(f0(x))), x0, xs0))
        ctx.rewrite(ctx.spec(ih, f0, g0))
        ctx.rfl()


@list_thy.theorem
def length_map() -> Prop:
    return ForAll([xs, f], Eq(length[B](map_list[A, B](f, xs)), length[A](xs)))


@list_thy.proof(length_map)
def _prove_length_map(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        f0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(map_nil, sorts={A: A, B: B}), f0))
        ctx.rewrite(ctx.thm(length_nil, sorts={A: B}))
        ctx.rewrite(ctx.thm(length_nil, sorts={A: A}))
        ctx.rfl()
    with ctx.focus():
        x0 = ctx.intro()
        xs0 = ctx.intro()
        ih = ctx.intro()
        f0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(map_cons, sorts={A: A, B: B}), f0, x0, xs0))
        ctx.rewrite(ctx.spec(ctx.thm(length_cons, sorts={A: B}), f0(x0), map_list[A, B](f0, xs0)))
        ctx.rewrite(ctx.spec(ctx.thm(length_cons, sorts={A: A}), x0, xs0))
        ctx.rewrite(ctx.spec(ih, f0))
        ctx.rfl()


# --- foldr ------------------------------------------------------------------------------


@list_thy.theorem
def foldr_nil() -> Prop:
    return ForAll([fb, z], Eq(foldr[A, B](fb, z, nil[A]()), z))


@list_thy.proof(foldr_nil)
def _prove_foldr_nil(ctx: ProofContext) -> None:
    fb0 = ctx.intro()
    z0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(foldr, sorts={A: A, B: B}), fb0, z0, nil[A]()))
    rec_nil = ctx.thm(List.rec_law("nil"), sorts={"A": A, "R": B})
    ctx.exact(ctx.spec(rec_nil, z0, Lam([x, xs, ih_v], fb0(x, ih_v))))


@list_thy.theorem
def foldr_cons() -> Prop:
    return ForAll(
        [fb, z, x, xs], Eq(foldr[A, B](fb, z, cons[A](x, xs)), fb(x, foldr[A, B](fb, z, xs)))
    )


@list_thy.proof(foldr_cons)
def _prove_foldr_cons(ctx: ProofContext) -> None:
    fb0 = ctx.intro()
    z0 = ctx.intro()
    x0 = ctx.intro()
    xs0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(foldr, sorts={A: A, B: B}), fb0, z0, cons[A](x0, xs0)))
    ctx.rewrite(ctx.spec(ctx.thm(foldr, sorts={A: A, B: B}), fb0, z0, xs0))
    rec_cons = ctx.thm(List.rec_law("cons"), sorts={"A": A, "R": B})
    ctx.exact(ctx.spec(rec_cons, z0, Lam([x, xs, ih_v], fb0(x, ih_v)), x0, xs0))


@list_thy.theorem
def foldr_append() -> Prop:
    return ForAll(
        [xs, ys, fb, z],
        Eq(foldr[A, B](fb, z, append[A](xs, ys)), foldr[A, B](fb, foldr[A, B](fb, z, ys), xs)),
    )


@list_thy.proof(foldr_append)
def _prove_foldr_append(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ys0 = ctx.intro()
        fb0 = ctx.intro()
        z0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(append_nil_left, sorts={A: A}), ys0))
        ctx.rewrite(
            ctx.spec(ctx.thm(foldr_nil, sorts={A: A, B: B}), fb0, foldr[A, B](fb0, z0, ys0))
        )
        ctx.rfl()
    with ctx.focus():
        x0 = ctx.intro()
        xs0 = ctx.intro()
        ih = ctx.intro()
        ys0 = ctx.intro()
        fb0 = ctx.intro()
        z0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(append_cons, sorts={A: A}), x0, xs0, ys0))
        ctx.rewrite(
            ctx.spec(ctx.thm(foldr_cons, sorts={A: A, B: B}), fb0, z0, x0, append[A](xs0, ys0))
        )
        ctx.rewrite(
            ctx.spec(
                ctx.thm(foldr_cons, sorts={A: A, B: B}), fb0, foldr[A, B](fb0, z0, ys0), x0, xs0
            )
        )
        ctx.rewrite(ctx.spec(ih, ys0, fb0, z0))
        ctx.rfl()


# --- reverse ----------------------------------------------------------------------------


@list_thy.theorem
def reverse_nil() -> Prop:
    return Eq(reverse[A](nil[A]()), nil[A]())


@list_thy.proof(reverse_nil)
def _prove_reverse_nil(ctx: ProofContext) -> None:
    ctx.rewrite(ctx.spec(ctx.thm(reverse, sorts={A: A}), nil[A]()))
    rec_nil = ctx.thm(List.rec_law("nil"), sorts={"A": A, "R": List(A)})
    ctx.exact(
        ctx.spec(rec_nil, nil[A](), Lam([x, xs, ih_l], append[A](ih_l, cons[A](x, nil[A]()))))
    )


@list_thy.theorem
def reverse_cons() -> Prop:
    return ForAll(
        [x, xs], Eq(reverse[A](cons[A](x, xs)), append[A](reverse[A](xs), cons[A](x, nil[A]())))
    )


@list_thy.proof(reverse_cons)
def _prove_reverse_cons(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    xs0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(reverse, sorts={A: A}), cons[A](x0, xs0)))
    ctx.rewrite(ctx.spec(ctx.thm(reverse, sorts={A: A}), xs0))
    rec_cons = ctx.thm(List.rec_law("cons"), sorts={"A": A, "R": List(A)})
    ctx.exact(
        ctx.spec(
            rec_cons, nil[A](), Lam([x, xs, ih_l], append[A](ih_l, cons[A](x, nil[A]()))), x0, xs0
        )
    )


@list_thy.theorem
def reverse_append() -> Prop:
    return ForAll(
        [xs, ys],
        Eq(reverse[A](append[A](xs, ys)), append[A](reverse[A](ys), reverse[A](xs))),
    )


@list_thy.proof(reverse_append)
def _prove_reverse_append(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ys0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(append_nil_left, sorts={A: A}), ys0))
        ctx.rewrite(ctx.thm(reverse_nil, sorts={A: A}))
        ctx.rewrite(ctx.spec(ctx.thm(append_nil_right, sorts={A: A}), reverse[A](ys0)))
        ctx.rfl()
    with ctx.focus():
        x0 = ctx.intro()
        xs0 = ctx.intro()
        ih = ctx.intro()
        ys0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(append_cons, sorts={A: A}), x0, xs0, ys0))
        ctx.rewrite(ctx.spec(ctx.thm(reverse_cons, sorts={A: A}), x0, append[A](xs0, ys0)))
        ctx.rewrite(ctx.spec(ctx.thm(reverse_cons, sorts={A: A}), x0, xs0))
        ctx.rewrite(ctx.spec(ih, ys0))
        ctx.rewrite(
            ctx.spec(
                ctx.thm(append_assoc, sorts={A: A}),
                reverse[A](ys0),
                reverse[A](xs0),
                cons[A](x0, nil[A]()),
            )
        )
        ctx.rfl()


@list_thy.theorem
def reverse_reverse() -> Prop:
    return ForAll(xs, Eq(reverse[A](reverse[A](xs)), xs))


@list_thy.proof(reverse_reverse)
def _prove_reverse_reverse(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(ctx.thm(reverse_nil, sorts={A: A}))
        ctx.exact(ctx.thm(reverse_nil, sorts={A: A}))
    with ctx.focus():
        x0 = ctx.intro()
        xs0 = ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(reverse_cons, sorts={A: A}), x0, xs0))
        ctx.rewrite(
            ctx.spec(ctx.thm(reverse_append, sorts={A: A}), reverse[A](xs0), cons[A](x0, nil[A]()))
        )
        ctx.rewrite(ctx.spec(ctx.thm(reverse_cons, sorts={A: A}), x0, nil[A]()))
        ctx.rewrite(ctx.thm(reverse_nil, sorts={A: A}))
        ctx.rewrite(ctx.spec(ctx.thm(append_nil_left, sorts={A: A}), cons[A](x0, nil[A]())))
        ctx.rewrite(
            ctx.spec(ctx.thm(append_cons, sorts={A: A}), x0, nil[A](), reverse[A](reverse[A](xs0)))
        )
        ctx.rewrite(ctx.spec(ctx.thm(append_nil_left, sorts={A: A}), reverse[A](reverse[A](xs0))))
        ctx.rewrite(ih)
        ctx.rfl()


@list_thy.theorem
def length_reverse() -> Prop:
    return ForAll(xs, Eq(length[A](reverse[A](xs)), length[A](xs)))


@list_thy.proof(length_reverse)
def _prove_length_reverse(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(ctx.thm(reverse_nil, sorts={A: A}))
        ctx.rfl()
    with ctx.focus():
        x0 = ctx.intro()
        xs0 = ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(reverse_cons, sorts={A: A}), x0, xs0))
        ctx.rewrite(
            ctx.spec(ctx.thm(length_append, sorts={A: A}), reverse[A](xs0), cons[A](x0, nil[A]()))
        )
        ctx.rewrite(ctx.spec(ctx.thm(length_cons, sorts={A: A}), x0, nil[A]()))
        ctx.rewrite(ctx.thm(length_nil, sorts={A: A}))
        ctx.rewrite(ctx.spec(ctx.thm(length_cons, sorts={A: A}), x0, xs0))
        ctx.rewrite(ih)
        ctx.rewrite(ctx.spec(ctx.thm(add_succ), length[A](xs0), zero))
        ctx.rewrite(ctx.spec(ctx.thm(add_zero), length[A](xs0)))
        ctx.rfl()


# --- membership -------------------------------------------------------------------------


@list_thy.theorem
def mem_nil() -> Prop:
    return ForAll(a, Eq(mem[A](a, nil[A]()), Falsehood))


@list_thy.proof(mem_nil)
def _prove_mem_nil(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(mem, sorts={A: A}), a0, nil[A]()))
    rec_nil = ctx.thm(List.rec_law("nil"), sorts={"A": A, "R": Prop})
    ctx.exact(ctx.spec(rec_nil, Falsehood, Lam([x, xs, p], Or(Eq(a0, x), p))))


@list_thy.theorem
def mem_cons() -> Prop:
    return ForAll([a, x, xs], Eq(mem[A](a, cons[A](x, xs)), Or(Eq(a, x), mem[A](a, xs))))


@list_thy.proof(mem_cons)
def _prove_mem_cons(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    x0 = ctx.intro()
    xs0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(mem, sorts={A: A}), a0, cons[A](x0, xs0)))
    ctx.rewrite(ctx.spec(ctx.thm(mem, sorts={A: A}), a0, xs0))
    rec_cons = ctx.thm(List.rec_law("cons"), sorts={"A": A, "R": Prop})
    ctx.exact(ctx.spec(rec_cons, Falsehood, Lam([x, xs, p], Or(Eq(a0, x), p)), x0, xs0))


@list_thy.theorem
def mem_append() -> Prop:
    return ForAll([xs, ys, a], Iff(mem[A](a, append[A](xs, ys)), Or(mem[A](a, xs), mem[A](a, ys))))


@list_thy.proof(mem_append)
def _prove_mem_append(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ys0 = ctx.intro()
        a0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(append_nil_left, sorts={A: A}), ys0))
        ctx.rewrite(ctx.spec(ctx.thm(mem_nil, sorts={A: A}), a0))
        ctx.split()
        with ctx.focus():
            h = ctx.intro()
            ctx.right()
            ctx.exact(h)
        with ctx.focus():
            h = ctx.intro()
            h1, h2 = ctx.cases(h)
            with ctx.focus():
                ctx.exfalso()
                ctx.exact(h1)
            with ctx.focus():
                ctx.exact(h2)
    with ctx.focus():
        x0 = ctx.intro()
        xs0 = ctx.intro()
        ih = ctx.intro()
        ys0 = ctx.intro()
        a0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(append_cons, sorts={A: A}), x0, xs0, ys0))
        ctx.rewrite(ctx.spec(ctx.thm(mem_cons, sorts={A: A}), a0, x0, append[A](xs0, ys0)))
        ctx.rewrite(ctx.spec(ctx.thm(mem_cons, sorts={A: A}), a0, x0, xs0))
        ih_i = ctx.spec(ih, ys0, a0)
        ctx.split()
        with ctx.focus():
            h = ctx.intro()
            h1, h2 = ctx.cases(h)
            with ctx.focus():
                ctx.left()
                ctx.left()
                ctx.exact(h1)
            with ctx.focus():
                h3, h4 = ctx.cases(ctx.mp(ctx.and_left(ih_i), h2))
                with ctx.focus():
                    ctx.left()
                    ctx.right()
                    ctx.exact(h3)
                with ctx.focus():
                    ctx.right()
                    ctx.exact(h4)
        with ctx.focus():
            h = ctx.intro()
            h1, h2 = ctx.cases(h)
            with ctx.focus():
                h3, h4 = ctx.cases(h1)
                with ctx.focus():
                    ctx.left()
                    ctx.exact(h3)
                with ctx.focus():
                    ctx.right()
                    ctx.exact(ctx.mp(ctx.and_right(ih_i), ctx.or_inl(h4, mem[A](a0, ys0))))
            with ctx.focus():
                ctx.right()
                ctx.exact(ctx.mp(ctx.and_right(ih_i), ctx.or_inr(mem[A](a0, xs0), h2)))


@list_thy.theorem
def mem_reverse() -> Prop:
    return ForAll([xs, a], Iff(mem[A](a, reverse[A](xs)), mem[A](a, xs)))


@list_thy.proof(mem_reverse)
def _prove_mem_reverse(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        a0 = ctx.intro()
        ctx.rewrite(ctx.thm(reverse_nil, sorts={A: A}))
        ctx.split()
        with ctx.focus():
            ctx.exact(ctx.intro())
        with ctx.focus():
            ctx.exact(ctx.intro())
    with ctx.focus():
        x0 = ctx.intro()
        xs0 = ctx.intro()
        ih = ctx.intro()
        a0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(reverse_cons, sorts={A: A}), x0, xs0))
        ctx.rewrite(ctx.spec(ctx.thm(mem_cons, sorts={A: A}), a0, x0, xs0))
        app_iff = ctx.spec(
            ctx.thm(mem_append, sorts={A: A}), reverse[A](xs0), cons[A](x0, nil[A]()), a0
        )
        one_eq = ctx.spec(ctx.thm(mem_cons, sorts={A: A}), a0, x0, nil[A]())
        nil_eq = ctx.spec(ctx.thm(mem_nil, sorts={A: A}), a0)
        one_iff = ctx.mp(
            ctx.spec(
                ctx.thm(iff_of_eq),
                mem[A](a0, cons[A](x0, nil[A]())),
                Or(Eq(a0, x0), mem[A](a0, nil[A]())),
            ),
            one_eq,
        )
        nil_iff = ctx.mp(ctx.spec(ctx.thm(iff_of_eq), mem[A](a0, nil[A]()), Falsehood), nil_eq)
        ih_i = ctx.spec(ih, a0)
        ctx.split()
        with ctx.focus():
            h = ctx.intro()
            h1, h2 = ctx.cases(ctx.mp(ctx.and_left(app_iff), h))
            with ctx.focus():
                ctx.right()
                ctx.exact(ctx.mp(ctx.and_left(ih_i), h1))
            with ctx.focus():
                h3, h4 = ctx.cases(ctx.mp(ctx.and_left(one_iff), h2))
                with ctx.focus():
                    ctx.left()
                    ctx.exact(h3)
                with ctx.focus():
                    ctx.exfalso()
                    ctx.exact(ctx.mp(ctx.and_left(nil_iff), h4))
        with ctx.focus():
            h = ctx.intro()
            h1, h2 = ctx.cases(h)
            with ctx.focus():
                h_one = ctx.mp(ctx.and_right(one_iff), ctx.or_inl(h1, mem[A](a0, nil[A]())))
                ctx.exact(
                    ctx.mp(ctx.and_right(app_iff), ctx.or_inr(mem[A](a0, reverse[A](xs0)), h_one))
                )
            with ctx.focus():
                h_rev = ctx.mp(ctx.and_right(ih_i), h2)
                ctx.exact(
                    ctx.mp(
                        ctx.and_right(app_iff), ctx.or_inl(h_rev, mem[A](a0, cons[A](x0, nil[A]())))
                    )
                )
