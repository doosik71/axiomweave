"""The standard theory `data.option`: the `Option` datatype (M14c, logic-spec §20)."""

from axiomweave import (
    Eq,
    ForAll,
    Fun,
    Lam,
    Ne,
    Prop,
    SortParam,
    Theory,
    Var,
)
from axiomweave.language.proof import ProofContext
from axiomweave.lib.arithmetic.peano import arith
from axiomweave.lib.hol.choice import choice
from axiomweave.lib.hol.hol import hol

option = Theory("data.option", imports=[arith, hol, choice])

A, B, C = SortParam("A"), SortParam("B"), SortParam("C")

Option = option.inductive("Option", [A], [("none", ()), ("some", (A,))])
none = Option.none
some = Option.some

get_or = option.define_ind(
    "get_or",
    [A, Option(A)],
    A,
    {"none": lambda d: d, "some": lambda d, a: a},
    params=[A],
)

map_opt = option.define_ind(
    "map",
    [Fun(A, B), Option(A)],
    Option(B),
    {"none": lambda f: none[B](), "some": lambda f, a: some[B](f(a))},
    params=[A, B],
)

is_none = option.define_ind(
    "is_none",
    [Option(A)],
    Prop,
    {"none": lambda: Eq(none[A](), none[A]()), "some": lambda a: ~Eq(none[A](), none[A]())},
    params=[A],
)

a, b, d = Var("a", A), Var("b", A), Var("d", A)
o = Var("o", Option(A))
f = Var("f", Fun(A, B))
g = Var("g", Fun(B, C))


@option.theorem
def none_ne_some() -> Prop:
    return ForAll(a, Ne(none[A](), some[A](a)))


@option.proof(none_ne_some)
def _prove_none_ne_some(ctx: ProofContext) -> None:
    ctx.exact(ctx.thm(Option.distinct_law("none", "some"), sorts={A: A}))


@option.theorem
def some_inj() -> Prop:
    return ForAll([a, b], Eq(some[A](a), some[A](b)) >> Eq(a, b))


@option.proof(some_inj)
def _prove_some_inj(ctx: ProofContext) -> None:
    ctx.exact(ctx.thm(Option.inj_law("some"), sorts={A: A}))


@option.theorem
def get_or_none() -> Prop:
    return ForAll(d, Eq(get_or[A](d, none[A]()), d))


@option.proof(get_or_none)
def _prove_get_or_none(ctx: ProofContext) -> None:
    d0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(get_or, sorts={A: A}), d0, none[A]()))
    rec_none = ctx.thm(Option.rec_law("none"), sorts={"A": A, "R": A})
    ctx.exact(ctx.spec(rec_none, d0, Lam(a, a)))


@option.theorem
def get_or_some() -> Prop:
    return ForAll([d, a], Eq(get_or[A](d, some[A](a)), a))


@option.proof(get_or_some)
def _prove_get_or_some(ctx: ProofContext) -> None:
    d0 = ctx.intro()
    a0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(get_or, sorts={A: A}), d0, some[A](a0)))
    rec_some = ctx.thm(Option.rec_law("some"), sorts={"A": A, "R": A})
    ctx.exact(ctx.spec(rec_some, d0, Lam(a, a), a0))


@option.theorem
def map_none() -> Prop:
    return ForAll(f, Eq(map_opt[A, B](f, none[A]()), none[B]()))


@option.proof(map_none)
def _prove_map_none(ctx: ProofContext) -> None:
    f0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(map_opt, sorts={A: A, B: B}), f0, none[A]()))
    rec_none = ctx.thm(Option.rec_law("none"), sorts={"A": A, "R": Option(B)})
    ctx.exact(ctx.spec(rec_none, none[B](), Lam(a, some[B](f0(a)))))


@option.theorem
def map_some() -> Prop:
    return ForAll([f, a], Eq(map_opt[A, B](f, some[A](a)), some[B](f(a))))


@option.proof(map_some)
def _prove_map_some(ctx: ProofContext) -> None:
    f0 = ctx.intro()
    a0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(map_opt, sorts={A: A, B: B}), f0, some[A](a0)))
    rec_some = ctx.thm(Option.rec_law("some"), sorts={"A": A, "R": Option(B)})
    ctx.exact(ctx.spec(rec_some, none[B](), Lam(a, some[B](f0(a))), a0))


@option.theorem
def map_id() -> Prop:
    return ForAll(o, Eq(map_opt[A, A](Lam(a, a), o), o))


@option.proof(map_id)
def _prove_map_id(ctx: ProofContext) -> None:
    o0 = ctx.intro()
    ctx.cases(o0)
    with ctx.focus():
        ctx.exact(ctx.spec(ctx.thm(map_none, sorts={A: A, B: A}), Lam(a, a)))
    with ctx.focus():
        a0 = ctx.intro()
        ctx.exact(ctx.spec(ctx.thm(map_some, sorts={A: A, B: A}), Lam(a, a), a0))


@option.theorem
def map_comp() -> Prop:
    return ForAll(
        [f, g, o],
        Eq(map_opt[B, C](g, map_opt[A, B](f, o)), map_opt[A, C](Lam(a, g(f(a))), o)),
    )


@option.proof(map_comp)
def _prove_map_comp(ctx: ProofContext) -> None:
    f0 = ctx.intro()
    g0 = ctx.intro()
    o0 = ctx.intro()
    ctx.cases(o0)
    with ctx.focus():
        ctx.rewrite(ctx.spec(ctx.thm(map_none, sorts={A: A, B: B}), f0))
        ctx.rewrite(ctx.spec(ctx.thm(map_none, sorts={A: B, B: C}), g0))
        ctx.rewrite(ctx.spec(ctx.thm(map_none, sorts={A: A, B: C}), Lam(a, g0(f0(a)))))
        ctx.rfl()
    with ctx.focus():
        a0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(map_some, sorts={A: A, B: B}), f0, a0))
        ctx.rewrite(ctx.spec(ctx.thm(map_some, sorts={A: B, B: C}), g0, f0(a0)))
        ctx.rewrite(ctx.spec(ctx.thm(map_some, sorts={A: A, B: C}), Lam(a, g0(f0(a))), a0))
        ctx.rfl()
