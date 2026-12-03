"""The standard theory `data.sum`: the disjoint union `Sum` datatype (M14c, logic-spec §20)."""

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

sum_thy = Theory("data.sum", imports=[arith, hol, choice])

A, B, C = SortParam("A"), SortParam("B"), SortParam("C")

Sum = sum_thy.inductive("Sum", [A, B], [("inl", (A,)), ("inr", (B,))])
inl = Sum.inl
inr = Sum.inr

elim = sum_thy.define_ind(
    "elim",
    [Fun(A, C), Fun(B, C), Sum(A, B)],
    C,
    {"inl": lambda fl, fr, a: fl(a), "inr": lambda fl, fr, b: fr(b)},
    params=[A, B, C],
)

swap = sum_thy.define_ind(
    "swap",
    [Sum(A, B)],
    Sum(B, A),
    {"inl": lambda a: inr[B, A](a), "inr": lambda b: inl[B, A](b)},
    params=[A, B],
)

a, a2 = Var("a", A), Var("a2", A)
b, b2 = Var("b", B), Var("b2", B)
s = Var("s", Sum(A, B))
fl = Var("fl", Fun(A, C))
fr = Var("fr", Fun(B, C))


@sum_thy.theorem
def inl_ne_inr() -> Prop:
    return ForAll([a, b], Ne(inl[A, B](a), inr[A, B](b)))


@sum_thy.proof(inl_ne_inr)
def _prove_inl_ne_inr(ctx: ProofContext) -> None:
    ctx.exact(ctx.thm(Sum.distinct_law("inl", "inr"), sorts={A: A, B: B}))


@sum_thy.theorem
def inl_inj() -> Prop:
    return ForAll([a, a2], Eq(inl[A, B](a), inl[A, B](a2)) >> Eq(a, a2))


@sum_thy.proof(inl_inj)
def _prove_inl_inj(ctx: ProofContext) -> None:
    ctx.exact(ctx.thm(Sum.inj_law("inl"), sorts={A: A, B: B}))


@sum_thy.theorem
def inr_inj() -> Prop:
    return ForAll([b, b2], Eq(inr[A, B](b), inr[A, B](b2)) >> Eq(b, b2))


@sum_thy.proof(inr_inj)
def _prove_inr_inj(ctx: ProofContext) -> None:
    ctx.exact(ctx.thm(Sum.inj_law("inr"), sorts={A: A, B: B}))


@sum_thy.theorem
def elim_inl() -> Prop:
    return ForAll([fl, fr, a], Eq(elim[A, B, C](fl, fr, inl[A, B](a)), fl(a)))


@sum_thy.proof(elim_inl)
def _prove_elim_inl(ctx: ProofContext) -> None:
    fl0 = ctx.intro()
    fr0 = ctx.intro()
    a0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(elim, sorts={A: A, B: B, C: C}), fl0, fr0, inl[A, B](a0)))
    rec_inl = ctx.thm(Sum.rec_law("inl"), sorts={"A": A, "B": B, "R": C})
    ctx.exact(ctx.spec(rec_inl, Lam(a, fl0(a)), Lam(b, fr0(b)), a0))


@sum_thy.theorem
def elim_inr() -> Prop:
    return ForAll([fl, fr, b], Eq(elim[A, B, C](fl, fr, inr[A, B](b)), fr(b)))


@sum_thy.proof(elim_inr)
def _prove_elim_inr(ctx: ProofContext) -> None:
    fl0 = ctx.intro()
    fr0 = ctx.intro()
    b0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(elim, sorts={A: A, B: B, C: C}), fl0, fr0, inr[A, B](b0)))
    rec_inr = ctx.thm(Sum.rec_law("inr"), sorts={"A": A, "B": B, "R": C})
    ctx.exact(ctx.spec(rec_inr, Lam(a, fl0(a)), Lam(b, fr0(b)), b0))


@sum_thy.theorem
def swap_inl() -> Prop:
    return ForAll(a, Eq(swap[A, B](inl[A, B](a)), inr[B, A](a)))


@sum_thy.proof(swap_inl)
def _prove_swap_inl(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(swap, sorts={A: A, B: B}), inl[A, B](a0)))
    rec_inl = ctx.thm(Sum.rec_law("inl"), sorts={"A": A, "B": B, "R": Sum(B, A)})
    ctx.exact(ctx.spec(rec_inl, Lam(a, inr[B, A](a)), Lam(b, inl[B, A](b)), a0))


@sum_thy.theorem
def swap_inr() -> Prop:
    return ForAll(b, Eq(swap[A, B](inr[A, B](b)), inl[B, A](b)))


@sum_thy.proof(swap_inr)
def _prove_swap_inr(ctx: ProofContext) -> None:
    b0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(swap, sorts={A: A, B: B}), inr[A, B](b0)))
    rec_inr = ctx.thm(Sum.rec_law("inr"), sorts={"A": A, "B": B, "R": Sum(B, A)})
    ctx.exact(ctx.spec(rec_inr, Lam(a, inr[B, A](a)), Lam(b, inl[B, A](b)), b0))


@sum_thy.theorem
def swap_swap() -> Prop:
    return ForAll(s, Eq(swap[B, A](swap[A, B](s)), s))


@sum_thy.proof(swap_swap)
def _prove_swap_swap(ctx: ProofContext) -> None:
    s0 = ctx.intro()
    ctx.cases(s0)
    with ctx.focus():
        a0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(swap_inl, sorts={A: A, B: B}), a0))
        ctx.exact(ctx.spec(ctx.thm(swap_inr, sorts={A: B, B: A}), a0))
    with ctx.focus():
        b0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(swap_inr, sorts={A: A, B: B}), b0))
        ctx.exact(ctx.spec(ctx.thm(swap_inl, sorts={A: B, B: A}), b0))
