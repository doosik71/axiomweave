"""The standard theory `data.prod`: the product `Prod` datatype (M14c, logic-spec §20)."""

from axiomweave import (
    And,
    Eq,
    ForAll,
    Lam,
    Prop,
    SortParam,
    Theory,
    Var,
)
from axiomweave.language.proof import ProofContext
from axiomweave.lib.arithmetic.peano import arith
from axiomweave.lib.hol.choice import choice
from axiomweave.lib.hol.hol import hol

prod = Theory("data.prod", imports=[arith, hol, choice])

A, B = SortParam("A"), SortParam("B")

Prod = prod.inductive("Prod", [A, B], [("pair", (A, B))])
pair = Prod.pair

fst = prod.define_ind("fst", [Prod(A, B)], A, {"pair": lambda a, b: a}, params=[A, B])
snd = prod.define_ind("snd", [Prod(A, B)], B, {"pair": lambda a, b: b}, params=[A, B])
swap = prod.define_ind(
    "swap", [Prod(A, B)], Prod(B, A), {"pair": lambda a, b: pair[B, A](b, a)}, params=[A, B]
)

a, a2 = Var("a", A), Var("a2", A)
b, b2 = Var("b", B), Var("b2", B)
p, q = Var("p", Prod(A, B)), Var("q", Prod(A, B))


@prod.theorem
def pair_inj() -> Prop:
    return ForAll(
        [a, b, a2, b2], Eq(pair[A, B](a, b), pair[A, B](a2, b2)) >> And(Eq(a, a2), Eq(b, b2))
    )


@prod.proof(pair_inj)
def _prove_pair_inj(ctx: ProofContext) -> None:
    ctx.exact(ctx.thm(Prod.inj_law("pair"), sorts={A: A, B: B}))


@prod.theorem
def fst_pair() -> Prop:
    return ForAll([a, b], Eq(fst[A, B](pair[A, B](a, b)), a))


@prod.proof(fst_pair)
def _prove_fst_pair(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    b0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(fst, sorts={A: A, B: B}), pair[A, B](a0, b0)))
    rec_pair = ctx.thm(Prod.rec_law("pair"), sorts={"A": A, "B": B, "R": A})
    ctx.exact(ctx.spec(rec_pair, Lam([a, b], a), a0, b0))


@prod.theorem
def snd_pair() -> Prop:
    return ForAll([a, b], Eq(snd[A, B](pair[A, B](a, b)), b))


@prod.proof(snd_pair)
def _prove_snd_pair(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    b0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(snd, sorts={A: A, B: B}), pair[A, B](a0, b0)))
    rec_pair = ctx.thm(Prod.rec_law("pair"), sorts={"A": A, "B": B, "R": B})
    ctx.exact(ctx.spec(rec_pair, Lam([a, b], b), a0, b0))


@prod.theorem
def pair_eta() -> Prop:
    return ForAll(p, Eq(pair[A, B](fst[A, B](p), snd[A, B](p)), p))


@prod.proof(pair_eta)
def _prove_pair_eta(ctx: ProofContext) -> None:
    p0 = ctx.intro()
    ctx.cases(p0)
    a0 = ctx.intro()
    b0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(fst_pair, sorts={A: A, B: B}), a0, b0))
    ctx.rewrite(ctx.spec(ctx.thm(snd_pair, sorts={A: A, B: B}), a0, b0))
    ctx.rfl()


@prod.theorem
def prod_ext() -> Prop:
    return ForAll(
        [p, q], Eq(fst[A, B](p), fst[A, B](q)) >> (Eq(snd[A, B](p), snd[A, B](q)) >> Eq(p, q))
    )


@prod.proof(prod_ext)
def _prove_prod_ext(ctx: ProofContext) -> None:
    p0 = ctx.intro()
    q0 = ctx.intro()
    hf = ctx.intro()
    hs = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(pair_eta, sorts={A: A, B: B}), p0), reverse=True)
    ctx.rewrite(ctx.spec(ctx.thm(pair_eta, sorts={A: A, B: B}), q0), reverse=True)
    ctx.rewrite(hf)
    ctx.rewrite(hs)
    ctx.rfl()


@prod.theorem
def swap_pair() -> Prop:
    return ForAll([a, b], Eq(swap[A, B](pair[A, B](a, b)), pair[B, A](b, a)))


@prod.proof(swap_pair)
def _prove_swap_pair(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    b0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(swap, sorts={A: A, B: B}), pair[A, B](a0, b0)))
    rec_pair = ctx.thm(Prod.rec_law("pair"), sorts={"A": A, "B": B, "R": Prod(B, A)})
    ctx.exact(ctx.spec(rec_pair, Lam([a, b], pair[B, A](b, a)), a0, b0))


@prod.theorem
def swap_swap() -> Prop:
    return ForAll(p, Eq(swap[B, A](swap[A, B](p)), p))


@prod.proof(swap_swap)
def _prove_swap_swap(ctx: ProofContext) -> None:
    p0 = ctx.intro()
    ctx.cases(p0)
    a0 = ctx.intro()
    b0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(swap_pair, sorts={A: A, B: B}), a0, b0))
    ctx.exact(ctx.spec(ctx.thm(swap_pair, sorts={A: B, B: A}), b0, a0))
