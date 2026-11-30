"""The standard theory `hol`: extensionality (logic-spec §18.6, language-spec §18.5).

The two axioms must match the kernel's extensional policy (kernel-spec §19.10),
so their names, sort parameters and statements are fixed. Theorems that use them
are verified only with `allowed_axioms=EXTENSIONAL_AXIOMS`.
"""

from axiomweave import Eq, ForAll, Fun, Iff, Lam, Prop, SortParam, Theory, Var
from axiomweave.language.proof import ProofContext

hol = Theory("hol")

A, B = SortParam("A"), SortParam("B")
f, g = Var("f", Fun(A, B)), Var("g", Fun(A, B))
x = Var("x", A)
P, Q = Var("P", Prop), Var("Q", Prop)


# --- axioms (kernel-spec §19.10) ------------------------------------------------------


@hol.axiom
def funext() -> Prop:
    return ForAll([f, g], ForAll(x, Eq(f(x), g(x))) >> Eq(f, g))


@hol.axiom
def propext() -> Prop:
    return ForAll([P, Q], (P >> Q) >> ((Q >> P) >> Eq(P, Q)))


# --- theorems ----------------------------------------------------------------------------


@hol.theorem
def congr_fun() -> Prop:
    """Equal functions agree at every argument (no axiom)."""
    return ForAll([f, g], Eq(f, g) >> ForAll(x, Eq(f(x), g(x))))


@hol.proof(congr_fun)
def _prove_congr_fun(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    same = ctx.intro()
    ctx.intro()
    ctx.rewrite(same)
    ctx.rfl()


@hol.theorem
def eta() -> Prop:
    """λx. f(x) = f: η holds as an equation with funext, not as a conversion."""
    return ForAll(f, Eq(Lam(x, f(x)), f))


@hol.proof(eta)
def _prove_eta(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.funext()
    ctx.rfl()


@hol.theorem
def iff_of_eq() -> Prop:
    """Equal propositions are equivalent (no axiom)."""
    return ForAll([P, Q], Eq(P, Q) >> Iff(P, Q))


@hol.proof(iff_of_eq)
def _prove_iff_of_eq(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    same = ctx.intro()
    ctx.split()
    with ctx.focus():
        ctx.exact(ctx.subst(same, ctx.intro()))
    with ctx.focus():
        ctx.exact(ctx.subst(ctx.symm(same), ctx.intro()))


@hol.theorem
def eq_of_iff() -> Prop:
    """Equivalent propositions are equal (propext)."""
    return ForAll([P, Q], Iff(P, Q) >> Eq(P, Q))


@hol.proof(eq_of_iff)
def _prove_eq_of_iff(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    both = ctx.intro()
    ctx.propext()
    ctx.exact(ctx.and_left(both))
    ctx.exact(ctx.and_right(both))
