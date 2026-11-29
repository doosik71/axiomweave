"""Polymorphic laws of equality and quantifiers (language-spec §10.3).

Every theorem has sort parameters (fragment L2S): `A` and, for laws relating two
sorts, `B`. The theory declares no axioms and imports nothing, so every theorem
is verified without axiom dependencies. Use a law at concrete sorts with
`ctx.thm(eq_symm, sorts={A: U})`, or let the sorts be inferred
(`ctx.exact(ctx.thm(eq_symm))`, language-spec §15.6).
"""

from axiomweave import Eq, Exists, ForAll, Iff, Implies, Prop, SortParam, Theory, Var
from axiomweave.language.proof import ProofContext

A, B = SortParam("A"), SortParam("B")
x, y, z = Var("x", A), Var("y", A), Var("z", A)
w = Var("w", B)
P, Q = Prop.symbol("P", A), Prop.symbol("Q", A)
R = Prop.symbol("R", A, B)

predicate = Theory("predicate")


def _auto(ctx: ProofContext) -> None:
    ctx.auto()


# --- equality ---------------------------------------------------------------------


@predicate.theorem
def eq_refl() -> Prop:
    return ForAll(x, Eq(x, x))


@predicate.proof(eq_refl)
def _prove_eq_refl(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.rfl()


@predicate.theorem
def eq_symm() -> Prop:
    return ForAll([x, y], Eq(x, y) >> Eq(y, x))


@predicate.proof(eq_symm)
def _prove_eq_symm(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.exact(ctx.symm(ctx.intro()))


@predicate.theorem
def eq_trans() -> Prop:
    return ForAll([x, y, z], Implies(Eq(x, y), Eq(y, z), Eq(x, z)))


@predicate.proof(eq_trans)
def _prove_eq_trans(ctx: ProofContext) -> None:
    for _ in range(3):
        ctx.intro()
    f = ctx.intro()
    g = ctx.intro()
    ctx.exact(ctx.trans(f, g))


@predicate.theorem
def eq_subst() -> Prop:
    return ForAll([x, y], Implies(Eq(x, y), P(x), P(y)))


@predicate.proof(eq_subst)
def _prove_eq_subst(ctx: ProofContext) -> None:
    a = ctx.intro()
    ctx.intro()
    f = ctx.intro()
    g = ctx.intro()
    ctx.exact(ctx.subst(f, g, (a, P(a))))


# --- quantifiers --------------------------------------------------------------------


@predicate.theorem
def all_and() -> Prop:
    return Iff(ForAll(x, P(x) & Q(x)), ForAll(x, P(x)) & ForAll(x, Q(x)))


predicate.proof(all_and)(_auto)


@predicate.theorem
def ex_or() -> Prop:
    return Iff(Exists(x, P(x) | Q(x)), Exists(x, P(x)) | Exists(x, Q(x)))


predicate.proof(ex_or)(_auto)


@predicate.theorem
def all_imp() -> Prop:
    return Implies(ForAll(x, P(x) >> Q(x)), ForAll(x, P(x)), ForAll(x, Q(x)))


predicate.proof(all_imp)(_auto)


@predicate.theorem
def ex_imp() -> Prop:
    return Implies(ForAll(x, P(x) >> Q(x)), Exists(x, P(x)), Exists(x, Q(x)))


predicate.proof(ex_imp)(_auto)


@predicate.theorem
def all_comm() -> Prop:
    return ForAll(x, ForAll(w, R(x, w))) >> ForAll(w, ForAll(x, R(x, w)))


predicate.proof(all_comm)(_auto)


@predicate.theorem
def ex_comm() -> Prop:
    return Exists(x, Exists(w, R(x, w))) >> Exists(w, Exists(x, R(x, w)))


predicate.proof(ex_comm)(_auto)


@predicate.theorem
def ex_all_comm() -> Prop:
    return Exists(x, ForAll(w, R(x, w))) >> ForAll(w, Exists(x, R(x, w)))


predicate.proof(ex_all_comm)(_auto)


@predicate.theorem
def not_ex() -> Prop:
    return Iff(~Exists(x, P(x)), ForAll(x, ~P(x)))


predicate.proof(not_ex)(_auto)


@predicate.theorem
def ex_not() -> Prop:
    return Exists(x, ~P(x)) >> ~ForAll(x, P(x))


predicate.proof(ex_not)(_auto)
