"""Higher-order logic (fragment L4): functions and predicates as values.

Run: uv run axw check examples/logic/higher_order.py --policy extensional

The extensional policy is needed because the theory imports `hol.set`, whose
bundle declares hol.funext and hol.propext. Each theorem's axiom list shows
whether it uses them.
"""

from axiomweave import (
    Eq,
    Exists,
    Falsehood,
    ForAll,
    Fun,
    Lam,
    Not,
    ProofContext,
    Prop,
    Theory,
    Var,
)
from axiomweave.lib.arithmetic.peano import Nat, add, add_succ, add_zero, zero
from axiomweave.lib.hol.nat import induction, nat
from axiomweave.lib.hol.set import Set, set_ext, set_theory, union

thy = Theory("examples.higher_order", imports=[nat, set_theory])
n = Var("n", Nat)
P = Var("P", Prop)
S = Var("S", Set(Nat))


@thy.theorem
def zero_add() -> Prop:
    """0 + n = n with the higher-order induction principle hol.nat.induction."""
    return ForAll(n, Eq(add(zero, n), n))


@thy.proof(zero_add)
def _(ctx: ProofContext) -> None:
    ctx.apply(ctx.thm(induction))  # pattern matching finds P := λn. 0 + n = n
    ctx.exact(ctx.spec(ctx.thm(add_zero), zero))
    x = ctx.intro()
    ih = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(add_succ), zero, x))
    ctx.rewrite(ih)
    ctx.rfl()


@thy.theorem
def not_everything() -> Prop:
    """Quantifying over Prop itself: ∀P. P is refuted by taking P := ⊥."""
    return Not(ForAll(P, P))


@thy.proof(not_everything)
def _(ctx: ProofContext) -> None:
    everything = ctx.intro()
    ctx.exact(ctx.spec(everything, Falsehood))


@thy.theorem
def union_self() -> Prop:
    """S ∪ S = S, by set extensionality (funext and propext)."""
    return ForAll(S, Eq(union(S, S), S))


@thy.proof(union_self)
def _(ctx: ProofContext) -> None:
    s = ctx.intro()
    ctx.apply(ctx.thm(set_ext, sorts={"A": Nat}))
    ctx.intro()
    ctx.auto()
    del s


@thy.theorem
def predicates_are_values() -> Prop:
    """A λ-term is a predicate: λn. n = n holds of 0."""
    q = Var("Q", Fun(Nat, Prop))
    return Exists(q, q(zero))


@thy.proof(predicates_are_values)
def _(ctx: ProofContext) -> None:
    ctx.exists(Lam(n, Eq(n, n)))
    ctx.rfl()
