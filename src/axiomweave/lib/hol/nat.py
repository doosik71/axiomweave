"""Higher-order induction (`hol.nat`, logic-spec §18.8, language-spec §18.9).

The induction axiom schema `arith.induction` already gives the higher-order
induction principle: introduce the predicate variable p and instantiate the
schema with P ↦ λn. p(n). No new axiom is needed, and the only dependency is
`arith.induction`. Strong induction follows the same way from the schematic
theorem `arith.prime.strong_induction`.
"""

from axiomweave import ForAll, Fun, Prop, Theory, Var
from axiomweave.language.proof import ProofContext
from axiomweave.lib.arithmetic.order import lt
from axiomweave.lib.arithmetic.peano import Nat, succ, zero
from axiomweave.lib.arithmetic.peano import induction as arith_induction
from axiomweave.lib.arithmetic.prime import prime_theory
from axiomweave.lib.arithmetic.prime import strong_induction as arith_strong_induction

nat = Theory("hol.nat", imports=[prime_theory])

P = Var("P", Fun(Nat, Prop))
m, n = Var("m", Nat), Var("n", Nat)
_schema = Prop.symbol("P", Nat)


@nat.theorem
def induction() -> Prop:
    return ForAll(P, P(zero) >> (ForAll(n, P(n) >> P(succ(n))) >> ForAll(n, P(n))))


@nat.proof(induction)
def _prove_induction(ctx: ProofContext) -> None:
    p = ctx.intro()  # p : Nat → Prop
    ctx.exact(ctx.thm(arith_induction, {_schema: ([m], p(m))}))


@nat.theorem
def strong_induction() -> Prop:
    return ForAll(P, ForAll(n, ForAll(m, lt(m, n) >> P(m)) >> P(n)) >> ForAll(n, P(n)))


@nat.proof(strong_induction)
def _prove_strong_induction(ctx: ProofContext) -> None:
    p = ctx.intro()
    ctx.exact(ctx.thm(arith_strong_induction, {_schema: ([m], p(m))}))
