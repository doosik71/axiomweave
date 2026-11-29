"""Primes and greatest common divisors: the arith.prime library.

Run: uv run axw check examples/arithmetic/prime.py
"""

from axiomweave import Exists, ForAll, ProofContext, Prop, Theory, Var
from axiomweave.lib.arithmetic.divisibility import dvd, le_of_dvd
from axiomweave.lib.arithmetic.order import le, lt
from axiomweave.lib.arithmetic.peano import Nat, mul, numeral, succ_ne_zero
from axiomweave.lib.arithmetic.prime import (
    exists_gcd,
    exists_prime_gt,
    is_gcd,
    prime,
    prime_dvd_mul,
    prime_theory,
)

thy = Theory("examples.prime", imports=[prime_theory])
a, g, p = (Var(name, Nat) for name in ("a", "g", "p"))


@thy.theorem
def prime_dvd_square() -> Prop:
    return ForAll([p, a], prime(p) >> (dvd(p, mul(a, a)) >> dvd(p, a)))


@thy.proof(prime_dvd_square)
def _(ctx: ProofContext) -> None:
    p0, a0 = ctx.intro(), ctx.intro()
    hp, hd = ctx.intro(), ctx.intro()
    euclid = ctx.spec(ctx.thm(prime_dvd_mul), p0, a0, a0)  # p ∣ a·a → p ∣ a ∨ p ∣ a
    left, right = ctx.cases(ctx.mp(ctx.mp(euclid, hp), hd))
    with ctx.focus():
        ctx.exact(left)
    with ctx.focus():
        ctx.exact(right)


@thy.theorem
def gcd_of_twelve_and_eighteen() -> Prop:
    return Exists(g, is_gcd(g, numeral(12), numeral(18)))


@thy.proof(gcd_of_twelve_and_eighteen)
def _(ctx: ProofContext) -> None:
    ctx.exact(ctx.spec(ctx.thm(exists_gcd), numeral(12), numeral(18)))


@thy.theorem
def gcd_at_most_first() -> Prop:
    return ForAll(g, is_gcd(g, numeral(4), numeral(6)) >> le(g, numeral(4)))


@thy.proof(gcd_at_most_first)
def _(ctx: ProofContext) -> None:
    g0 = ctx.intro()
    hg = ctx.intro()
    nonzero = ctx.spec(ctx.thm(succ_ne_zero), numeral(3))  # 4 ≠ 0
    bound = ctx.spec(ctx.thm(le_of_dvd), g0, numeral(4))
    ctx.exact(ctx.mp(ctx.mp(bound, nonzero), ctx.and_left(hg)))  # g ∣ 4


@thy.theorem
def prime_above_hundred() -> Prop:
    return Exists(p, lt(numeral(100), p) & prime(p))


@thy.proof(prime_above_hundred)
def _(ctx: ProofContext) -> None:
    ctx.exact(ctx.spec(ctx.thm(exists_prime_gt), numeral(100)))
