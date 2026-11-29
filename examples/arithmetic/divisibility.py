"""Divisibility and division with remainder: the `dvd` abbreviation and arith.divisibility.

Run: uv run axw check examples/arithmetic/divisibility.py
"""

from axiomweave import Eq, Exists, ForAll, ProofContext, Prop, Theory, Var
from axiomweave.lib.arithmetic.divisibility import (
    divisibility,
    dvd,
    dvd_add,
    dvd_antisymm,
    dvd_mul_of_dvd,
    exists_div_mod,
    one_dvd,
)
from axiomweave.lib.arithmetic.order import lt
from axiomweave.lib.arithmetic.peano import Nat, add, mul, numeral, succ, succ_ne_zero, zero

thy = Theory("examples.divisibility", imports=[divisibility])
a, b, c, m, n, q, r = (Var(name, Nat) for name in ("a", "b", "c", "m", "n", "q", "r"))
one, two = numeral(1), numeral(2)


@thy.theorem
def dvd_linear() -> Prop:
    return ForAll([a, m, n, b, c], dvd(a, m) >> (dvd(a, n) >> dvd(a, add(mul(m, b), mul(n, c)))))


@thy.proof(dvd_linear)
def _(ctx: ProofContext) -> None:
    a0, m0, n0, b0, c0 = (ctx.intro() for _ in range(5))
    h1, h2 = ctx.intro(), ctx.intro()
    first = ctx.mp(ctx.spec(ctx.thm(dvd_mul_of_dvd), a0, m0, b0), h1)  # a ∣ m · b
    second = ctx.mp(ctx.spec(ctx.thm(dvd_mul_of_dvd), a0, n0, c0), h2)  # a ∣ n · c
    law = ctx.spec(ctx.thm(dvd_add), a0, mul(m0, b0), mul(n0, c0))
    ctx.exact(ctx.mp(ctx.mp(law, first), second))


@thy.theorem
def dvd_one() -> Prop:
    return ForAll(n, dvd(n, one) >> Eq(n, one))


@thy.proof(dvd_one)
def _(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    h = ctx.intro()
    ctx.exact(
        ctx.mp(ctx.mp(ctx.spec(ctx.thm(dvd_antisymm), n0, one), h), ctx.spec(ctx.thm(one_dvd), n0))
    )


@thy.theorem
def halves() -> Prop:
    return ForAll(n, Exists(q, Exists(r, Eq(add(mul(two, q), r), n) & lt(r, two))))


@thy.proof(halves)
def _(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    two_ne_zero = ctx.spec(ctx.thm(succ_ne_zero), succ(zero))  # 2 ≠ 0
    ctx.exact(ctx.mp(ctx.spec(ctx.thm(exists_div_mod), n0, two), two_ne_zero))
