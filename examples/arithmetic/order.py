"""Order on the natural numbers: the `le`/`lt` abbreviations and the arith.order library.

Run: uv run axw check examples/arithmetic/order.py
"""

from axiomweave import Eq, ForAll, ProofContext, Prop, Theory, Var
from axiomweave.lib.arithmetic.order import (
    add_le_add_left,
    add_le_add_right,
    le,
    le_lt_or_eq,
    le_trans,
    lt,
    lt_or_ge,
    order,
)
from axiomweave.lib.arithmetic.peano import Nat, add, succ

thy = Theory("examples.order", imports=[order])
a, b, c, d, m, n = (Var(name, Nat) for name in ("a", "b", "c", "d", "m", "n"))


@thy.theorem
def two_steps() -> Prop:
    return ForAll(n, le(n, succ(succ(n))))


@thy.proof(two_steps)
def _(ctx: ProofContext) -> None:
    ctx.prove()  # found automatically (an induction plan with arith lemmas)


@thy.theorem
def add_mono() -> Prop:
    return ForAll([a, b, c, d], le(a, b) >> (le(c, d) >> le(add(a, c), add(b, d))))


@thy.proof(add_mono)
def _(ctx: ProofContext) -> None:
    a0, b0, c0, d0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    first = ctx.mp(ctx.spec(ctx.thm(add_le_add_right), c0, a0, b0), h1)  # a + c ≤ b + c
    second = ctx.mp(ctx.spec(ctx.thm(add_le_add_left), b0, c0, d0), h2)  # b + c ≤ b + d
    law = ctx.spec(ctx.thm(le_trans), add(a0, c0), add(b0, c0), add(b0, d0))
    ctx.exact(ctx.mp(ctx.mp(law, first), second))


@thy.theorem
def trichotomy() -> Prop:
    return ForAll([m, n], lt(m, n) | (Eq(m, n) | lt(n, m)))


@thy.proof(trichotomy)
def _(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    below, above = ctx.cases(ctx.spec(ctx.thm(lt_or_ge), m0, n0))
    with ctx.focus():  # m < n
        ctx.left()
        ctx.exact(below)
    with ctx.focus():  # n ≤ m: n < m or n = m
        strict, same = ctx.cases(ctx.mp(ctx.spec(ctx.thm(le_lt_or_eq), n0, m0), above))
        with ctx.focus():
            ctx.right()
            ctx.right()
            ctx.exact(strict)
        with ctx.focus():
            ctx.right()
            ctx.left()
            ctx.exact(ctx.symm(same))
