"""Functions defined by primitive recursion (language-spec §14.10, §17).

Run with:  uv run axw check examples/arithmetic/functions.py

The defining equations of `fact` and `pow` unfold the functions; `norm_num`
then computes the remaining closed term.
"""

from axiomweave import Eq, Prop, Theory
from axiomweave.language.proof import ProofContext
from axiomweave.lib.arithmetic.functions import (
    fact,
    fact_succ,
    fact_zero,
    function,
    pow_succ,
    pow_zero,
    power,
)
from axiomweave.lib.arithmetic.peano import numeral

thy = Theory("examples.functions", imports=[function])


@thy.theorem
def fact_three() -> Prop:
    return Eq(fact(numeral(3)), numeral(6))


@thy.proof(fact_three)
def _prove_fact_three(ctx: ProofContext) -> None:
    for k in (2, 1, 0):  # 3! = 3 · 2!, 2! = 2 · 1!, 1! = 1 · 0!
        ctx.rewrite(ctx.spec(ctx.thm(fact_succ), numeral(k)))
    ctx.rewrite(ctx.thm(fact_zero))  # 0! = 1
    ctx.norm_num()  # 3 · (2 · (1 · 1)) = 6


@thy.theorem
def two_cubed() -> Prop:
    return Eq(power(numeral(2), numeral(3)), numeral(8))


@thy.proof(two_cubed)
def _prove_two_cubed(ctx: ProofContext) -> None:
    two = numeral(2)
    for k in (2, 1, 0):  # 2^(k+1) = 2^k · 2
        ctx.rewrite(ctx.spec(ctx.thm(pow_succ), two, numeral(k)))
    ctx.rewrite(ctx.spec(ctx.thm(pow_zero), two))
    ctx.norm_num()  # ((1 · 2) · 2) · 2 = 8
