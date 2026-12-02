"""Arithmetic notation and `ring` over the number systems (M12f, language-spec §23).

Run: uv run axw check examples/numbers/notation.py --policy extensional

This realizes README §4.2–4.3 with the supported API: terms of Nat, Int, Rat and Real take
`+`, `-`, `*`, `**`, `<`, `<=`, `>`, `>=` (Python ints become literals of the sort), `Eq` is
equality, and `ctx.ring()` proves ring identities in each number system from the library's
verified laws (SymPy, when installed, only pre-checks the goal). `ctx.linarith()` closes
goals that follow linearly from the hypotheses, with its own exact elimination.
"""

from axiomweave import Eq, ForAll, Implies, ProofContext, Prop, Theory, Var
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers import real as RE
from axiomweave.lib.numbers.integer import Int
from axiomweave.lib.numbers.rational import Rat
from axiomweave.lib.numbers.real import Real

thy = Theory("examples.notation", imports=[AN.analysis])

x, y = Var("x", Real), Var("y", Real)
i, j = Var("i", Int), Var("j", Int)
p = Var("p", Rat)


@thy.theorem
def square_nonnegative() -> Prop:
    """README §4.2–4.3: for every real x, x² ≥ 0."""
    return ForAll(x, x**2 >= 0)


@thy.proof(square_nonnegative)
def _prove_square_nonnegative(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.exact(ctx.spec(ctx.thm(AN.sq_nonneg), x0))


@thy.theorem
def sum_of_squares() -> Prop:
    """x² + y² ≥ 0."""
    return ForAll([x, y], x**2 + y**2 >= 0)


@thy.proof(sum_of_squares)
def _prove_sum_of_squares(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    first = ctx.spec(ctx.thm(AN.sq_nonneg), x0)
    second = ctx.spec(ctx.thm(AN.sq_nonneg), y0)
    both = ctx.spec(ctx.thm(RE.add_nonneg), x0**2, y0**2)
    ctx.exact(ctx.mp(ctx.mp(both, first), second))


@thy.theorem
def binomial() -> Prop:
    """(x + y)² = x² + 2xy + y² in the reals."""
    return ForAll([x, y], Eq((x + y) ** 2, x**2 + 2 * x * y + y**2))


@thy.proof(binomial)
def _prove_binomial(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.ring()


@thy.theorem
def difference_of_squares() -> Prop:
    """(i − j)(i + j) = i² − j² in the integers."""
    return ForAll([i, j], Eq((i - j) * (i + j), i**2 - j**2))


@thy.proof(difference_of_squares)
def _prove_difference_of_squares(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.ring()


@thy.theorem
def halves() -> Prop:
    """p/2 + p/2 = p in the rationals (rational literals are computed)."""
    return ForAll(p, Eq(p * Rat(1, 2) + p * Rat(1, 2), p))


@thy.proof(halves)
def _prove_halves(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.ring()


@thy.theorem
def real_literals() -> Prop:
    """3(x + 2) − 6 = x + x + x: integer literals of Real are numerals that ring computes."""
    return ForAll(x, Eq(3 * (x + 2) - 6, x + x + x))


@thy.proof(real_literals)
def _prove_real_literals(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.ring()


@thy.theorem
def average_between() -> Prop:
    """x < y gives x < (x + y)/2 < y, written without division: 2x < x + y < 2y."""
    return ForAll([x, y], Implies(x < y, (2 * x < x + y) & (x + y < 2 * y)))


@thy.proof(average_between)
def _prove_average_between(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.intro()
    ctx.split()
    ctx.linarith()
    ctx.linarith()


@thy.theorem
def two_constraints() -> Prop:
    """From i + j ≤ 10 and i − j ≤ 2 in the integers, 2i ≤ 12."""
    return ForAll([i, j], Implies(i + j <= 10, i - j <= 2, 2 * i <= 12))


@thy.proof(two_constraints)
def _prove_two_constraints(ctx: ProofContext) -> None:
    for _ in range(4):
        ctx.intro()
    ctx.linarith()


@thy.theorem
def square_bound() -> Prop:
    """Products are atoms for linarith: 0 ≤ x² and x² ≤ y give 0 ≤ y."""
    return ForAll([x, y], Implies(x**2 <= y, 0 <= y))


@thy.proof(square_bound)
def _prove_square_bound(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.intro()
    ctx.intro()
    ctx.linarith(using=[ctx.spec(ctx.thm(AN.sq_nonneg), x0)])
