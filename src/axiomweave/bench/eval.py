"""The evaluation suite (ai-spec §8.2): the theorems of the M9 library theories.

These theorems were not used to tune `ctx.prove()`. Each problem imports the
theorem's theory but hides, from the lemma candidates, the theorem itself and the
later theorems of that theory, so the search knows what the library proof knew.
Results on this suite are reported, never used to adjust heuristics.
"""

from axiomweave.bench.core import Problem
from axiomweave.core.expressions import Prop
from axiomweave.language.theory import Theorem, Theory


def _theories() -> tuple[Theory, ...]:
    from axiomweave.lib.arithmetic.congruence import congruence
    from axiomweave.lib.arithmetic.factor import factor
    from axiomweave.lib.arithmetic.fta import fta
    from axiomweave.lib.arithmetic.gcd import gcd_theory
    from axiomweave.lib.arithmetic.modular import mod_theory
    from axiomweave.lib.arithmetic.number import number
    from axiomweave.lib.arithmetic.sums import sum_theory

    return (mod_theory, gcd_theory, congruence, sum_theory, number, factor, fta)


def _statement(prop: Prop) -> object:
    def statement() -> Prop:
        return prop

    return statement


def eval_problems() -> tuple[Problem, ...]:
    problems: list[Problem] = []
    for theory in _theories():
        own = [d for d in theory._declarations if isinstance(d, Theorem)]
        tag = theory.name.rsplit(".", 1)[-1]
        for index, theorem in enumerate(own):
            problems.append(
                Problem(
                    name=f"{tag}.{theorem.name.rsplit('.', 1)[-1]}",
                    category=theory.name,
                    statement=_statement(theorem.statement),  # type: ignore[arg-type]
                    expected="provable",
                    imports=(theory,),
                    reference=theorem._proof,
                    hidden=frozenset(t.name for t in own[index:]),
                )
            )
    return tuple(problems)
