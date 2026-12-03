"""General Euler formula from independent series definitions (M16).

Run: uv run axw check examples/numbers/euler.py --policy extensional
π and exp(iπ)+1=0 are deliberately left for a later milestone.
"""

from axiomweave import Eq, ForAll, ProofContext, Prop, Theory, Var
from axiomweave.lib.numbers import complex as C
from axiomweave.lib.numbers import elementary as E
from axiomweave.lib.numbers import real as R

thy = Theory("examples.euler", imports=[E.elementary])
theta = Var("theta", R.Real)


@thy.theorem
def euler_formula() -> Prop:
    return ForAll(
        theta,
        Eq(
            E.exp(C.mul(C.i, C.of_real(theta))),
            C.add(C.of_real(E.cos(theta)), C.mul(C.i, C.of_real(E.sin(theta)))),
        ),
    )


@thy.proof(euler_formula)
def prove_euler(ctx: ProofContext) -> None:
    ctx.exact(ctx.thm(E.euler))


@thy.theorem
def imaginary_unit_squared() -> Prop:
    return Eq(C.mul(C.i, C.i), C.neg(C.one))


@thy.proof(imaginary_unit_squared)
def prove_i_squared(ctx: ProofContext) -> None:
    ctx.exact(ctx.thm(C.i_sq))
