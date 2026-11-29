"""Sort parameters (fragment L2S): prove a law once for every sort and use it at two sorts.

Run: uv run axw check examples/logic/polymorphism.py
"""

from axiomweave import Eq, ForAll, ProofContext, Prop, SortParam, Theory, Var

thy = Theory("examples.polymorphism")
U = thy.sort("U")
V = thy.sort("V")

A = SortParam("A")  # a sort parameter: the theorems below hold for every sort A
x, y, z = Var("x", A), Var("y", A), Var("z", A)
P = Prop.symbol("P", A)
Q = Prop.symbol("Q", A)


@thy.theorem
def eq_symm() -> Prop:
    return ForAll([x, y], Eq(x, y) >> Eq(y, x))


@thy.proof(eq_symm)
def _(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.exact(ctx.symm(ctx.intro()))


@thy.theorem
def all_and_left() -> Prop:
    return ForAll(x, P(x) & Q(x)) >> ForAll(x, P(x))


@thy.proof(all_and_left)
def _(ctx: ProofContext) -> None:
    ctx.auto()


u1, u2 = Var("u1", U), Var("u2", U)
v1, v2 = Var("v1", V), Var("v2", V)


@thy.theorem
def u_symm() -> Prop:
    return ForAll([u1, u2], Eq(u1, u2) >> Eq(u2, u1))


@thy.proof(u_symm)
def _(ctx: ProofContext) -> None:
    ctx.exact(ctx.thm(eq_symm, sorts={A: U}))  # the same law at sort U …


@thy.theorem
def v_symm() -> Prop:
    return ForAll([v1, v2], Eq(v1, v2) >> Eq(v2, v1))


@thy.proof(v_symm)
def _(ctx: ProofContext) -> None:
    ctx.exact(ctx.thm(eq_symm))  # … and at sort V, inferred from the goal
