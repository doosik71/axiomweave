"""The standard theory `hol.choice`: unique choice (logic-spec §20.6, kernel-spec §21.3).

Unique choice holds in every topos and is independent of `classical.em`. Recursors of
fragment L5 (`ind_rec`, `nat_rec`) depend on this axiom, which is part of
`EXTENSIONAL_AXIOMS`. The existing `hol` theory is left unchanged.
"""

from axiomweave import Eq, Exists, ForAll, Fun, Prop, SortParam, Theory, Var

choice = Theory("hol.choice")

A, B = SortParam("A"), SortParam("B")
R = Var("R", Fun(A, B, Prop))
x = Var("x", A)
y, z = Var("y", B), Var("z", B)
f = Var("f", Fun(A, B))


@choice.axiom
def unique_choice() -> Prop:
    return ForAll(
        R,
        ForAll(x, Exists(y, R(x, y) & ForAll(z, R(x, z) >> Eq(z, y))))
        >> Exists(f, ForAll(x, R(x, f(x)))),
    )
