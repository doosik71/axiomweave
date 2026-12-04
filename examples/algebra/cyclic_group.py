"""Finite cyclic group C2 and its left-multiplication group action (M19).

Run: uv run axw check examples/algebra/cyclic_group.py --policy extensional
"""

from contextlib import suppress

from axiomweave import Eq, ForAll, Lam, ProofContext, Prop, Term, Theory, Var
from axiomweave.errors import TacticError
from axiomweave.lib.algebra import action as ACT
from axiomweave.lib.algebra import binomial as BN
from axiomweave.lib.algebra.structures import is_comm_group, is_group, is_subgroup
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.hol.relation import is_equivalence

thy = Theory("examples.cyclic_group", imports=[ACT.action])

C2 = thy.inductive("C2", [], [("e", ()), ("a", ())])
C2S = C2
e_el = C2.e()
a_el = C2.a()

c2_mul = thy.define_ind(
    "c2_mul",
    [C2S, C2S],
    C2S,
    {
        "e": lambda y: y,
        "a": lambda y: C2.rec[C2S](a_el, e_el, y),
    },
    on=0,
)
c2_inv = thy.define("c2_inv", [C2S], C2S, lambda x: x)

x, y, z = Var("x", C2S), Var("y", C2S), Var("z", C2S)


def _as_term(v: object) -> Term:
    assert isinstance(v, Term)
    return v


@thy.theorem
def c2_mul_e() -> Prop:
    return ForAll(y, Eq(c2_mul(e_el, y), y))


@thy.proof(c2_mul_e)
def _prove_c2_mul_e(ctx: ProofContext) -> None:
    y0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(c2_mul), e_el, y0))
    ctx.exact(ctx.spec(ctx.thm(C2.rec_law("e"), sorts={"R": C2S}), y0, C2.rec[C2S](a_el, e_el, y0)))


@thy.theorem
def c2_mul_a_e() -> Prop:
    return Eq(c2_mul(a_el, e_el), a_el)


@thy.proof(c2_mul_a_e)
def _prove_c2_mul_a_e(ctx: ProofContext) -> None:
    ctx.rewrite(ctx.spec(ctx.thm(c2_mul), a_el, e_el))
    ctx.rewrite(
        ctx.spec(ctx.thm(C2.rec_law("a"), sorts={"R": C2S}), e_el, C2.rec[C2S](a_el, e_el, e_el))
    )
    ctx.exact(ctx.spec(ctx.thm(C2.rec_law("e"), sorts={"R": C2S}), a_el, e_el))


@thy.theorem
def c2_mul_a_a() -> Prop:
    return Eq(c2_mul(a_el, a_el), e_el)


@thy.proof(c2_mul_a_a)
def _prove_c2_mul_a_a(ctx: ProofContext) -> None:
    ctx.rewrite(ctx.spec(ctx.thm(c2_mul), a_el, a_el))
    ctx.rewrite(
        ctx.spec(ctx.thm(C2.rec_law("a"), sorts={"R": C2S}), a_el, C2.rec[C2S](a_el, e_el, a_el))
    )
    ctx.exact(ctx.spec(ctx.thm(C2.rec_law("a"), sorts={"R": C2S}), a_el, e_el))


@thy.theorem
def c2_is_group() -> Prop:
    return is_group(Lam([x, y], c2_mul(x, y)), e_el, Lam(x, c2_inv(x)))


@thy.proof(c2_is_group)
def _prove_c2_is_group(ctx: ProofContext) -> None:
    def _simp() -> None:
        for _ in range(4):
            for thm in (c2_mul_a_e, c2_mul_a_a):
                with suppress(TacticError):
                    ctx.rewrite(ctx.thm(thm))
            for v in (e_el, a_el):
                with suppress(TacticError):
                    ctx.rewrite(ctx.spec(ctx.thm(c2_mul_e), v))

    ctx.split()
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.split()
            with ctx.focus():
                ctx.split()
                with ctx.focus():  # assoc
                    ctx.induction()
                    with ctx.focus():
                        y0, z0 = ctx.intro(), ctx.intro()
                        ctx.rewrite(ctx.spec(ctx.thm(c2_mul_e), y0))
                        ctx.rewrite(ctx.spec(ctx.thm(c2_mul_e), c2_mul(y0, z0)))
                        ctx.rfl()
                    with ctx.focus():
                        ctx.induction()
                        with ctx.focus():
                            ctx.induction()
                            with ctx.focus():
                                _simp()
                                ctx.rfl()
                            with ctx.focus():
                                _simp()
                                ctx.rfl()
                        with ctx.focus():
                            ctx.induction()
                            with ctx.focus():
                                _simp()
                                ctx.rfl()
                            with ctx.focus():
                                _simp()
                                ctx.rfl()
                with ctx.focus():  # one_mul
                    ctx.exact(ctx.thm(c2_mul_e))
            with ctx.focus():  # mul_one
                ctx.induction()
                with ctx.focus():
                    ctx.exact(ctx.spec(ctx.thm(c2_mul_e), e_el))
                with ctx.focus():
                    ctx.exact(ctx.thm(c2_mul_a_e))
        with ctx.focus():  # inv_mul_cancel
            ctx.induction()
            with ctx.focus():
                ctx.rewrite(ctx.spec(ctx.thm(c2_inv), e_el))
                ctx.exact(ctx.spec(ctx.thm(c2_mul_e), e_el))
            with ctx.focus():
                ctx.rewrite(ctx.spec(ctx.thm(c2_inv), a_el))
                ctx.exact(ctx.thm(c2_mul_a_a))
    with ctx.focus():  # mul_inv_cancel
        ctx.induction()
        with ctx.focus():
            ctx.rewrite(ctx.spec(ctx.thm(c2_inv), e_el))
            ctx.exact(ctx.spec(ctx.thm(c2_mul_e), e_el))
        with ctx.focus():
            ctx.rewrite(ctx.spec(ctx.thm(c2_inv), a_el))
            ctx.exact(ctx.thm(c2_mul_a_a))


@thy.theorem
def c2_is_cyclic() -> Prop:
    return ACT.is_cyclic(Lam([x, y], c2_mul(x, y)), e_el, Lam(x, c2_inv(x)))


@thy.proof(c2_is_cyclic)
def _prove_c2_is_cyclic(ctx: ProofContext) -> None:
    mul_l = Lam([x, y], c2_mul(x, y))
    ctx.exists(a_el)
    ctx.induction()
    with ctx.focus():  # e = a^0
        ctx.exists(N.zero)
        ctx.left()
        ctx.exact(ctx.symm(ctx.spec(ctx.thm(BN.cpow_zero, sorts={BN.A: C2S}), mul_l, e_el, a_el)))
    with ctx.focus():  # a = a^1
        ctx.exists(N.succ(N.zero))
        ctx.left()
        ctx.rewrite(ctx.spec(ctx.thm(BN.cpow_succ, sorts={BN.A: C2S}), mul_l, e_el, a_el, N.zero))
        ctx.rewrite(ctx.spec(ctx.thm(BN.cpow_zero, sorts={BN.A: C2S}), mul_l, e_el, a_el))
        ctx.exact(ctx.symm(ctx.thm(c2_mul_a_e)))


@thy.theorem
def c2_is_comm_group() -> Prop:
    """Abelianness of C2 derived directly from `alg.action.cyclic_is_comm_group`."""
    return is_comm_group(Lam([x, y], c2_mul(x, y)), e_el, Lam(x, c2_inv(x)))


@thy.proof(c2_is_comm_group)
def _prove_c2_is_comm_group(ctx: ProofContext) -> None:
    mul_l = Lam([x, y], c2_mul(x, y))
    inv_l = Lam(x, c2_inv(x))
    ctx.exact(
        ctx.mp(
            ctx.mp(
                ctx.spec(ctx.thm(ACT.cyclic_is_comm_group, sorts={ACT.A: C2S}), mul_l, e_el, inv_l),
                ctx.thm(c2_is_group),
            ),
            ctx.thm(c2_is_cyclic),
        )
    )


@thy.theorem
def c2_left_mul_orbit_equiv() -> Prop:
    return is_equivalence(ACT.orbit_rel(Lam([x, y], c2_mul(x, y))))


@thy.proof(c2_left_mul_orbit_equiv)
def _prove_c2_left_mul_orbit_equiv(ctx: ProofContext) -> None:
    mul_l = Lam([x, y], c2_mul(x, y))
    inv_l = Lam(x, c2_inv(x))
    h_act = ctx.mp(
        ctx.spec(ctx.thm(ACT.action_left_mul_is_action, sorts={ACT.A: C2S}), mul_l, e_el, inv_l),
        ctx.thm(c2_is_group),
    )
    ctx.exact(
        ctx.mp(
            ctx.spec(
                ctx.mp(
                    ctx.spec(
                        ctx.thm(ACT.orbit_rel_equiv, sorts={ACT.A: C2S, ACT.X: C2S}),
                        mul_l,
                        e_el,
                        inv_l,
                    ),
                    ctx.thm(c2_is_group),
                ),
                mul_l,
            ),
            h_act,
        )
    )


@thy.theorem
def c2_stabilizer_subgroup() -> Prop:
    return is_subgroup(
        Lam([x, y], c2_mul(x, y)),
        e_el,
        Lam(x, c2_inv(x)),
        ACT.stabilizer(Lam([x, y], c2_mul(x, y)), e_el),
    )


@thy.proof(c2_stabilizer_subgroup)
def _prove_c2_stabilizer_subgroup(ctx: ProofContext) -> None:
    mul_l = Lam([x, y], c2_mul(x, y))
    inv_l = Lam(x, c2_inv(x))
    h_act = ctx.mp(
        ctx.spec(ctx.thm(ACT.action_left_mul_is_action, sorts={ACT.A: C2S}), mul_l, e_el, inv_l),
        ctx.thm(c2_is_group),
    )
    ctx.exact(
        ctx.mp(
            ctx.spec(
                ctx.mp(
                    ctx.spec(
                        ctx.thm(ACT.stabilizer_subgroup, sorts={ACT.A: C2S, ACT.X: C2S}),
                        mul_l,
                        e_el,
                        inv_l,
                    ),
                    ctx.thm(c2_is_group),
                ),
                mul_l,
                e_el,
            ),
            h_act,
        )
    )
