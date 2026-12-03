"""Algebraic structures: general theorems and their instances (M13, language-spec §24).

Run: uv run axw check examples/algebra/structures.py --policy extensional

A structure is a predicate on explicit operations (`is_group(mul, one, inv)`), and a
theorem about it is a schema over the carrier A. `ctx.ring(using=h)` proves identities in
any commutative ring from its hypothesis h. The number systems are instances
(`alg.instances`), so a general theorem applies to Int, Rat and Real by instantiation.
"""

from axiomweave import Eq, ForAll, ProofContext, Prop, SortParam, Theory, Var
from axiomweave.lib.algebra import field as FL
from axiomweave.lib.algebra import group as GR
from axiomweave.lib.algebra.instances import INT, REAL, instances, int_comm_ring, real_ordered_field
from axiomweave.lib.algebra.structures import CommRing, Group, lt
from axiomweave.lib.numbers import integer as I
from axiomweave.lib.numbers import real as RE
from axiomweave.lib.numbers.quotient import chain, congr_args

thy = Theory("examples.algebra", imports=[instances])

A = SortParam("A")
G = Group.over(A)
R = CommRing.over(A)
a, b = Var("a", A), Var("b", A)


@thy.theorem
def square_of_sum() -> Prop:
    """(a + b)² = a² + 2ab + b² in every commutative ring."""
    add, mul = R.add, R.mul
    left = mul(add(a, b), add(a, b))
    right = add(add(mul(a, a), add(mul(a, b), mul(a, b))), mul(b, b))
    return R.forall(ForAll([a, b], Eq(left, right)))


@thy.proof(square_of_sum)
def _prove_square_of_sum(ctx: ProofContext) -> None:
    for _ in R.ops:
        ctx.intro()
    h = ctx.intro()
    ctx.intro()
    ctx.intro()
    ctx.ring(using=h)


@thy.theorem
def involutive_group_is_commutative() -> Prop:
    """A group in which every element is its own inverse (x·x = 1) is commutative."""
    x = Var("x", A)
    squares = ForAll(x, Eq(G.mul(x, x), G.one))
    return G.forall(squares >> ForAll([a, b], Eq(G.mul(a, b), G.mul(b, a))))


@thy.proof(involutive_group_is_commutative)
def _prove_involutive_group_is_commutative(ctx: ProofContext) -> None:
    mul, one, inv = ctx.intro(), ctx.intro(), ctx.intro()
    h = ctx.intro()
    squares = ctx.intro()
    a0, b0 = ctx.intro(), ctx.intro()
    g = Group(A, mul, one, inv)

    def self_inverse(t: object) -> object:
        """t = t⁻¹ from t·t = 1 (uniqueness of the inverse)."""
        return ctx.mp(g.use(ctx, GR.inv_unique, h, t, t), ctx.spec(squares, t))

    ab = mul(a0, b0)
    both = congr_args(
        ctx, mul, (inv(b0), inv(a0)), (ctx.symm(self_inverse(b0)), ctx.symm(self_inverse(a0)))
    )
    ctx.exact(chain(ctx, self_inverse(ab), g.use(ctx, GR.mul_inv_rev, h, a0, b0), both))


@thy.theorem
def int_square_of_sum() -> Prop:
    """The general theorem at the integers."""
    i, j = Var("i", I.Int), Var("j", I.Int)
    left = (i + j) * (i + j)
    right = (i * i + (i * j + i * j)) + j * j
    return ForAll([i, j], Eq(left, right))


@thy.proof(int_square_of_sum)
def _prove_int_square_of_sum(ctx: ProofContext) -> None:
    i0, j0 = ctx.intro(), ctx.intro()
    ctx.exact(INT.ring.use(ctx, square_of_sum, ctx.thm(int_comm_ring), i0, j0))


@thy.theorem
def real_inv_pos() -> Prop:
    """0 < x → 0 < x⁻¹ in the reals, from the ordered-field theorem `inv_pos`."""
    x = Var("x", RE.Real)
    le = REAL.le
    return ForAll(x, lt(le, REAL.zero, x) >> lt(le, REAL.zero, RE.inv(x)))


@thy.proof(real_inv_pos)
def _prove_real_inv_pos(ctx: ProofContext) -> None:
    ctx.exact(REAL.use(ctx, FL.inv_pos, ctx.thm(real_ordered_field)))


@thy.theorem
def real_ring_identity() -> Prop:
    """`ring` with the instance as hypothesis (the general prover at Real)."""
    x, y = Var("x", RE.Real), Var("y", RE.Real)
    return ForAll([x, y], Eq((x - y) * (x + y), x * x - y * y))


@thy.proof(real_ring_identity)
def _prove_real_ring_identity(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.ring(using=ctx.thm(real_ordered_field))
