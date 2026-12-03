"""The number systems and function composition as instances of the structures
(`alg.instances`, M13, language-spec §24.5).

The number theories are imported, not changed, so their certificates and hashes stay
as they are. Each instance is proved conjunct by conjunct from the laws the number
library already has; only the left inverse −x + x = 0 and the monotonicity
x ≤ y → x + z ≤ y + z (the libraries state z + x ≤ z + y) take a short proof. The
theory needs the extensional policy (`num.rat`, `num.real` and `fun_monoid` use
`hol.funext` or `hol.propext`).
"""

from collections.abc import Callable, Sequence
from types import ModuleType

from axiomweave import Eq, Exists, ForAll, Fun, Lam, Prop, SortParam, Theory, Var
from axiomweave.language.proof import ProofContext
from axiomweave.lib.algebra.field import field
from axiomweave.lib.algebra.structures import (
    CommSemiring,
    Monoid,
    OrderedField,
    OrderedRing,
)
from axiomweave.lib.arithmetic import peano
from axiomweave.lib.hol import function as fn
from axiomweave.lib.numbers import integer, rational, real

instances = Theory(
    "alg.instances", imports=[field, integer.integer, rational.rational, real.real, fn.function]
)

A = SortParam("A")

NAT = CommSemiring(peano.Nat, peano.add, peano.mul, peano.zero, peano.succ(peano.zero))
INT = OrderedRing(
    integer.Int, integer.add, integer.mul, integer.zero, integer.one, integer.neg, integer.le
)
RAT = OrderedField(
    rational.Rat,
    rational.add,
    rational.mul,
    rational.zero,
    rational.one,
    rational.neg,
    rational.inv,
    rational.le,
)
REAL = OrderedField(real.Real, real.add, real.mul, real.zero, real.one, real.neg, real.inv, real.le)


def _laws(module: ModuleType, names: Sequence[str]) -> list[object]:
    return [getattr(module, name) for name in names]


_SEMIRING = (
    "add_assoc",
    "zero_add",
    "add_zero",
    "add_comm",
    "mul_assoc",
    "one_mul",
    "mul_one",
    "mul_comm",
    "mul_add",
    "zero_mul",
)
_RING = (*_SEMIRING[:-1], "add_neg")
_FIELD = ("zero_ne_one", "mul_inv")
_ORDER = ("le_refl", "le_antisymm", "le_trans", "le_total", "mul_nonneg")


def _conjuncts(
    ctx: ProofContext,
    theorems: Sequence[object],
    other: Callable[[ProofContext, Prop], None],
) -> None:
    """Prove the goal by splitting conjunctions; a part that is the statement of one of
    `theorems` is closed by it, any other leaf by `other`."""
    facts = [ctx.thm(theorem) for theorem in theorems]

    def close() -> None:
        target = ctx._current().target
        for fact in facts:
            if fact.prop == target:
                ctx.exact(fact)
                return
        if target.tag == "and":
            ctx.split()
            close()
            close()
            return
        other(ctx, target)

    close()


def _number_leaf(module: ModuleType) -> Callable[[ProofContext, Prop], None]:
    """The two conjuncts that are not library statements: −x + x = 0 (by `ring`) and
    x ≤ y → x + z ≤ y + z (from the library's z + x ≤ z + y)."""

    def other(ctx: ProofContext, target: Prop) -> None:
        if target.tag == "forall" and target.body.tag == "eq":
            ctx.intro()
            ctx.ring()
            return
        x, y, z = ctx.intro(), ctx.intro(), ctx.intro()
        below = ctx.intro()
        shifted = ctx.mp(ctx.spec(ctx.thm(module.add_le_add_left), x, y, z), below)
        add = module.add
        ctx.rewrite(ctx.ring_eq(add(x, z), add(z, x)))
        ctx.rewrite(ctx.ring_eq(add(y, z), add(z, y)))
        ctx.exact(shifted)

    return other


def _no_other(ctx: ProofContext, target: Prop) -> None:
    raise AssertionError(f"no library law states {target}")


# --- natural numbers -------------------------------------------------------------------


@instances.theorem
def nat_comm_semiring() -> Prop:
    return NAT.holds


@instances.proof(nat_comm_semiring)
def _prove_nat_comm_semiring(ctx: ProofContext) -> None:
    _conjuncts(ctx, _laws(peano, _SEMIRING), _no_other)


# --- integers --------------------------------------------------------------------------


@instances.theorem
def int_comm_ring() -> Prop:
    return INT.ring.holds


@instances.proof(int_comm_ring)
def _prove_int_comm_ring(ctx: ProofContext) -> None:
    _conjuncts(ctx, _laws(integer, _RING), _number_leaf(integer))


@instances.theorem
def int_ordered_ring() -> Prop:
    return INT.holds


@instances.proof(int_ordered_ring)
def _prove_int_ordered_ring(ctx: ProofContext) -> None:
    theorems = [int_comm_ring, *_laws(integer, _ORDER)]
    _conjuncts(ctx, theorems, _number_leaf(integer))


# --- rationals -------------------------------------------------------------------------


@instances.theorem
def rat_field() -> Prop:
    return RAT.field.holds


@instances.proof(rat_field)
def _prove_rat_field(ctx: ProofContext) -> None:
    _conjuncts(ctx, _laws(rational, (*_RING, *_FIELD)), _number_leaf(rational))


@instances.theorem
def rat_ordered_field() -> Prop:
    return RAT.holds


@instances.proof(rat_ordered_field)
def _prove_rat_ordered_field(ctx: ProofContext) -> None:
    theorems = [rat_field, *_laws(rational, _ORDER)]
    _conjuncts(ctx, theorems, _number_leaf(rational))


# --- reals -----------------------------------------------------------------------------


@instances.theorem
def real_field() -> Prop:
    return REAL.field.holds


@instances.proof(real_field)
def _prove_real_field(ctx: ProofContext) -> None:
    _conjuncts(ctx, _laws(real, (*_RING, *_FIELD)), _number_leaf(real))


@instances.theorem
def real_ordered_field() -> Prop:
    return REAL.holds


@instances.proof(real_ordered_field)
def _prove_real_ordered_field(ctx: ProofContext) -> None:
    theorems = [real_field, *_laws(real, _ORDER)]
    _conjuncts(ctx, theorems, _number_leaf(real))


# --- functions under composition -------------------------------------------------------

_g, _h = Var("g", Fun(A, A)), Var("h", Fun(A, A))
COMP = Monoid(Fun(A, A), Lam([_g, _h], fn.comp(_g, _h)), fn.id_(A))


@instances.theorem
def fun_monoid() -> Prop:
    """Functions A → A form a monoid under composition (id ∘ f = f uses funext)."""
    return COMP.holds


@instances.proof(fun_monoid)
def _prove_fun_monoid(ctx: ProofContext) -> None:
    ctx.split()
    ctx.split()
    for _ in range(3):
        ctx.intro()
    ctx.rfl()  # both sides are λx. f(g(h(x)))
    ctx.exact(ctx.thm(fn.id_comp, sorts={"A": A, "B": A}))
    ctx.exact(ctx.thm(fn.comp_id, sorts={"A": A, "B": A}))


@instances.theorem
def bijective_of_unit() -> Prop:
    """A unit of the composition monoid is bijective. The converse needs the inverse as a
    function, which a choice principle would give (language-spec §24.5)."""
    f, k = Var("f", Fun(A, A)), Var("k", Fun(A, A))
    mul, one = COMP.mul, COMP.one
    unit = Exists(k, Eq(mul(f, k), one) & Eq(mul(k, f), one))
    return ForAll(f, unit >> fn.bijective(f))


@instances.proof(bijective_of_unit)
def _prove_bijective_of_unit(ctx: ProofContext) -> None:
    f0 = ctx.intro()
    unit = ctx.intro()
    k0, both = ctx.obtain(unit)
    x = Var("x", A)
    z = Var("_z", Fun(A, A))
    left = ctx.have(ForAll(x, Eq(k0(f0(x)), x)))
    x0 = ctx.intro()
    ctx.exact(ctx.congr(ctx.and_right(both), (z, z(x0))))  # (k ∘ f) x = id x
    right = ctx.have(ForAll(x, Eq(f0(k0(x)), x)))
    x0 = ctx.intro()
    ctx.exact(ctx.congr(ctx.and_left(both), (z, z(x0))))
    inverse = ctx.spec(ctx.thm(fn.bijective_of_inverse, sorts={"A": A, "B": A}), f0, k0)
    ctx.exact(ctx.mp(inverse, ctx.and_intro(left, right)))
