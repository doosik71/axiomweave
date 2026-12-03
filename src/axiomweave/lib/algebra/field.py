"""Fields, ordered commutative rings and ordered fields (`alg.field`, M13, language-spec
§24.4).

The inverse is a total function constrained only away from zero: x ≠ 0 → x·x⁻¹ = 1
(the value at zero is free, so `num.rat` and `num.real` with 1/0 = 0 are instances).
Ring identities in the proofs are closed by `ctx.ring_eq(…, using=h)`. Only
`mul_eq_zero` uses `classical.em`; the other theorems use no axiom.
"""

from axiomweave import Eq, ForAll, Iff, Not, Prop, SortParam, Term, Theory, Var
from axiomweave.core.expressions import Sort
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.algebra.ring import ring
from axiomweave.lib.algebra.structures import (
    Field,
    OrderedField,
    OrderedRing,
    Structure,
    div,
    is_ordered_ring,
    lt,
)
from axiomweave.lib.logic.classical import P as EM_P
from axiomweave.lib.logic.classical import classical, em
from axiomweave.lib.numbers.quotient import chain, congr_args

field = Theory("alg.field", imports=[ring, classical])

A = SortParam("A")
a, b, c, d = (Var(name, A) for name in ("a", "b", "c", "d"))
F = Field.over(A)
OR = OrderedRing.over(A)
OF = OrderedField.over(A)


def _open[S_: Structure](ctx: ProofContext, cls: type[S_], carrier: Sort = A) -> tuple[S_, Fact]:
    ops = [ctx.intro() for _ in cls.names]
    return cls(carrier, *ops), ctx.intro()


def _get(ctx: ProofContext, h: Fact, path: str) -> Fact:
    for step in path:
        h = ctx.and_left(h) if step == "l" else ctx.and_right(h)
    return h


def _ne(x: Term, y: Term) -> Prop:
    return Not(Eq(x, y))


# --- fields ----------------------------------------------------------------------------


class _Field:
    """Steps in a field s with hypothesis h."""

    def __init__(self, ctx: ProofContext, s: Field, h: Fact) -> None:
        self.ctx, self.s, self.h = ctx, s, h

    def eq(self, t: Term, u: Term) -> Fact:
        return self.ctx.ring_eq(t, u, using=self.h)

    def inv_law(self, x: Term, nonzero: Fact) -> Fact:
        """x·x⁻¹ = 1."""
        return self.ctx.mp(self.ctx.spec(_get(self.ctx, self.h, "rr"), x), nonzero)

    def law(self, theorem: object, *terms: Term) -> Fact:
        return self.s.use(self.ctx, theorem, self.h, *terms)

    def mul_left(self, x: Term, fact: Fact) -> Fact:
        """x·t = x·u from t = u."""
        t, _ = fact.prop.sides
        return congr_args(self.ctx, self.s.mul, (x, t), (self.ctx.refl(x), fact))

    def mul_right(self, fact: Fact, y: Term) -> Fact:
        t, _ = fact.prop.sides
        return congr_args(self.ctx, self.s.mul, (t, y), (fact, self.ctx.refl(y)))

    def absurd(self, one_is_zero: Fact) -> Fact:
        """⊥ from 1 = 0."""
        return self.ctx.mp(_get(self.ctx, self.h, "rl"), self.ctx.symm(one_is_zero))


@field.theorem
def zero_ne_one() -> Prop:
    return F.forall(_ne(F.zero, F.one))


@field.proof(zero_ne_one)
def _prove_zero_ne_one(ctx: ProofContext) -> None:
    _, h = _open(ctx, Field)
    ctx.exact(_get(ctx, h, "rl"))


@field.theorem
def mul_inv_cancel() -> Prop:
    return F.forall(ForAll(a, _ne(a, F.zero) >> Eq(F.mul(a, F.inv(a)), F.one)))


@field.proof(mul_inv_cancel)
def _prove_mul_inv_cancel(ctx: ProofContext) -> None:
    _, h = _open(ctx, Field)
    ctx.exact(_get(ctx, h, "rr"))


@field.theorem
def inv_mul_cancel() -> Prop:
    return F.forall(ForAll(a, _ne(a, F.zero) >> Eq(F.mul(F.inv(a), a), F.one)))


@field.proof(inv_mul_cancel)
def _prove_inv_mul_cancel(ctx: ProofContext) -> None:
    s, h = _open(ctx, Field)
    fl = _Field(ctx, s, h)
    a0 = ctx.intro()
    nonzero = ctx.intro()
    i = s.inv(a0)
    ctx.exact(ctx.trans(fl.eq(s.mul(i, a0), s.mul(a0, i)), fl.inv_law(a0, nonzero)))


@field.theorem
def eq_zero_of_mul() -> Prop:
    """a ≠ 0 and a·b = 0 give b = 0."""
    statement = _ne(a, F.zero) >> (Eq(F.mul(a, b), F.zero) >> Eq(b, F.zero))
    return F.forall(ForAll([a, b], statement))


@field.proof(eq_zero_of_mul)
def _prove_eq_zero_of_mul(ctx: ProofContext) -> None:
    s, h = _open(ctx, Field)
    fl = _Field(ctx, s, h)
    a0, b0 = ctx.intro(), ctx.intro()
    nonzero, product = ctx.intro(), ctx.intro()
    mul, one, zero = s.mul, s.one, s.zero
    i = s.inv(a0)
    unit = ctx.mp(fl.law(inv_mul_cancel, a0), nonzero)  # a⁻¹·a = 1
    ctx.exact(
        chain(
            ctx,
            fl.eq(b0, mul(one, b0)),
            fl.mul_right(ctx.symm(unit), b0),
            fl.eq(mul(mul(i, a0), b0), mul(i, mul(a0, b0))),
            fl.mul_left(i, product),
            fl.eq(mul(i, zero), zero),
        )
    )


@field.theorem
def mul_ne_zero() -> Prop:
    """No zero divisors: a ≠ 0 and b ≠ 0 give a·b ≠ 0."""
    statement = _ne(a, F.zero) >> (_ne(b, F.zero) >> _ne(F.mul(a, b), F.zero))
    return F.forall(ForAll([a, b], statement))


@field.proof(mul_ne_zero)
def _prove_mul_ne_zero(ctx: ProofContext) -> None:
    s, h = _open(ctx, Field)
    a0, b0 = ctx.intro(), ctx.intro()
    ha, hb = ctx.intro(), ctx.intro()
    product = ctx.intro()
    zero_b = ctx.mp(ctx.mp(_Field(ctx, s, h).law(eq_zero_of_mul, a0, b0), ha), product)
    ctx.exact(ctx.mp(hb, zero_b))


@field.theorem
def mul_eq_zero() -> Prop:
    """a·b = 0 → a = 0 ∨ b = 0 (classical.em)."""
    statement = Eq(F.mul(a, b), F.zero) >> (Eq(a, F.zero) | Eq(b, F.zero))
    return F.forall(ForAll([a, b], statement))


@field.proof(mul_eq_zero)
def _prove_mul_eq_zero(ctx: ProofContext) -> None:
    s, h = _open(ctx, Field)
    a0, b0 = ctx.intro(), ctx.intro()
    product = ctx.intro()
    zero_a, nonzero = ctx.cases(ctx.thm(em, {EM_P: Eq(a0, s.zero)}))
    ctx.left()
    ctx.exact(zero_a)
    ctx.right()
    ctx.exact(ctx.mp(ctx.mp(_Field(ctx, s, h).law(eq_zero_of_mul, a0, b0), nonzero), product))


@field.theorem
def inv_ne_zero() -> Prop:
    return F.forall(ForAll(a, _ne(a, F.zero) >> _ne(F.inv(a), F.zero)))


@field.proof(inv_ne_zero)
def _prove_inv_ne_zero(ctx: ProofContext) -> None:
    s, h = _open(ctx, Field)
    fl = _Field(ctx, s, h)
    a0 = ctx.intro()
    nonzero = ctx.intro()
    zero_inv = ctx.intro()
    mul, zero = s.mul, s.zero
    one_is_zero = chain(
        ctx,
        ctx.symm(fl.inv_law(a0, nonzero)),
        fl.mul_left(a0, zero_inv),
        fl.eq(mul(a0, zero), zero),
    )
    ctx.exact(fl.absurd(one_is_zero))


@field.theorem
def inv_eq_of_mul() -> Prop:
    """The inverse is unique: a·b = 1 → a⁻¹ = b."""
    return F.forall(ForAll([a, b], Eq(F.mul(a, b), F.one) >> Eq(F.inv(a), b)))


@field.proof(inv_eq_of_mul)
def _prove_inv_eq_of_mul(ctx: ProofContext) -> None:
    s, h = _open(ctx, Field)
    fl = _Field(ctx, s, h)
    a0, b0 = ctx.intro(), ctx.intro()
    product = ctx.intro()
    mul, one, zero = s.mul, s.one, s.zero
    i = s.inv(a0)
    nonzero = ctx.have(_ne(a0, zero))
    zero_a = ctx.intro()
    one_is_zero = chain(
        ctx,
        ctx.symm(product),
        fl.mul_right(zero_a, b0),
        fl.eq(mul(zero, b0), zero),
    )
    ctx.exact(fl.absurd(one_is_zero))
    ctx.exact(
        chain(
            ctx,
            fl.eq(i, mul(one, i)),
            fl.mul_right(ctx.symm(product), i),
            fl.eq(mul(mul(a0, b0), i), mul(b0, mul(a0, i))),
            fl.mul_left(b0, fl.inv_law(a0, nonzero)),
            fl.eq(mul(b0, one), b0),
        )
    )


@field.theorem
def inv_inv() -> Prop:
    return F.forall(ForAll(a, _ne(a, F.zero) >> Eq(F.inv(F.inv(a)), a)))


@field.proof(inv_inv)
def _prove_inv_inv(ctx: ProofContext) -> None:
    s, h = _open(ctx, Field)
    fl = _Field(ctx, s, h)
    a0 = ctx.intro()
    nonzero = ctx.intro()
    unit = ctx.mp(fl.law(inv_mul_cancel, a0), nonzero)  # a⁻¹·a = 1
    ctx.exact(ctx.mp(fl.law(inv_eq_of_mul, s.inv(a0), a0), unit))


@field.theorem
def inv_one() -> Prop:
    return F.forall(Eq(F.inv(F.one), F.one))


@field.proof(inv_one)
def _prove_inv_one(ctx: ProofContext) -> None:
    s, h = _open(ctx, Field)
    fl = _Field(ctx, s, h)
    one = s.one
    ctx.exact(ctx.mp(fl.law(inv_eq_of_mul, one, one), fl.eq(s.mul(one, one), one)))


@field.theorem
def mul_inv() -> Prop:
    """(a·b)⁻¹ = a⁻¹·b⁻¹ for a, b ≠ 0."""
    statement = Eq(F.inv(F.mul(a, b)), F.mul(F.inv(a), F.inv(b)))
    return F.forall(ForAll([a, b], _ne(a, F.zero) >> (_ne(b, F.zero) >> statement)))


@field.proof(mul_inv)
def _prove_mul_inv(ctx: ProofContext) -> None:
    s, h = _open(ctx, Field)
    fl = _Field(ctx, s, h)
    a0, b0 = ctx.intro(), ctx.intro()
    ha, hb = ctx.intro(), ctx.intro()
    mul, inv, one = s.mul, s.inv, s.one
    candidate = mul(inv(a0), inv(b0))
    regroup = fl.eq(mul(mul(a0, b0), candidate), mul(mul(a0, inv(a0)), mul(b0, inv(b0))))
    units = congr_args(
        ctx,
        mul,
        (mul(a0, inv(a0)), mul(b0, inv(b0))),
        (fl.inv_law(a0, ha), fl.inv_law(b0, hb)),
    )
    unit = chain(ctx, regroup, units, fl.eq(mul(one, one), one))
    ctx.exact(ctx.mp(fl.law(inv_eq_of_mul, mul(a0, b0), candidate), unit))


@field.theorem
def div_self() -> Prop:
    return F.forall(ForAll(a, _ne(a, F.zero) >> Eq(div(F.mul, F.inv, a, a), F.one)))


@field.proof(div_self)
def _prove_div_self(ctx: ProofContext) -> None:
    _, h = _open(ctx, Field)
    ctx.exact(_get(ctx, h, "rr"))


@field.theorem
def div_mul_cancel() -> Prop:
    """(a / b)·b = a for b ≠ 0."""
    statement = Eq(F.mul(div(F.mul, F.inv, a, b), b), a)
    return F.forall(ForAll([a, b], _ne(b, F.zero) >> statement))


@field.proof(div_mul_cancel)
def _prove_div_mul_cancel(ctx: ProofContext) -> None:
    s, h = _open(ctx, Field)
    fl = _Field(ctx, s, h)
    a0, b0 = ctx.intro(), ctx.intro()
    nonzero = ctx.intro()
    mul, inv, one = s.mul, s.inv, s.one
    ctx.exact(
        chain(
            ctx,
            fl.eq(mul(mul(a0, inv(b0)), b0), mul(a0, mul(b0, inv(b0)))),
            fl.mul_left(a0, fl.inv_law(b0, nonzero)),
            fl.eq(mul(a0, one), a0),
        )
    )


# --- ordered commutative rings ---------------------------------------------------------

# paths in is_ordered_ring = ring ∧ ((((refl ∧ antisymm) ∧ trans) ∧ total) ∧ mono) ∧ nonneg)
_ORDER = {
    "le_refl": "rlllll",
    "le_antisymm": "rllllr",
    "le_trans": "rlllr",
    "le_total": "rllr",
    "add_le_add_right": "rlr",
    "mul_nonneg": "rr",
}


class _Order:
    """Steps in an ordered commutative ring s with hypothesis h."""

    def __init__(self, ctx: ProofContext, s: OrderedRing, h: Fact) -> None:
        self.ctx, self.s, self.h = ctx, s, h

    def get(self, name: str, *terms: Term) -> Fact:
        fact = _get(self.ctx, self.h, _ORDER[name])
        return self.ctx.spec(fact, *terms) if terms else fact

    def eq(self, t: Term, u: Term) -> Fact:
        return self.ctx.ring_eq(t, u, using=self.h)

    def law(self, theorem: object, *terms: Term) -> Fact:
        return self.s.use(self.ctx, theorem, self.h, *terms)

    def rewrite(self, fact: Fact, left: Term, right: Term) -> Fact:
        """le(left, right) from fact : le(l, r), with l = left and r = right by `ring`."""
        ctx, le = self.ctx, self.s.le
        prop = fact.prop
        l0, r0 = _sides(prop)
        z = Var("_z", self.s.carrier)
        fact = ctx.subst(self.eq(l0, left), fact, (z, le(z, r0)))
        return ctx.subst(self.eq(r0, right), fact, (z, le(left, z)))

    def mono(self, fact: Fact, z: Term) -> Fact:
        """x + z ≤ y + z from x ≤ y."""
        x, y = _sides(fact.prop)
        return self.ctx.mp(self.get("add_le_add_right", x, y, z), fact)


def _sides(prop: Prop) -> tuple[Term, Term]:
    """The two arguments of le(x, y) (a variable or a λ applied to two terms)."""
    node = prop._node
    if prop.tag == "term":
        node = prop.term._node
    if node[0] not in ("app", "call", "pred"):
        raise ValueError(f"not a comparison: {prop}")
    x, y = node[2][-2:]
    return x, y


@field.theorem
def le_refl() -> Prop:
    return OR.forall(ForAll(a, OR.le(a, a)))


@field.proof(le_refl)
def _prove_le_refl(ctx: ProofContext) -> None:
    s, h = _open(ctx, OrderedRing)
    ctx.exact(_Order(ctx, s, h).get("le_refl"))


@field.theorem
def le_antisymm() -> Prop:
    return OR.forall(ForAll([a, b], OR.le(a, b) >> (OR.le(b, a) >> Eq(a, b))))


@field.proof(le_antisymm)
def _prove_le_antisymm(ctx: ProofContext) -> None:
    s, h = _open(ctx, OrderedRing)
    ctx.exact(_Order(ctx, s, h).get("le_antisymm"))


@field.theorem
def le_trans() -> Prop:
    return OR.forall(ForAll([a, b, c], OR.le(a, b) >> (OR.le(b, c) >> OR.le(a, c))))


@field.proof(le_trans)
def _prove_le_trans(ctx: ProofContext) -> None:
    s, h = _open(ctx, OrderedRing)
    ctx.exact(_Order(ctx, s, h).get("le_trans"))


@field.theorem
def le_total() -> Prop:
    return OR.forall(ForAll([a, b], OR.le(a, b) | OR.le(b, a)))


@field.proof(le_total)
def _prove_le_total(ctx: ProofContext) -> None:
    s, h = _open(ctx, OrderedRing)
    ctx.exact(_Order(ctx, s, h).get("le_total"))


@field.theorem
def add_le_add_right() -> Prop:
    return OR.forall(ForAll([a, b, c], OR.le(a, b) >> OR.le(OR.add(a, c), OR.add(b, c))))


@field.proof(add_le_add_right)
def _prove_add_le_add_right(ctx: ProofContext) -> None:
    s, h = _open(ctx, OrderedRing)
    ctx.exact(_Order(ctx, s, h).get("add_le_add_right"))


@field.theorem
def mul_nonneg() -> Prop:
    le, zero = OR.le, OR.zero
    return OR.forall(ForAll([a, b], le(zero, a) >> (le(zero, b) >> le(zero, OR.mul(a, b)))))


@field.proof(mul_nonneg)
def _prove_mul_nonneg(ctx: ProofContext) -> None:
    s, h = _open(ctx, OrderedRing)
    ctx.exact(_Order(ctx, s, h).get("mul_nonneg"))


@field.theorem
def add_le_add_left() -> Prop:
    return OR.forall(ForAll([a, b, c], OR.le(a, b) >> OR.le(OR.add(c, a), OR.add(c, b))))


@field.proof(add_le_add_left)
def _prove_add_le_add_left(ctx: ProofContext) -> None:
    s, h = _open(ctx, OrderedRing)
    o = _Order(ctx, s, h)
    a0, b0, c0 = ctx.intro(), ctx.intro(), ctx.intro()
    below = ctx.intro()
    ctx.exact(o.rewrite(o.mono(below, c0), s.add(c0, a0), s.add(c0, b0)))


@field.theorem
def add_le_add() -> Prop:
    le, add = OR.le, OR.add
    return OR.forall(ForAll([a, b, c, d], le(a, b) >> (le(c, d) >> le(add(a, c), add(b, d)))))


@field.proof(add_le_add)
def _prove_add_le_add(ctx: ProofContext) -> None:
    s, h = _open(ctx, OrderedRing)
    o = _Order(ctx, s, h)
    a0, b0, c0, d0 = (ctx.intro() for _ in range(4))
    ab, cd = ctx.intro(), ctx.intro()
    add = s.add
    first = o.mono(ab, c0)  # a + c ≤ b + c
    second = ctx.mp(o.law(add_le_add_left, c0, d0, b0), cd)  # b + c ≤ b + d
    ctx.exact(
        ctx.mp(ctx.mp(o.get("le_trans", add(a0, c0), add(b0, c0), add(b0, d0)), first), second)
    )


@field.theorem
def neg_le_neg() -> Prop:
    return OR.forall(ForAll([a, b], OR.le(a, b) >> OR.le(OR.neg(b), OR.neg(a))))


@field.proof(neg_le_neg)
def _prove_neg_le_neg(ctx: ProofContext) -> None:
    s, h = _open(ctx, OrderedRing)
    o = _Order(ctx, s, h)
    a0, b0 = ctx.intro(), ctx.intro()
    below = ctx.intro()
    neg = s.neg
    shifted = o.mono(below, s.add(neg(a0), neg(b0)))
    ctx.exact(o.rewrite(shifted, neg(b0), neg(a0)))


@field.theorem
def sub_nonneg() -> Prop:
    """0 ≤ b − a ↔ a ≤ b."""
    le, add, neg, zero = OR.le, OR.add, OR.neg, OR.zero
    return OR.forall(ForAll([a, b], Iff(le(zero, add(b, neg(a))), le(a, b))))


@field.proof(sub_nonneg)
def _prove_sub_nonneg(ctx: ProofContext) -> None:
    s, h = _open(ctx, OrderedRing)
    o = _Order(ctx, s, h)
    a0, b0 = ctx.intro(), ctx.intro()
    neg, zero = s.neg, s.zero
    ctx.split()
    nonneg = ctx.intro()
    ctx.exact(o.rewrite(o.mono(nonneg, a0), a0, b0))
    below = ctx.intro()
    ctx.exact(o.rewrite(o.mono(below, neg(a0)), zero, s.add(b0, neg(a0))))


@field.theorem
def sq_nonneg() -> Prop:
    return OR.forall(ForAll(a, OR.le(OR.zero, OR.mul(a, a))))


@field.proof(sq_nonneg)
def _prove_sq_nonneg(ctx: ProofContext) -> None:
    s, h = _open(ctx, OrderedRing)
    o = _Order(ctx, s, h)
    a0 = ctx.intro()
    mul, neg, zero = s.mul, s.neg, s.zero
    nonneg_a, nonpos_a = ctx.cases(o.get("le_total", zero, a0))
    ctx.exact(ctx.mp(ctx.mp(o.get("mul_nonneg", a0, a0), nonneg_a), nonneg_a))
    flipped = o.rewrite(ctx.mp(o.law(neg_le_neg, a0, zero), nonpos_a), zero, neg(a0))
    square = ctx.mp(ctx.mp(o.get("mul_nonneg", neg(a0), neg(a0)), flipped), flipped)
    ctx.exact(o.rewrite(square, zero, mul(a0, a0)))


@field.theorem
def zero_le_one() -> Prop:
    return OR.forall(OR.le(OR.zero, OR.one))


@field.proof(zero_le_one)
def _prove_zero_le_one(ctx: ProofContext) -> None:
    s, h = _open(ctx, OrderedRing)
    o = _Order(ctx, s, h)
    ctx.exact(o.rewrite(o.law(sq_nonneg, s.one), s.zero, s.one))


@field.theorem
def mul_le_mul_of_nonneg_left() -> Prop:
    le, mul, zero = OR.le, OR.mul, OR.zero
    statement = le(a, b) >> (le(zero, c) >> le(mul(c, a), mul(c, b)))
    return OR.forall(ForAll([a, b, c], statement))


@field.proof(mul_le_mul_of_nonneg_left)
def _prove_mul_le_mul_of_nonneg_left(ctx: ProofContext) -> None:
    s, h = _open(ctx, OrderedRing)
    o = _Order(ctx, s, h)
    a0, b0, c0 = ctx.intro(), ctx.intro(), ctx.intro()
    below, nonneg_c = ctx.intro(), ctx.intro()
    add, mul, neg, zero = s.add, s.mul, s.neg, s.zero
    gap = ctx.mp(ctx.and_right(o.law(sub_nonneg, a0, b0)), below)  # 0 ≤ b − a
    scaled = ctx.mp(ctx.mp(o.get("mul_nonneg", c0, add(b0, neg(a0))), nonneg_c), gap)
    moved = o.rewrite(scaled, zero, add(mul(c0, b0), neg(mul(c0, a0))))
    ctx.exact(ctx.mp(ctx.and_left(o.law(sub_nonneg, mul(c0, a0), mul(c0, b0))), moved))


# --- ordered fields --------------------------------------------------------------------


@field.theorem
def ordered_ring_of_ordered_field() -> Prop:
    return OF.forall(is_ordered_ring(OF.add, OF.mul, OF.zero, OF.one, OF.neg, OF.le))


@field.proof(ordered_ring_of_ordered_field)
def _prove_ordered_ring_of_ordered_field(ctx: ProofContext) -> None:
    _, h = _open(ctx, OrderedField)
    ctx.exact(ctx.and_intro(_get(ctx, h, "ll"), ctx.and_right(h)))


class _OrderedField:
    def __init__(self, ctx: ProofContext, s: OrderedField, h: Fact) -> None:
        self.ctx, self.s, self.h = ctx, s, h
        ops = (s.add, s.mul, s.zero, s.one, s.neg, s.le)
        self.ordered = _Order(
            ctx, OrderedRing(s.carrier, *ops), s.use(ctx, ordered_ring_of_ordered_field, h)
        )
        self.field = _Field(ctx, s.field, ctx.and_left(h))


@field.theorem
def mul_pos() -> Prop:
    le, zero = OF.le, OF.zero
    statement = lt(le, zero, a) >> (lt(le, zero, b) >> lt(le, zero, OF.mul(a, b)))
    return OF.forall(ForAll([a, b], statement))


@field.proof(mul_pos)
def _prove_mul_pos(ctx: ProofContext) -> None:
    s, h = _open(ctx, OrderedField)
    of = _OrderedField(ctx, s, h)
    a0, b0 = ctx.intro(), ctx.intro()
    pos_a, pos_b = ctx.intro(), ctx.intro()
    ctx.split()
    nonneg = of.ordered.get("mul_nonneg", a0, b0)
    ctx.exact(ctx.mp(ctx.mp(nonneg, ctx.and_left(pos_a)), ctx.and_left(pos_b)))
    product_zero = ctx.intro()  # 0 = a·b
    nonzero_a = ctx.have(_ne(a0, s.zero))
    ctx.exact(ctx.mp(ctx.and_right(pos_a), ctx.symm(ctx.intro())))
    zero_b = ctx.mp(ctx.mp(of.field.law(eq_zero_of_mul, a0, b0), nonzero_a), ctx.symm(product_zero))
    ctx.exact(ctx.mp(ctx.and_right(pos_b), ctx.symm(zero_b)))


@field.theorem
def inv_pos() -> Prop:
    le, zero = OF.le, OF.zero
    return OF.forall(ForAll(a, lt(le, zero, a) >> lt(le, zero, OF.inv(a))))


@field.proof(inv_pos)
def _prove_inv_pos(ctx: ProofContext) -> None:
    s, h = _open(ctx, OrderedField)
    of = _OrderedField(ctx, s, h)
    o, fl = of.ordered, of.field
    a0 = ctx.intro()
    pos = ctx.intro()
    mul, neg, zero, one = s.mul, s.neg, s.zero, s.one
    i = s.inv(a0)
    nonzero = ctx.have(_ne(a0, zero))
    ctx.exact(ctx.mp(ctx.and_right(pos), ctx.symm(ctx.intro())))
    ctx.split()
    nonneg_i, nonpos_i = ctx.cases(o.get("le_total", zero, i))
    ctx.exact(nonneg_i)
    ctx.exfalso()
    flipped = o.rewrite(ctx.mp(o.law(neg_le_neg, i, zero), nonpos_i), zero, neg(i))
    product = ctx.mp(ctx.mp(o.get("mul_nonneg", a0, neg(i)), ctx.and_left(pos)), flipped)
    unit = fl.inv_law(a0, nonzero)  # a·a⁻¹ = 1
    minus_one = ctx.subst(
        chain(
            ctx,
            o.eq(mul(a0, neg(i)), neg(mul(a0, i))),
            congr_args(ctx, neg, (mul(a0, i),), (unit,)),
        ),
        product,
    )  # 0 ≤ −1
    one_nonneg = o.law(zero_le_one)
    below = o.rewrite(ctx.mp(o.law(neg_le_neg, zero, one), one_nonneg), neg(one), zero)  # −1 ≤ 0
    same = ctx.mp(ctx.mp(o.get("le_antisymm", zero, neg(one)), minus_one), below)  # 0 = −1
    one_is_zero = chain(
        ctx,
        o.eq(one, neg(neg(one))),
        congr_args(ctx, neg, (neg(one),), (ctx.symm(same),)),
        o.eq(neg(zero), zero),
    )
    ctx.exact(fl.absurd(one_is_zero))
    zero_inv = ctx.intro()  # 0 = a⁻¹
    ctx.exact(ctx.mp(ctx.mp(fl.law(inv_ne_zero, a0), nonzero), ctx.symm(zero_inv)))
