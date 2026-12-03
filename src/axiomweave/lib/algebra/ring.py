"""Commutative semirings and rings, ideals and ring homomorphisms (`alg.ring`, M13,
language-spec §24.4).

The semiring laws have the names and the statement shapes of their `arith` namesakes,
so the normalizer of `axiomweave.language.ring` uses them for any commutative semiring
(`ctx.ring(using=h)`, §24.6). The decomposition laws `dec_*` let it handle negation in a
commutative ring as `num.int` does. No axiom is used.
"""

from axiomweave import Eq, ForAll, Fun, Iff, Lam, Prop, SortParam, Term, Theory, Var
from axiomweave.core.expressions import Sort
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.algebra import group as G
from axiomweave.lib.algebra.group import group
from axiomweave.lib.algebra.structures import (
    CommRing,
    CommSemiring,
    Group,
    Structure,
    is_comm_semiring,
    is_ideal,
    is_ring_hom,
    kernel,
)
from axiomweave.lib.algebra.tactic import StructureRing
from axiomweave.lib.hol.function import comp
from axiomweave.lib.hol.set import inter, univ
from axiomweave.lib.numbers.quotient import chain, congr_args

ring = Theory("alg.ring", imports=[group])

A, B, C = SortParam("A"), SortParam("B"), SortParam("C")
a, b, c = (Var(name, A) for name in ("a", "b", "c"))
i, j, k, l = (Var(name, A) for name in ("i", "j", "k", "l"))
CS = CommSemiring.over(A)
R = CommRing.over(A)
S, T = Var("S", Fun(A, Prop)), Var("T", Fun(A, Prop))


def _open[S_: Structure](ctx: ProofContext, cls: type[S_], carrier: Sort = A) -> tuple[S_, Fact]:
    ops = [ctx.intro() for _ in cls.names]
    return cls(carrier, *ops), ctx.intro()


def _get(ctx: ProofContext, h: Fact, path: str) -> Fact:
    for step in path:
        h = ctx.and_left(h) if step == "l" else ctx.and_right(h)
    return h


# --- commutative semirings: the laws of the normalizer ---------------------------------

# paths in is_comm_semiring = ((AM ∧ MM) ∧ D) ∧ Z, AM = ((assoc ∧ lid) ∧ rid) ∧ comm
_SEMIRING = {
    "add_assoc": "llllll",
    "zero_add": "lllllr",
    "add_zero": "llllr",
    "add_comm": "lllr",
    "mul_assoc": "llrlll",
    "one_mul": "llrllr",
    "mul_one": "llrlr",
    "mul_comm": "llrr",
    "mul_add": "lr",
    "zero_mul": "r",
}


def _law(ctx: ProofContext, h: Fact, name: str, *terms: Term) -> Fact:
    fact = _get(ctx, h, _SEMIRING[name])
    return ctx.spec(fact, *terms) if terms else fact


@ring.theorem
def add_zero() -> Prop:
    return CS.forall(ForAll(a, Eq(CS.add(a, CS.zero), a)))


@ring.proof(add_zero)
def _prove_add_zero(ctx: ProofContext) -> None:
    _, h = _open(ctx, CommSemiring)
    ctx.exact(_law(ctx, h, "add_zero"))


@ring.theorem
def zero_add() -> Prop:
    return CS.forall(ForAll(a, Eq(CS.add(CS.zero, a), a)))


@ring.proof(zero_add)
def _prove_zero_add(ctx: ProofContext) -> None:
    _, h = _open(ctx, CommSemiring)
    ctx.exact(_law(ctx, h, "zero_add"))


@ring.theorem
def add_comm() -> Prop:
    return CS.forall(ForAll([a, b], Eq(CS.add(a, b), CS.add(b, a))))


@ring.proof(add_comm)
def _prove_add_comm(ctx: ProofContext) -> None:
    _, h = _open(ctx, CommSemiring)
    ctx.exact(_law(ctx, h, "add_comm"))


@ring.theorem
def add_assoc() -> Prop:
    return CS.forall(ForAll([a, b, c], Eq(CS.add(CS.add(a, b), c), CS.add(a, CS.add(b, c)))))


@ring.proof(add_assoc)
def _prove_add_assoc(ctx: ProofContext) -> None:
    _, h = _open(ctx, CommSemiring)
    ctx.exact(_law(ctx, h, "add_assoc"))


@ring.theorem
def add_right_comm() -> Prop:
    return CS.forall(ForAll([a, b, c], Eq(CS.add(CS.add(a, b), c), CS.add(CS.add(a, c), b))))


@ring.proof(add_right_comm)
def _prove_add_right_comm(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommSemiring)
    a0, b0, c0 = ctx.intro(), ctx.intro(), ctx.intro()
    add = s.add
    swap = congr_args(ctx, add, (a0, add(b0, c0)), (ctx.refl(a0), _law(ctx, h, "add_comm", b0, c0)))
    back = ctx.symm(_law(ctx, h, "add_assoc", a0, c0, b0))
    ctx.exact(chain(ctx, _law(ctx, h, "add_assoc", a0, b0, c0), swap, back))


@ring.theorem
def mul_zero() -> Prop:
    return CS.forall(ForAll(a, Eq(CS.mul(a, CS.zero), CS.zero)))


@ring.proof(mul_zero)
def _prove_mul_zero(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommSemiring)
    a0 = ctx.intro()
    ctx.exact(ctx.trans(_law(ctx, h, "mul_comm", a0, s.zero), _law(ctx, h, "zero_mul", a0)))


@ring.theorem
def zero_mul() -> Prop:
    return CS.forall(ForAll(a, Eq(CS.mul(CS.zero, a), CS.zero)))


@ring.proof(zero_mul)
def _prove_zero_mul(ctx: ProofContext) -> None:
    _, h = _open(ctx, CommSemiring)
    ctx.exact(_law(ctx, h, "zero_mul"))


@ring.theorem
def one_mul() -> Prop:
    return CS.forall(ForAll(a, Eq(CS.mul(CS.one, a), a)))


@ring.proof(one_mul)
def _prove_one_mul(ctx: ProofContext) -> None:
    _, h = _open(ctx, CommSemiring)
    ctx.exact(_law(ctx, h, "one_mul"))


@ring.theorem
def mul_one() -> Prop:
    return CS.forall(ForAll(a, Eq(CS.mul(a, CS.one), a)))


@ring.proof(mul_one)
def _prove_mul_one(ctx: ProofContext) -> None:
    _, h = _open(ctx, CommSemiring)
    ctx.exact(_law(ctx, h, "mul_one"))


@ring.theorem
def mul_comm() -> Prop:
    return CS.forall(ForAll([a, b], Eq(CS.mul(a, b), CS.mul(b, a))))


@ring.proof(mul_comm)
def _prove_mul_comm(ctx: ProofContext) -> None:
    _, h = _open(ctx, CommSemiring)
    ctx.exact(_law(ctx, h, "mul_comm"))


@ring.theorem
def mul_assoc() -> Prop:
    return CS.forall(ForAll([a, b, c], Eq(CS.mul(CS.mul(a, b), c), CS.mul(a, CS.mul(b, c)))))


@ring.proof(mul_assoc)
def _prove_mul_assoc(ctx: ProofContext) -> None:
    _, h = _open(ctx, CommSemiring)
    ctx.exact(_law(ctx, h, "mul_assoc"))


@ring.theorem
def mul_right_comm() -> Prop:
    return CS.forall(ForAll([a, b, c], Eq(CS.mul(CS.mul(a, b), c), CS.mul(CS.mul(a, c), b))))


@ring.proof(mul_right_comm)
def _prove_mul_right_comm(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommSemiring)
    a0, b0, c0 = ctx.intro(), ctx.intro(), ctx.intro()
    mul = s.mul
    swap = congr_args(ctx, mul, (a0, mul(b0, c0)), (ctx.refl(a0), _law(ctx, h, "mul_comm", b0, c0)))
    back = ctx.symm(_law(ctx, h, "mul_assoc", a0, c0, b0))
    ctx.exact(chain(ctx, _law(ctx, h, "mul_assoc", a0, b0, c0), swap, back))


@ring.theorem
def mul_add() -> Prop:
    statement = Eq(CS.mul(a, CS.add(b, c)), CS.add(CS.mul(a, b), CS.mul(a, c)))
    return CS.forall(ForAll([a, b, c], statement))


@ring.proof(mul_add)
def _prove_mul_add(ctx: ProofContext) -> None:
    _, h = _open(ctx, CommSemiring)
    ctx.exact(_law(ctx, h, "mul_add"))


@ring.theorem
def add_mul() -> Prop:
    statement = Eq(CS.mul(CS.add(a, b), c), CS.add(CS.mul(a, c), CS.mul(b, c)))
    return CS.forall(ForAll([a, b, c], statement))


@ring.proof(add_mul)
def _prove_add_mul(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommSemiring)
    a0, b0, c0 = ctx.intro(), ctx.intro(), ctx.intro()
    add, mul = s.add, s.mul
    back = congr_args(
        ctx,
        add,
        (mul(c0, a0), mul(c0, b0)),
        (_law(ctx, h, "mul_comm", c0, a0), _law(ctx, h, "mul_comm", c0, b0)),
    )
    first = _law(ctx, h, "mul_comm", add(a0, b0), c0)
    ctx.exact(chain(ctx, first, _law(ctx, h, "mul_add", c0, a0, b0), back))


# --- commutative rings -----------------------------------------------------------------

# paths in is_comm_ring = (CG ∧ CM) ∧ D, CG = (((Mon ∧ invl) ∧ invr) ∧ comm)
_RING = {
    "add_monoid": "lllll",
    "add_group": "lll",
    "neg_add_cancel": "llllr",
    "add_neg": "lllr",
    "add_comm": "llr",
    "mul_monoid": "lrl",
    "mul_comm": "lrr",
    "mul_add": "r",
}


class _Ring:
    """Laws of a commutative ring s with hypothesis h inside a proof."""

    def __init__(self, ctx: ProofContext, s: CommRing, h: Fact) -> None:
        self.ctx, self.s, self.h = ctx, s, h
        self.additive = Group(s.carrier, s.add, s.zero, s.neg)
        self.additive_h = _get(ctx, h, _RING["add_group"])

    def get(self, name: str, *terms: Term) -> Fact:
        fact = _get(self.ctx, self.h, _RING[name])
        return self.ctx.spec(fact, *terms) if terms else fact

    def group_law(self, law: object, *terms: Term) -> Fact:
        """A theorem of alg.group at the additive group."""
        return self.additive.use(self.ctx, law, self.additive_h, *terms)

    def monoid_law(self, law: object, *terms: Term) -> Fact:
        """A theorem of alg.group at the additive monoid."""
        monoid = self.additive.monoid
        part = self.additive.part(self.ctx, self.additive_h, "monoid")
        return monoid.use(self.ctx, law, part, *terms)

    def law(self, theorem: object, *terms: Term) -> Fact:
        """A theorem of alg.ring stated for commutative rings."""
        return self.s.use(self.ctx, theorem, self.h, *terms)

    def semiring(self) -> StructureRing:
        """The normalizer of the underlying commutative semiring (negations are atoms)."""
        s = self.s
        bundle = CommSemiring(s.carrier, s.add, s.mul, s.zero, s.one)
        return StructureRing(self.ctx, bundle, self.law(comm_semiring_of_comm_ring))

    def ring(self) -> StructureRing:
        return StructureRing(self.ctx, self.s, self.h)


@ring.theorem
def comm_semiring_of_comm_ring() -> Prop:
    return R.forall(is_comm_semiring(R.add, R.mul, R.zero, R.one))


@ring.proof(comm_semiring_of_comm_ring)
def _prove_comm_semiring_of_comm_ring(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    r = _Ring(ctx, s, h)
    add, mul, zero = s.add, s.mul, s.zero
    x = Var("x", A)
    zero_mul_law = ctx.have(ForAll(x, Eq(mul(zero, x), zero)))
    x0 = ctx.intro()
    rid = r.monoid_law(G.mul_one, zero)  # 0 + 0 = 0
    w = mul(x0, zero)
    twice = chain(
        ctx,
        ctx.symm(r.get("mul_add", x0, zero, zero)),
        congr_args(ctx, mul, (x0, add(zero, zero)), (ctx.refl(x0), rid)),
        ctx.symm(r.monoid_law(G.mul_one, w)),
    )  # x·0 + x·0 = x·0 + 0
    right = ctx.mp(r.group_law(G.mul_left_cancel, w, w, zero), twice)
    ctx.exact(ctx.trans(r.get("mul_comm", zero, x0), right))
    additive = ctx.and_intro(r.get("add_monoid"), r.get("add_comm"))
    multiplicative = _get(ctx, h, "lr")
    distributive = r.get("mul_add")
    both = ctx.and_intro(ctx.and_intro(additive, multiplicative), distributive)
    ctx.exact(ctx.and_intro(both, zero_mul_law))


@ring.theorem
def add_neg() -> Prop:
    return R.forall(ForAll(a, Eq(R.add(a, R.neg(a)), R.zero)))


@ring.proof(add_neg)
def _prove_add_neg(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    ctx.exact(_Ring(ctx, s, h).get("add_neg"))


@ring.theorem
def neg_add_cancel() -> Prop:
    return R.forall(ForAll(a, Eq(R.add(R.neg(a), a), R.zero)))


@ring.proof(neg_add_cancel)
def _prove_neg_add_cancel(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    ctx.exact(_Ring(ctx, s, h).get("neg_add_cancel"))


@ring.theorem
def add_left_cancel() -> Prop:
    return R.forall(ForAll([a, b, c], Eq(R.add(a, b), R.add(a, c)) >> Eq(b, c)))


@ring.proof(add_left_cancel)
def _prove_add_left_cancel(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    a0, b0, c0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.exact(_Ring(ctx, s, h).group_law(G.mul_left_cancel, a0, b0, c0))


@ring.theorem
def add_right_cancel() -> Prop:
    return R.forall(ForAll([a, b, c], Eq(R.add(b, a), R.add(c, a)) >> Eq(b, c)))


@ring.proof(add_right_cancel)
def _prove_add_right_cancel(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    a0, b0, c0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.exact(_Ring(ctx, s, h).group_law(G.mul_right_cancel, a0, b0, c0))


@ring.theorem
def neg_unique() -> Prop:
    return R.forall(ForAll([a, b], Eq(R.add(a, b), R.zero) >> Eq(b, R.neg(a))))


@ring.proof(neg_unique)
def _prove_neg_unique(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    a0, b0 = ctx.intro(), ctx.intro()
    ctx.exact(_Ring(ctx, s, h).group_law(G.inv_unique, a0, b0))


@ring.theorem
def neg_neg() -> Prop:
    return R.forall(ForAll(a, Eq(R.neg(R.neg(a)), a)))


@ring.proof(neg_neg)
def _prove_neg_neg(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    ctx.exact(_Ring(ctx, s, h).group_law(G.inv_inv))


@ring.theorem
def neg_zero() -> Prop:
    return R.forall(Eq(R.neg(R.zero), R.zero))


@ring.proof(neg_zero)
def _prove_neg_zero(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    ctx.exact(_Ring(ctx, s, h).group_law(G.inv_one))


@ring.theorem
def neg_add() -> Prop:
    return R.forall(ForAll([a, b], Eq(R.neg(R.add(a, b)), R.add(R.neg(a), R.neg(b)))))


@ring.proof(neg_add)
def _prove_neg_add(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    r = _Ring(ctx, s, h)
    a0, b0 = ctx.intro(), ctx.intro()
    rev = r.group_law(G.mul_inv_rev, a0, b0)  # −(a + b) = −b + −a
    ctx.exact(ctx.trans(rev, r.get("add_comm", s.neg(b0), s.neg(a0))))


@ring.theorem
def neg_mul() -> Prop:
    return R.forall(ForAll([a, b], Eq(R.mul(R.neg(a), b), R.neg(R.mul(a, b)))))


@ring.proof(neg_mul)
def _prove_neg_mul(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    r = _Ring(ctx, s, h)
    a0, b0 = ctx.intro(), ctx.intro()
    add, mul, neg = s.add, s.mul, s.neg
    semi = r.semiring()
    sum_zero = chain(
        ctx,
        semi.ring_eq(add(mul(a0, b0), mul(neg(a0), b0)), mul(add(a0, neg(a0)), b0)),
        congr_args(ctx, mul, (add(a0, neg(a0)), b0), (r.get("add_neg", a0), ctx.refl(b0))),
        ctx.spec(semi.law("zero_mul"), b0),
    )  # a·b + (−a)·b = 0
    ctx.exact(ctx.mp(r.law(neg_unique, mul(a0, b0), mul(neg(a0), b0)), sum_zero))


@ring.theorem
def mul_neg() -> Prop:
    return R.forall(ForAll([a, b], Eq(R.mul(a, R.neg(b)), R.neg(R.mul(a, b)))))


@ring.proof(mul_neg)
def _prove_mul_neg(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    r = _Ring(ctx, s, h)
    a0, b0 = ctx.intro(), ctx.intro()
    mul, neg = s.mul, s.neg
    swapped = congr_args(ctx, neg, (mul(b0, a0),), (r.get("mul_comm", b0, a0),))
    ctx.exact(chain(ctx, r.get("mul_comm", a0, neg(b0)), r.law(neg_mul, b0, a0), swapped))


@ring.theorem
def neg_mul_neg() -> Prop:
    return R.forall(ForAll([a, b], Eq(R.mul(R.neg(a), R.neg(b)), R.mul(a, b))))


@ring.proof(neg_mul_neg)
def _prove_neg_mul_neg(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    r = _Ring(ctx, s, h)
    a0, b0 = ctx.intro(), ctx.intro()
    mul, neg = s.mul, s.neg
    inner = congr_args(ctx, neg, (mul(a0, neg(b0)),), (r.law(mul_neg, a0, b0),))
    ctx.exact(chain(ctx, r.law(neg_mul, a0, neg(b0)), inner, r.law(neg_neg, mul(a0, b0))))


# --- decomposition t = t⁺ + −t⁻ (tactic.StructureRing) ----------------------------------


@ring.theorem
def dec_atom() -> Prop:
    return R.forall(ForAll(i, Eq(i, R.add(i, R.neg(R.zero)))))


@ring.proof(dec_atom)
def _prove_dec_atom(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    r = _Ring(ctx, s, h)
    i0 = ctx.intro()
    add, neg, zero = s.add, s.neg, s.zero
    moved = congr_args(ctx, add, (i0, neg(zero)), (ctx.refl(i0), r.law(neg_zero)))
    ctx.exact(ctx.symm(ctx.trans(moved, r.monoid_law(G.mul_one, i0))))


@ring.theorem
def dec_add() -> Prop:
    add, neg = R.add, R.neg
    left = add(add(i, neg(j)), add(k, neg(l)))
    right = add(add(i, k), neg(add(j, l)))
    return R.forall(ForAll([i, j, k, l], Eq(left, right)))


@ring.proof(dec_add)
def _prove_dec_add(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    r = _Ring(ctx, s, h)
    i0, j0, k0, l0 = (ctx.intro() for _ in range(4))
    add, neg = s.add, s.neg
    split = congr_args(
        ctx, add, (add(i0, k0), neg(add(j0, l0))), (ctx.refl(add(i0, k0)), r.law(neg_add, j0, l0))
    )
    target = add(add(i0, k0), add(neg(j0), neg(l0)))
    same = r.semiring().ring_eq(add(add(i0, neg(j0)), add(k0, neg(l0))), target)
    ctx.exact(ctx.trans(same, ctx.symm(split)))


@ring.theorem
def dec_mul() -> Prop:
    add, mul, neg = R.add, R.mul, R.neg
    left = mul(add(i, neg(j)), add(k, neg(l)))
    right = add(add(mul(i, k), mul(j, l)), neg(add(mul(i, l), mul(j, k))))
    return R.forall(ForAll([i, j, k, l], Eq(left, right)))


@ring.proof(dec_mul)
def _prove_dec_mul(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    r = _Ring(ctx, s, h)
    i0, j0, k0, l0 = (ctx.intro() for _ in range(4))
    add, mul, neg = s.add, s.mul, s.neg
    semi = r.semiring()
    terms = (mul(i0, k0), mul(i0, neg(l0)), mul(neg(j0), k0), mul(neg(j0), neg(l0)))
    expanded = add(add(add(terms[0], terms[1]), terms[2]), terms[3])
    first = semi.ring_eq(mul(add(i0, neg(j0)), add(k0, neg(l0))), expanded)
    signs = (
        ctx.refl(terms[0]),
        r.law(mul_neg, i0, l0),
        r.law(neg_mul, j0, k0),
        r.law(neg_mul_neg, j0, l0),
    )
    news = [f.prop.sides[1] for f in signs]
    step = congr_args(
        ctx,
        lambda w, x, y, z: add(add(add(w, x), y), z),
        terms,
        signs,
    )
    rhs = add(add(mul(i0, k0), mul(j0, l0)), neg(add(mul(i0, l0), mul(j0, k0))))
    split = congr_args(
        ctx,
        add,
        (add(mul(i0, k0), mul(j0, l0)), neg(add(mul(i0, l0), mul(j0, k0)))),
        (ctx.refl(add(mul(i0, k0), mul(j0, l0))), r.law(neg_add, mul(i0, l0), mul(j0, k0))),
    )
    middle = add(add(add(news[0], news[1]), news[2]), news[3])
    last = semi.ring_eq(middle, split.prop.sides[1])
    ctx.exact(chain(ctx, first, step, last, ctx.symm(split)))
    del rhs


@ring.theorem
def dec_neg() -> Prop:
    add, neg = R.add, R.neg
    return R.forall(ForAll([i, j], Eq(neg(add(i, neg(j))), add(j, neg(i)))))


@ring.proof(dec_neg)
def _prove_dec_neg(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    r = _Ring(ctx, s, h)
    i0, j0 = ctx.intro(), ctx.intro()
    add, neg = s.add, s.neg
    moved = congr_args(ctx, add, (neg(i0), neg(neg(j0))), (ctx.refl(neg(i0)), r.law(neg_neg, j0)))
    ctx.exact(chain(ctx, r.law(neg_add, i0, neg(j0)), moved, r.get("add_comm", neg(i0), j0)))


@ring.theorem
def dec_eq() -> Prop:
    add, neg = R.add, R.neg
    hyp = Eq(add(i, l), add(k, j))
    return R.forall(ForAll([i, j, k, l], hyp >> Eq(add(i, neg(j)), add(k, neg(l)))))


@ring.proof(dec_eq)
def _prove_dec_eq(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    r = _Ring(ctx, s, h)
    i0, j0, k0, l0 = (ctx.intro() for _ in range(4))
    same = ctx.intro()
    add, neg = s.add, s.neg
    semi = r.semiring()
    both = add(j0, l0)

    def back(x: Term, y: Term, z: Term) -> Fact:
        """(x + −y) + (j + l) = x + z when {y, z} = {j, l}: via (x + z) + (y + −y)."""
        moved = semi.ring_eq(add(add(x, neg(y)), both), add(add(x, z), add(y, neg(y))))
        cancel = congr_args(
            ctx, add, (add(x, z), add(y, neg(y))), (ctx.refl(add(x, z)), r.get("add_neg", y))
        )
        return chain(ctx, moved, cancel, r.monoid_law(G.mul_one, add(x, z)))

    total = chain(ctx, back(i0, j0, l0), same, ctx.symm(back(k0, l0, j0)))
    ctx.exact(ctx.mp(r.law(add_right_cancel, both, add(i0, neg(j0)), add(k0, neg(l0))), total))


@ring.theorem
def sub_eq_zero() -> Prop:
    """a − b = 0 ↔ a = b."""
    return R.forall(ForAll([a, b], Iff(Eq(R.add(a, R.neg(b)), R.zero), Eq(a, b))))


@ring.proof(sub_eq_zero)
def _prove_sub_eq_zero(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    r = _Ring(ctx, s, h)
    a0, b0 = ctx.intro(), ctx.intro()
    add, neg = s.add, s.neg
    ctx.split()
    zero_diff = ctx.intro()
    negs = ctx.mp(r.law(neg_unique, a0, neg(b0)), zero_diff)  # −b = −a
    flipped = congr_args(ctx, neg, (neg(b0),), (negs,))
    ctx.exact(ctx.symm(chain(ctx, ctx.symm(r.law(neg_neg, b0)), flipped, r.law(neg_neg, a0))))
    same = ctx.intro()
    moved = congr_args(ctx, add, (a0, neg(b0)), (same, ctx.refl(neg(b0))))
    ctx.exact(ctx.trans(moved, r.get("add_neg", b0)))


# --- ideals ----------------------------------------------------------------------------


def _trivial(ctx: ProofContext) -> None:
    ctx.exact(ctx.intro())


@ring.theorem
def ideal_univ() -> Prop:
    return ForAll(list(R.ops), is_ideal(R.add, R.mul, R.zero, R.neg, univ(A)))


@ring.proof(ideal_univ)
def _prove_ideal_univ(ctx: ProofContext) -> None:
    for _ in R.ops:
        ctx.intro()
    ctx.split()
    ctx.split()
    ctx.split()
    _trivial(ctx)
    for binders in (4, 2, 3):
        for _ in range(binders):
            ctx.intro()
        _trivial(ctx)


@ring.theorem
def ideal_zero() -> Prop:
    x = Var("x", A)
    return R.forall(is_ideal(R.add, R.mul, R.zero, R.neg, Lam(x, Eq(x, R.zero))))


@ring.proof(ideal_zero)
def _prove_ideal_zero(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    r = _Ring(ctx, s, h)
    add, mul, zero, neg = s.add, s.mul, s.zero, s.neg
    ctx.split()
    ctx.split()
    ctx.split()
    ctx.rfl()
    x0, y0 = ctx.intro(), ctx.intro()
    hx, hy = ctx.intro(), ctx.intro()
    ctx.exact(chain(ctx, congr_args(ctx, add, (x0, y0), (hx, hy)), r.monoid_law(G.mul_one, zero)))
    x0 = ctx.intro()
    hx = ctx.intro()
    ctx.exact(chain(ctx, congr_args(ctx, neg, (x0,), (hx,)), r.law(neg_zero)))
    r0, x0 = ctx.intro(), ctx.intro()
    hx = ctx.intro()
    moved = congr_args(ctx, mul, (r0, x0), (ctx.refl(r0), hx))
    ctx.exact(ctx.trans(moved, ctx.spec(r.semiring().law("mul_zero"), r0)))


@ring.theorem
def ideal_inter() -> Prop:
    ideal_s = is_ideal(R.add, R.mul, R.zero, R.neg, S)
    ideal_t = is_ideal(R.add, R.mul, R.zero, R.neg, T)
    both = is_ideal(R.add, R.mul, R.zero, R.neg, inter(S, T))
    return ForAll([*R.ops, S, T], ideal_s >> (ideal_t >> both))


@ring.proof(ideal_inter)
def _prove_ideal_inter(ctx: ProofContext) -> None:
    for _ in range(len(R.ops) + 2):
        ctx.intro()
    hs, ht = ctx.intro(), ctx.intro()
    ctx.split()
    ctx.split()
    ctx.split()
    ctx.exact(ctx.and_intro(_get(ctx, hs, "lll"), _get(ctx, ht, "lll")))
    for path, binders, members in (("llr", 2, 2), ("lr", 1, 1), ("r", 2, 1)):
        bound = [ctx.intro() for _ in range(binders)]
        hyps = [ctx.intro() for _ in range(members)]
        sides = []
        for pick, fact in ((ctx.and_left, hs), (ctx.and_right, ht)):
            law = ctx.spec(_get(ctx, fact, path), *bound)
            for hyp in hyps:
                law = ctx.mp(law, pick(hyp))
            sides.append(law)
        ctx.exact(ctx.and_intro(*sides))


@ring.theorem
def ideal_eq_univ() -> Prop:
    """An ideal containing 1 contains everything."""
    x = Var("x", A)
    ideal = is_ideal(R.add, R.mul, R.zero, R.neg, S)
    return R.forall(ForAll(S, ideal >> (S(R.one) >> ForAll(x, S(x)))))


@ring.proof(ideal_eq_univ)
def _prove_ideal_eq_univ(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommRing)
    ctx.intro()
    ideal = ctx.intro()
    has_one = ctx.intro()
    x0 = ctx.intro()
    absorbed = ctx.mp(ctx.spec(_get(ctx, ideal, "r"), x0, s.one), has_one)  # x·1 ∈ S
    unit = ctx.spec(_Ring(ctx, s, h).semiring().law("mul_one"), x0)
    ctx.exact(ctx.subst(unit, absorbed))


# --- ring homomorphisms ----------------------------------------------------------------

R1 = CommRing.over(A, ("add1", "mul1", "zero1", "one1", "neg1"))
R2 = CommRing.over(B, ("add2", "mul2", "zero2", "one2", "neg2"))
f = Var("f", Fun(A, B))


def _hom_statement(body: Prop) -> Prop:
    hom = is_ring_hom(R1.add, R1.mul, R1.one, R2.add, R2.mul, R2.one, f)
    return R1.forall(R2.forall(ForAll(f, hom >> body)))


class _RingHom:
    def __init__(self, ctx: ProofContext) -> None:
        self.ctx = ctx
        self.s1, self.h1 = _open(ctx, CommRing, A)
        self.s2, self.h2 = _open(ctx, CommRing, B)
        self.f, self.hf = ctx.intro(), ctx.intro()
        self.r1, self.r2 = _Ring(ctx, self.s1, self.h1), _Ring(ctx, self.s2, self.h2)

    def additive(self, law: object, *terms: Term) -> Fact:
        """A homomorphism theorem of alg.group at the additive groups."""
        ctx = self.ctx
        g1, g2 = self.r1, self.r2
        fact = ctx.spec(ctx.thm(law, sorts={"A": A, "B": B}), *g1.additive.ops)
        fact = ctx.spec(ctx.mp(fact, g1.additive_h), *g2.additive.ops)
        fact = ctx.spec(ctx.mp(fact, g2.additive_h), self.f)
        fact = ctx.mp(fact, _get(ctx, self.hf, "ll"))
        return ctx.spec(fact, *terms) if terms else fact


@ring.theorem
def ring_hom_zero() -> Prop:
    return _hom_statement(Eq(f(R1.zero), R2.zero))


@ring.proof(ring_hom_zero)
def _prove_ring_hom_zero(ctx: ProofContext) -> None:
    ctx.exact(_RingHom(ctx).additive(G.hom_one))


@ring.theorem
def ring_hom_neg() -> Prop:
    return _hom_statement(ForAll(a, Eq(f(R1.neg(a)), R2.neg(f(a)))))


@ring.proof(ring_hom_neg)
def _prove_ring_hom_neg(ctx: ProofContext) -> None:
    ctx.exact(_RingHom(ctx).additive(G.hom_inv))


@ring.theorem
def ring_hom_comp() -> Prop:
    ops = []
    for index, sort in ((1, A), (2, B), (3, C)):
        ops += [
            Var(f"add{index}", Fun(sort, sort, sort)),
            Var(f"mul{index}", Fun(sort, sort, sort)),
            Var(f"one{index}", sort),
        ]
    g = Var("g", Fun(B, C))
    hom_f = is_ring_hom(ops[0], ops[1], ops[2], ops[3], ops[4], ops[5], f)
    hom_g = is_ring_hom(ops[3], ops[4], ops[5], ops[6], ops[7], ops[8], g)
    hom = is_ring_hom(ops[0], ops[1], ops[2], ops[6], ops[7], ops[8], comp(g, f))
    return ForAll([*ops, f, g], hom_f >> (hom_g >> hom))


@ring.proof(ring_hom_comp)
def _prove_ring_hom_comp(ctx: ProofContext) -> None:
    ops = [ctx.intro() for _ in range(9)]
    f0, g0 = ctx.intro(), ctx.intro()
    hf, hg = ctx.intro(), ctx.intro()
    ctx.split()
    ctx.split()
    for index, path in ((0, "ll"), (1, "lr")):
        sorts = {"A": A, "B": B, "C": C}
        fact = ctx.spec(
            ctx.thm(G.hom_comp, sorts=sorts), ops[index], ops[3 + index], ops[6 + index]
        )
        fact = ctx.spec(fact, f0, g0)
        ctx.exact(ctx.mp(ctx.mp(fact, _get(ctx, hf, path)), _get(ctx, hg, path)))
    z = Var("_z", B)
    moved = ctx.congr(_get(ctx, hf, "r"), (z, g0(z)))
    ctx.exact(ctx.trans(moved, _get(ctx, hg, "r")))


@ring.theorem
def kernel_ideal() -> Prop:
    """The kernel of a ring homomorphism is an ideal."""
    return _hom_statement(is_ideal(R1.add, R1.mul, R1.zero, R1.neg, kernel(f, R2.zero)))


@ring.proof(kernel_ideal)
def _prove_kernel_ideal(ctx: ProofContext) -> None:
    hm = _RingHom(ctx)
    f0 = hm.f
    add2, mul2, zero2, neg2 = hm.s2.add, hm.s2.mul, hm.s2.zero, hm.s2.neg
    ctx.split()
    ctx.split()
    ctx.split()
    ctx.exact(hm.additive(G.hom_one))
    x0, y0 = ctx.intro(), ctx.intro()
    hx, hy = ctx.intro(), ctx.intro()
    both = congr_args(ctx, add2, (f0(x0), f0(y0)), (hx, hy))
    add_hom = ctx.spec(_get(ctx, hm.hf, "ll"), x0, y0)
    ctx.exact(chain(ctx, add_hom, both, hm.r2.monoid_law(G.mul_one, zero2)))
    x0 = ctx.intro()
    hx = ctx.intro()
    moved = congr_args(ctx, neg2, (f0(x0),), (hx,))
    ctx.exact(chain(ctx, hm.additive(G.hom_inv, x0), moved, hm.r2.law(neg_zero)))
    r0, x0 = ctx.intro(), ctx.intro()
    hx = ctx.intro()
    mul_hom = ctx.spec(_get(ctx, hm.hf, "lr"), r0, x0)
    moved = congr_args(ctx, mul2, (f0(r0), f0(x0)), (ctx.refl(f0(r0)), hx))
    zero_right = ctx.spec(hm.r2.semiring().law("mul_zero"), f0(r0))
    ctx.exact(chain(ctx, mul_hom, moved, zero_right))
