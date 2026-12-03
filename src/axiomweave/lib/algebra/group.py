"""Monoids and groups (`alg.group`, M13, language-spec §24.4).

Every theorem is a schema over the carrier A (maps: A, B, C) and states the structure
as the first premise after its operations: ∀mul one inv. is_group(mul, one, inv) → ….
No axiom is used. Powers are functions pw : Nat → A → A satisfying the defining
equations `is_npow` (recursion into a sort parameter needs the recursor of M14).
"""

from typing import Any

from axiomweave import Eq, ForAll, Fun, Iff, Lam, Prop, SortParam, Term, Theory, Var
from axiomweave.core.expressions import Sort
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.algebra.structures import (
    CommGroup,
    CommMonoid,
    Group,
    Monoid,
    Structure,
    is_group_hom,
    is_normal,
    is_npow,
    is_subgroup,
    kernel,
)
from axiomweave.lib.arithmetic.peano import Nat, arith, succ, zero
from axiomweave.lib.arithmetic.peano import add as nat_add
from axiomweave.lib.arithmetic.peano import add_succ as nat_add_succ
from axiomweave.lib.arithmetic.peano import add_zero as nat_add_zero
from axiomweave.lib.arithmetic.peano import mul as nat_mul
from axiomweave.lib.arithmetic.peano import mul_succ as nat_mul_succ
from axiomweave.lib.arithmetic.peano import mul_zero as nat_mul_zero
from axiomweave.lib.hol.function import comp, injective
from axiomweave.lib.hol.set import image, inter, univ
from axiomweave.lib.numbers.quotient import chain, congr_args

group = Theory("alg.group", imports=[arith])


A, B, C = SortParam("A"), SortParam("B"), SortParam("C")
a, b, c, u = (Var(name, A) for name in ("a", "b", "c", "u"))
m, n = Var("m", Nat), Var("n", Nat)
M = Monoid.over(A)
CM = CommMonoid.over(A)
G = Group.over(A)
CG = CommGroup.over(A)
pw = Var("pw", Fun(Nat, A, A))
S, T = Var("S", Fun(A, Prop)), Var("T", Fun(A, Prop))


def _open[S_: Structure](ctx: ProofContext, cls: type[S_], carrier: Sort = A) -> tuple[S_, Fact]:
    """Introduce the operations and the structure hypothesis of a theorem."""
    ops = [ctx.intro() for _ in cls.names]
    return cls(carrier, *ops), ctx.intro()


def _nat_eq(ctx: ProofContext, law: object, *terms: Term) -> Fact:
    return ctx.spec(ctx.thm(law), *terms)


# --- monoids -------------------------------------------------------------------------


@group.theorem
def mul_assoc() -> Prop:
    return M.forall(ForAll([a, b, c], Eq(M.mul(M.mul(a, b), c), M.mul(a, M.mul(b, c)))))


@group.proof(mul_assoc)
def _prove_mul_assoc(ctx: ProofContext) -> None:
    _, h = _open(ctx, Monoid)
    ctx.exact(ctx.and_left(ctx.and_left(h)))


@group.theorem
def one_mul() -> Prop:
    return M.forall(ForAll(a, Eq(M.mul(M.one, a), a)))


@group.proof(one_mul)
def _prove_one_mul(ctx: ProofContext) -> None:
    _, h = _open(ctx, Monoid)
    ctx.exact(ctx.and_right(ctx.and_left(h)))


@group.theorem
def mul_one() -> Prop:
    return M.forall(ForAll(a, Eq(M.mul(a, M.one), a)))


@group.proof(mul_one)
def _prove_mul_one(ctx: ProofContext) -> None:
    _, h = _open(ctx, Monoid)
    ctx.exact(ctx.and_right(h))


@group.theorem
def one_unique() -> Prop:
    """A left identity is the identity."""
    return M.forall(ForAll(u, ForAll(a, Eq(M.mul(u, a), a)) >> Eq(u, M.one)))


@group.proof(one_unique)
def _prove_one_unique(ctx: ProofContext) -> None:
    s, h = _open(ctx, Monoid)
    u0 = ctx.intro()
    left = ctx.intro()
    ctx.exact(chain(ctx, ctx.symm(s.use(ctx, mul_one, h, u0)), ctx.spec(left, s.one)))


@group.theorem
def mul_comm() -> Prop:
    return CM.forall(ForAll([a, b], Eq(CM.mul(a, b), CM.mul(b, a))))


@group.proof(mul_comm)
def _prove_mul_comm(ctx: ProofContext) -> None:
    _, h = _open(ctx, CommMonoid)
    ctx.exact(ctx.and_right(h))


# --- powers ----------------------------------------------------------------------------


def _npow_statement(body: Prop) -> Prop:
    return M.forall(ForAll(pw, is_npow(M.mul, M.one, pw) >> body))


def _open_npow(ctx: ProofContext) -> tuple[Monoid, Fact, Any, Fact, Fact, Fact]:
    """The monoid, its hypothesis, pw, its equations, pw 0 x = 1 and pw (S n) x = pw n x · x."""
    s, h = _open(ctx, Monoid)
    p = ctx.intro()
    eqs = ctx.intro()
    return s, h, p, eqs, ctx.and_left(eqs), ctx.and_right(eqs)  # type: ignore[return-value]


@group.theorem
def npow_one() -> Prop:
    return _npow_statement(ForAll(a, Eq(pw(succ(zero), a), a)))


@group.proof(npow_one)
def _prove_npow_one(ctx: ProofContext) -> None:
    s, h, p, _eqs, base, step = _open_npow(ctx)
    a0 = ctx.intro()
    first = ctx.spec(step, zero, a0)  # pw 1 a = pw 0 a · a
    moved = congr_args(ctx, s.mul, (p(zero, a0), a0), (ctx.spec(base, a0), ctx.refl(a0)))
    ctx.exact(chain(ctx, first, moved, s.use(ctx, one_mul, h, a0)))


@group.theorem
def one_npow() -> Prop:
    return _npow_statement(ForAll(n, Eq(pw(n, M.one), M.one)))


@group.proof(one_npow)
def _prove_one_npow(ctx: ProofContext) -> None:
    s, h, p, _eqs, base, step = _open_npow(ctx)
    ctx.induction()
    ctx.exact(ctx.spec(base, s.one))
    n0 = ctx.intro()
    ih = ctx.intro()
    moved = congr_args(ctx, s.mul, (p(n0, s.one), s.one), (ih, ctx.refl(s.one)))
    ctx.exact(chain(ctx, ctx.spec(step, n0, s.one), moved, s.use(ctx, one_mul, h, s.one)))


@group.theorem
def npow_add() -> Prop:
    """x^(m+n) = x^m · x^n."""
    return _npow_statement(ForAll([a, m, n], Eq(pw(nat_add(m, n), a), M.mul(pw(m, a), pw(n, a)))))


@group.proof(npow_add)
def _prove_npow_add(ctx: ProofContext) -> None:
    s, h, p, _eqs, base, step = _open_npow(ctx)
    a0, m0 = ctx.intro(), ctx.intro()
    ctx.induction()
    # pw (m + 0) a = pw m a = pw m a · 1 = pw m a · pw 0 a
    plus = ctx.congr(_nat_eq(ctx, nat_add_zero, m0), (Var("_k", Nat), p(Var("_k", Nat), a0)))
    one_right = ctx.symm(s.use(ctx, mul_one, h, p(m0, a0)))
    back = congr_args(
        ctx, s.mul, (p(m0, a0), s.one), (ctx.refl(p(m0, a0)), ctx.symm(ctx.spec(base, a0)))
    )
    ctx.exact(chain(ctx, plus, one_right, back))
    n0 = ctx.intro()
    ih = ctx.intro()
    k = Var("_k", Nat)
    first = ctx.congr(_nat_eq(ctx, nat_add_succ, m0, n0), (k, p(k, a0)))  # pw (S(m+n)) a
    second = ctx.spec(step, nat_add(m0, n0), a0)  # = pw (m+n) a · a
    third = congr_args(ctx, s.mul, (p(nat_add(m0, n0), a0), a0), (ih, ctx.refl(a0)))
    fourth = s.use(ctx, mul_assoc, h, p(m0, a0), p(n0, a0), a0)
    fifth = congr_args(
        ctx,
        s.mul,
        (p(m0, a0), s.mul(p(n0, a0), a0)),
        (ctx.refl(p(m0, a0)), ctx.symm(ctx.spec(step, n0, a0))),
    )
    ctx.exact(chain(ctx, first, second, third, fourth, fifth))


@group.theorem
def npow_mul() -> Prop:
    """x^(m·n) = (x^m)^n."""
    return _npow_statement(ForAll([a, m, n], Eq(pw(nat_mul(m, n), a), pw(n, pw(m, a)))))


@group.proof(npow_mul)
def _prove_npow_mul(ctx: ProofContext) -> None:
    s, h, p, eqs, base, step = _open_npow(ctx)
    a0, m0 = ctx.intro(), ctx.intro()
    k = Var("_k", Nat)
    ctx.induction()
    zero_times = ctx.congr(_nat_eq(ctx, nat_mul_zero, m0), (k, p(k, a0)))
    ctx.exact(chain(ctx, zero_times, ctx.spec(base, a0), ctx.symm(ctx.spec(base, p(m0, a0)))))
    n0 = ctx.intro()
    ih = ctx.intro()
    first = ctx.congr(_nat_eq(ctx, nat_mul_succ, m0, n0), (k, p(k, a0)))  # pw (m·n + m) a
    second = _use_npow(ctx, s, h, p, eqs, npow_add, a0, nat_mul(m0, n0), m0)
    third = congr_args(ctx, s.mul, (p(nat_mul(m0, n0), a0), p(m0, a0)), (ih, ctx.refl(p(m0, a0))))
    fourth = ctx.symm(ctx.spec(step, n0, p(m0, a0)))
    ctx.exact(chain(ctx, first, second, third, fourth))


def _use_npow(
    ctx: ProofContext, s: Monoid, h: Fact, p: Any, eqs: Fact, law: object, *terms: Term
) -> Fact:
    """A power law at the monoid s and the power function p with equations `eqs`."""
    return ctx.spec(ctx.mp(ctx.spec(s.use(ctx, law, h), p), eqs), *terms)


class _MonoidLaws:
    """Equational steps in a monoid s with hypothesis h."""

    def __init__(self, ctx: ProofContext, s: Monoid, h: Fact) -> None:
        self.ctx, self.s, self.h = ctx, s, h

    def assoc(self, x: Term, y: Term, z: Term) -> Fact:
        return self.s.use(self.ctx, mul_assoc, self.h, x, y, z)

    def one_mul(self, x: Term) -> Fact:
        return self.s.use(self.ctx, one_mul, self.h, x)

    def mul_one(self, x: Term) -> Fact:
        return self.s.use(self.ctx, mul_one, self.h, x)

    def left(self, x: Term, fact: Fact) -> Fact:
        """x·t = x·u from t = u."""
        t, _ = fact.prop.sides
        return congr_args(self.ctx, self.s.mul, (x, t), (self.ctx.refl(x), fact))

    def right(self, fact: Fact, y: Term) -> Fact:
        """t·y = u·y from t = u."""
        t, _ = fact.prop.sides
        return congr_args(self.ctx, self.s.mul, (t, y), (fact, self.ctx.refl(y)))


@group.theorem
def mul_npow() -> Prop:
    """(xy)^n = x^n y^n in a commutative monoid."""
    statement = ForAll([a, b, n], Eq(pw(n, CM.mul(a, b)), CM.mul(pw(n, a), pw(n, b))))
    return CM.forall(ForAll(pw, is_npow(CM.mul, CM.one, pw) >> statement))


@group.proof(mul_npow)
def _prove_mul_npow(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommMonoid)
    p = ctx.intro()
    eqs = ctx.intro()
    base, step = ctx.and_left(eqs), ctx.and_right(eqs)
    law = _MonoidLaws(ctx, s.monoid, s.part(ctx, h, "monoid"))
    a0, b0 = ctx.intro(), ctx.intro()
    mul, e = s.mul, s.one
    ab = mul(a0, b0)
    ctx.induction()
    both = congr_args(
        ctx, mul, (e, e), (ctx.symm(ctx.spec(base, a0)), ctx.symm(ctx.spec(base, b0)))
    )
    ctx.exact(chain(ctx, ctx.spec(base, ab), ctx.symm(law.one_mul(e)), both))
    n0 = ctx.intro()
    ih = ctx.intro()
    big_p, big_q = p(n0, a0), p(n0, b0)
    inner = chain(
        ctx,
        ctx.symm(law.assoc(big_q, a0, b0)),
        law.right(ctx.spec(ctx.and_right(h), big_q, a0), b0),
        law.assoc(a0, big_q, b0),
    )  # Q·(a·b) = a·(Q·b)
    ctx.exact(
        chain(
            ctx,
            ctx.spec(step, n0, ab),
            law.right(ih, ab),
            law.assoc(big_p, big_q, ab),
            law.left(big_p, inner),
            ctx.symm(law.assoc(big_p, a0, mul(big_q, b0))),
            congr_args(
                ctx,
                mul,
                (mul(big_p, a0), mul(big_q, b0)),
                (ctx.symm(ctx.spec(step, n0, a0)), ctx.symm(ctx.spec(step, n0, b0))),
            ),
        )
    )


class _GroupLaws(_MonoidLaws):
    def __init__(self, ctx: ProofContext, s: Group, h: Fact) -> None:
        super().__init__(ctx, s.monoid, s.part(ctx, h, "monoid"))
        self.group, self.group_h = s, h

    def inv_mul(self, x: Term) -> Fact:
        """x⁻¹·x = 1."""
        return self.group.use(self.ctx, inv_mul_cancel, self.group_h, x)

    def mul_inv(self, x: Term) -> Fact:
        """x·x⁻¹ = 1."""
        return self.group.use(self.ctx, mul_inv_cancel, self.group_h, x)

    def law(self, theorem: object, *terms: Term) -> Fact:
        return self.group.use(self.ctx, theorem, self.group_h, *terms)


# --- groups ----------------------------------------------------------------------------


@group.theorem
def inv_mul_cancel() -> Prop:
    return G.forall(ForAll(a, Eq(G.mul(G.inv(a), a), G.one)))


@group.proof(inv_mul_cancel)
def _prove_inv_mul_cancel(ctx: ProofContext) -> None:
    _, h = _open(ctx, Group)
    ctx.exact(ctx.and_right(ctx.and_left(h)))


@group.theorem
def mul_inv_cancel() -> Prop:
    return G.forall(ForAll(a, Eq(G.mul(a, G.inv(a)), G.one)))


@group.proof(mul_inv_cancel)
def _prove_mul_inv_cancel(ctx: ProofContext) -> None:
    _, h = _open(ctx, Group)
    ctx.exact(ctx.and_right(h))


@group.theorem
def mul_left_cancel() -> Prop:
    return G.forall(ForAll([a, b, c], Eq(G.mul(a, b), G.mul(a, c)) >> Eq(b, c)))


@group.proof(mul_left_cancel)
def _prove_mul_left_cancel(ctx: ProofContext) -> None:
    s, h = _open(ctx, Group)
    g = _GroupLaws(ctx, s, h)
    a0, b0, c0 = ctx.intro(), ctx.intro(), ctx.intro()
    same = ctx.intro()
    i = s.inv(a0)
    ctx.exact(
        chain(
            ctx,
            ctx.symm(g.one_mul(b0)),
            g.right(ctx.symm(g.inv_mul(a0)), b0),
            g.assoc(i, a0, b0),
            g.left(i, same),
            ctx.symm(g.assoc(i, a0, c0)),
            g.right(g.inv_mul(a0), c0),
            g.one_mul(c0),
        )
    )


@group.theorem
def mul_right_cancel() -> Prop:
    return G.forall(ForAll([a, b, c], Eq(G.mul(b, a), G.mul(c, a)) >> Eq(b, c)))


@group.proof(mul_right_cancel)
def _prove_mul_right_cancel(ctx: ProofContext) -> None:
    s, h = _open(ctx, Group)
    g = _GroupLaws(ctx, s, h)
    a0, b0, c0 = ctx.intro(), ctx.intro(), ctx.intro()
    same = ctx.intro()
    i = s.inv(a0)
    ctx.exact(
        chain(
            ctx,
            ctx.symm(g.mul_one(b0)),
            g.left(b0, ctx.symm(g.mul_inv(a0))),
            ctx.symm(g.assoc(b0, a0, i)),
            g.right(same, i),
            g.assoc(c0, a0, i),
            g.left(c0, g.mul_inv(a0)),
            g.mul_one(c0),
        )
    )


@group.theorem
def inv_unique() -> Prop:
    """The inverse is unique: a·b = 1 → b = a⁻¹."""
    return G.forall(ForAll([a, b], Eq(G.mul(a, b), G.one) >> Eq(b, G.inv(a))))


@group.proof(inv_unique)
def _prove_inv_unique(ctx: ProofContext) -> None:
    s, h = _open(ctx, Group)
    g = _GroupLaws(ctx, s, h)
    a0, b0 = ctx.intro(), ctx.intro()
    one = ctx.intro()
    both = ctx.trans(one, ctx.symm(g.mul_inv(a0)))  # a·b = a·a⁻¹
    ctx.exact(ctx.mp(g.law(mul_left_cancel, a0, b0, s.inv(a0)), both))


@group.theorem
def inv_inv() -> Prop:
    return G.forall(ForAll(a, Eq(G.inv(G.inv(a)), a)))


@group.proof(inv_inv)
def _prove_inv_inv(ctx: ProofContext) -> None:
    s, h = _open(ctx, Group)
    g = _GroupLaws(ctx, s, h)
    a0 = ctx.intro()
    ctx.exact(ctx.symm(ctx.mp(g.law(inv_unique, s.inv(a0), a0), g.inv_mul(a0))))


@group.theorem
def inv_one() -> Prop:
    return G.forall(Eq(G.inv(G.one), G.one))


@group.proof(inv_one)
def _prove_inv_one(ctx: ProofContext) -> None:
    s, h = _open(ctx, Group)
    g = _GroupLaws(ctx, s, h)
    e = s.one
    ctx.exact(ctx.symm(ctx.mp(g.law(inv_unique, e, e), g.one_mul(e))))


@group.theorem
def mul_inv_rev() -> Prop:
    """(a·b)⁻¹ = b⁻¹·a⁻¹."""
    return G.forall(ForAll([a, b], Eq(G.inv(G.mul(a, b)), G.mul(G.inv(b), G.inv(a)))))


@group.proof(mul_inv_rev)
def _prove_mul_inv_rev(ctx: ProofContext) -> None:
    s, h = _open(ctx, Group)
    g = _GroupLaws(ctx, s, h)
    a0, b0 = ctx.intro(), ctx.intro()
    mul, inv = s.mul, s.inv
    rev = mul(inv(b0), inv(a0))
    inner = chain(
        ctx,
        ctx.symm(g.assoc(b0, inv(b0), inv(a0))),
        g.right(g.mul_inv(b0), inv(a0)),
        g.one_mul(inv(a0)),
    )  # b·(b⁻¹·a⁻¹) = a⁻¹
    one = chain(ctx, g.assoc(a0, b0, rev), g.left(a0, inner), g.mul_inv(a0))
    ctx.exact(ctx.symm(ctx.mp(g.law(inv_unique, mul(a0, b0), rev), one)))


# --- subgroups -------------------------------------------------------------------------


def _trivial(ctx: ProofContext) -> None:
    """Close the goal ⊤ (⊥ → ⊥)."""
    ctx.exact(ctx.intro())


@group.theorem
def subgroup_univ() -> Prop:
    return ForAll(list(G.ops), is_subgroup(G.mul, G.one, G.inv, univ(A)))


@group.proof(subgroup_univ)
def _prove_subgroup_univ(ctx: ProofContext) -> None:
    for _ in G.ops:
        ctx.intro()
    ctx.split()
    ctx.split()
    _trivial(ctx)
    for _ in range(3):
        ctx.intro()
    _trivial(ctx)
    ctx.intro()
    _trivial(ctx)


@group.theorem
def subgroup_trivial() -> Prop:
    x = Var("x", A)
    return G.forall(is_subgroup(G.mul, G.one, G.inv, Lam(x, Eq(x, G.one))))


@group.proof(subgroup_trivial)
def _prove_subgroup_trivial(ctx: ProofContext) -> None:
    s, h = _open(ctx, Group)
    g = _GroupLaws(ctx, s, h)
    e = s.one
    ctx.split()
    ctx.split()
    ctx.rfl()
    x0, y0 = ctx.intro(), ctx.intro()
    hx, hy = ctx.intro(), ctx.intro()
    ctx.exact(chain(ctx, congr_args(ctx, s.mul, (x0, y0), (hx, hy)), g.one_mul(e)))
    x0 = ctx.intro()
    hx = ctx.intro()
    ctx.exact(chain(ctx, congr_args(ctx, s.inv, (x0,), (hx,)), g.law(inv_one)))


@group.theorem
def subgroup_inter() -> Prop:
    sub_s = is_subgroup(G.mul, G.one, G.inv, S)
    sub_t = is_subgroup(G.mul, G.one, G.inv, T)
    both = is_subgroup(G.mul, G.one, G.inv, inter(S, T))
    return ForAll([*G.ops, S, T], sub_s >> (sub_t >> both))


@group.proof(subgroup_inter)
def _prove_subgroup_inter(ctx: ProofContext) -> None:
    for _ in range(5):
        ctx.intro()
    hs, ht = ctx.intro(), ctx.intro()
    ctx.split()
    ctx.split()
    ctx.exact(ctx.and_intro(ctx.and_left(ctx.and_left(hs)), ctx.and_left(ctx.and_left(ht))))
    x0, y0 = ctx.intro(), ctx.intro()
    hx, hy = ctx.intro(), ctx.intro()
    closed_s, closed_t = ctx.and_right(ctx.and_left(hs)), ctx.and_right(ctx.and_left(ht))
    in_s = ctx.mp(ctx.mp(ctx.spec(closed_s, x0, y0), ctx.and_left(hx)), ctx.and_left(hy))
    in_t = ctx.mp(ctx.mp(ctx.spec(closed_t, x0, y0), ctx.and_right(hx)), ctx.and_right(hy))
    ctx.exact(ctx.and_intro(in_s, in_t))
    x0 = ctx.intro()
    hx = ctx.intro()
    inv_s = ctx.mp(ctx.spec(ctx.and_right(hs), x0), ctx.and_left(hx))
    inv_t = ctx.mp(ctx.spec(ctx.and_right(ht), x0), ctx.and_right(hx))
    ctx.exact(ctx.and_intro(inv_s, inv_t))


@group.theorem
def normal_of_comm() -> Prop:
    """Every subgroup of a commutative group is normal."""
    sub = is_subgroup(CG.mul, CG.one, CG.inv, S)
    return CG.forall(ForAll(S, sub >> is_normal(CG.mul, CG.one, CG.inv, S)))


@group.proof(normal_of_comm)
def _prove_normal_of_comm(ctx: ProofContext) -> None:
    s, h = _open(ctx, CommGroup)
    g = _GroupLaws(ctx, s.group, s.part(ctx, h, "group"))
    ctx.intro()
    hs = ctx.intro()
    ctx.split()
    ctx.exact(hs)
    g0, x0 = ctx.intro(), ctx.intro()
    hx = ctx.intro()
    inv = s.inv
    swapped = g.right(ctx.spec(ctx.and_right(h), g0, x0), inv(g0))
    back = chain(ctx, swapped, g.assoc(x0, g0, inv(g0)), g.left(x0, g.mul_inv(g0)), g.mul_one(x0))
    ctx.rewrite(back)
    ctx.exact(hx)


# --- homomorphisms ---------------------------------------------------------------------

G1 = Group.over(A, ("mul1", "one1", "inv1"))
G2 = Group.over(B, ("mul2", "one2", "inv2"))
f = Var("f", Fun(A, B))


def _hom_statement(body: Prop) -> Prop:
    return G1.forall(G2.forall(ForAll(f, is_group_hom(G1.mul, G2.mul, f) >> body)))


class _Hom:
    """The two groups, their hypotheses, the map and its hypothesis of a hom theorem."""

    def __init__(self, ctx: ProofContext) -> None:
        self.ctx = ctx
        self.s1, self.h1 = _open(ctx, Group, A)
        self.s2, self.h2 = _open(ctx, Group, B)
        self.f, self.hf = ctx.intro(), ctx.intro()
        self.g1, self.g2 = _GroupLaws(ctx, self.s1, self.h1), _GroupLaws(ctx, self.s2, self.h2)

    def use(self, law: object, *terms: Term) -> Fact:
        ctx = self.ctx
        fact = ctx.spec(ctx.thm(law, sorts={"A": A, "B": B}), *self.s1.ops)
        fact = ctx.spec(ctx.mp(fact, self.h1), *self.s2.ops)
        fact = ctx.mp(ctx.spec(ctx.mp(fact, self.h2), self.f), self.hf)
        return ctx.spec(fact, *terms) if terms else fact

    def image(self, fact: Fact) -> Fact:
        """f t = f u from t = u."""
        z = Var("_z", A)
        return self.ctx.congr(fact, (z, self.f(z)))


@group.theorem
def hom_one() -> Prop:
    return _hom_statement(Eq(f(G1.one), G2.one))


@group.proof(hom_one)
def _prove_hom_one(ctx: ProofContext) -> None:
    hm = _Hom(ctx)
    e1, e2, f0 = hm.s1.one, hm.s2.one, hm.f
    twice = chain(
        ctx,
        ctx.symm(ctx.spec(hm.hf, e1, e1)),
        hm.image(hm.g1.one_mul(e1)),
        ctx.symm(hm.g2.mul_one(f0(e1))),
    )  # f1·f1 = f1·1
    ctx.exact(ctx.mp(hm.g2.law(mul_left_cancel, f0(e1), f0(e1), e2), twice))


@group.theorem
def hom_inv() -> Prop:
    return _hom_statement(ForAll(a, Eq(f(G1.inv(a)), G2.inv(f(a)))))


@group.proof(hom_inv)
def _prove_hom_inv(ctx: ProofContext) -> None:
    hm = _Hom(ctx)
    a0 = ctx.intro()
    i1, f0 = hm.s1.inv, hm.f
    one = chain(
        ctx,
        ctx.symm(ctx.spec(hm.hf, a0, i1(a0))),
        hm.image(hm.g1.mul_inv(a0)),
        hm.use(hom_one),
    )
    ctx.exact(ctx.mp(hm.g2.law(inv_unique, f0(a0), f0(i1(a0))), one))


@group.theorem
def hom_comp() -> Prop:
    mul1, mul2 = Var("mul1", Fun(A, A, A)), Var("mul2", Fun(B, B, B))
    mul3 = Var("mul3", Fun(C, C, C))
    g = Var("g", Fun(B, C))
    hom_f, hom_g = is_group_hom(mul1, mul2, f), is_group_hom(mul2, mul3, g)
    return ForAll(
        [mul1, mul2, mul3, f, g], hom_f >> (hom_g >> is_group_hom(mul1, mul3, comp(g, f)))
    )


@group.proof(hom_comp)
def _prove_hom_comp(ctx: ProofContext) -> None:
    for _ in range(3):
        ctx.intro()
    f0, g0 = ctx.intro(), ctx.intro()
    hf, hg = ctx.intro(), ctx.intro()
    x0, y0 = ctx.intro(), ctx.intro()
    z = Var("_z", B)
    first = ctx.congr(ctx.spec(hf, x0, y0), (z, g0(z)))
    ctx.exact(ctx.trans(first, ctx.spec(hg, f0(x0), f0(y0))))


@group.theorem
def kernel_normal() -> Prop:
    """The kernel of a homomorphism is a normal subgroup."""
    return _hom_statement(is_normal(G1.mul, G1.one, G1.inv, kernel(f, G2.one)))


@group.proof(kernel_normal)
def _prove_kernel_normal(ctx: ProofContext) -> None:
    hm = _Hom(ctx)
    m1, i1 = hm.s1.mul, hm.s1.inv
    m2, e2, i2 = hm.s2.mul, hm.s2.one, hm.s2.inv
    f0, g2 = hm.f, hm.g2
    ctx.split()
    ctx.split()
    ctx.split()
    ctx.exact(hm.use(hom_one))
    x0, y0 = ctx.intro(), ctx.intro()
    hx, hy = ctx.intro(), ctx.intro()
    both = congr_args(ctx, m2, (f0(x0), f0(y0)), (hx, hy))
    ctx.exact(chain(ctx, ctx.spec(hm.hf, x0, y0), both, g2.one_mul(e2)))
    x0 = ctx.intro()
    hx = ctx.intro()
    inv_one2 = g2.law(inv_one)
    ctx.exact(chain(ctx, hm.use(hom_inv, x0), congr_args(ctx, i2, (f0(x0),), (hx,)), inv_one2))
    g0, x0 = ctx.intro(), ctx.intro()
    hx = ctx.intro()
    fg = f0(g0)
    outer = ctx.spec(hm.hf, m1(g0, x0), i1(g0))
    parts = congr_args(
        ctx,
        m2,
        (f0(m1(g0, x0)), f0(i1(g0))),
        (ctx.spec(hm.hf, g0, x0), hm.use(hom_inv, g0)),
    )
    unit = g2.right(chain(ctx, g2.left(fg, hx), g2.mul_one(fg)), i2(fg))
    ctx.exact(chain(ctx, outer, parts, unit, g2.mul_inv(fg)))


@group.theorem
def image_subgroup() -> Prop:
    """The image of a homomorphism is a subgroup."""
    return _hom_statement(is_subgroup(G2.mul, G2.one, G2.inv, image(f, univ(A))))


@group.proof(image_subgroup)
def _prove_image_subgroup(ctx: ProofContext) -> None:
    hm = _Hom(ctx)
    m1, e1, i1 = hm.s1.mul, hm.s1.one, hm.s1.inv
    m2, i2, f0 = hm.s2.mul, hm.s2.inv, hm.f
    ctx.split()
    ctx.split()
    ctx.exists(e1)
    ctx.split()
    _trivial(ctx)
    ctx.exact(hm.use(hom_one))
    ctx.intro(), ctx.intro()
    in1, in2 = ctx.intro(), ctx.intro()
    x1, hx1 = ctx.obtain(in1)
    x2, hx2 = ctx.obtain(in2)
    ctx.exists(m1(x1, x2))
    ctx.split()
    _trivial(ctx)
    both = congr_args(ctx, m2, (f0(x1), f0(x2)), (ctx.and_right(hx1), ctx.and_right(hx2)))
    ctx.exact(ctx.trans(ctx.spec(hm.hf, x1, x2), both))
    ctx.intro()
    in0 = ctx.intro()
    x0, hx0 = ctx.obtain(in0)
    ctx.exists(i1(x0))
    ctx.split()
    _trivial(ctx)
    moved = congr_args(ctx, i2, (f0(x0),), (ctx.and_right(hx0),))
    ctx.exact(ctx.trans(hm.use(hom_inv, x0), moved))


@group.theorem
def injective_iff_kernel() -> Prop:
    """A homomorphism is injective iff its kernel is trivial."""
    x = Var("x", A)
    trivial = ForAll(x, Eq(f(x), G2.one) >> Eq(x, G1.one))
    return _hom_statement(Iff(injective(f), trivial))


@group.proof(injective_iff_kernel)
def _prove_injective_iff_kernel(ctx: ProofContext) -> None:
    hm = _Hom(ctx)
    m1, e1, i1 = hm.s1.mul, hm.s1.one, hm.s1.inv
    m2, f0, g1 = hm.s2.mul, hm.f, hm.g1
    ctx.split()
    inj = ctx.intro()
    x0 = ctx.intro()
    hx = ctx.intro()
    same = ctx.trans(hx, ctx.symm(hm.use(hom_one)))
    ctx.exact(ctx.mp(ctx.spec(inj, x0, e1), same))
    ker = ctx.intro()
    a0, b0 = ctx.intro(), ctx.intro()
    hab = ctx.intro()
    image_one = chain(
        ctx,
        ctx.spec(hm.hf, a0, i1(b0)),
        congr_args(ctx, m2, (f0(a0), f0(i1(b0))), (hab, hm.use(hom_inv, b0))),
        hm.g2.mul_inv(f0(b0)),
    )
    unit = ctx.mp(ctx.spec(ker, m1(a0, i1(b0))), image_one)  # a·b⁻¹ = 1
    ctx.exact(
        chain(
            ctx,
            ctx.symm(g1.mul_one(a0)),
            g1.left(a0, ctx.symm(g1.inv_mul(b0))),
            ctx.symm(g1.assoc(a0, i1(b0), b0)),
            g1.right(unit, b0),
            g1.one_mul(b0),
        )
    )
