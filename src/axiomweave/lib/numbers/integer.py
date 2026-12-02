"""The integers `num.int` (M12c, logic-spec §19.8, language-spec §20).

`Int` is the type of classes of pairs of natural numbers under
(x, y) ~ (u, v) ⇔ x + v = u + y, each class a binary predicate Nat → Nat → Prop. No
axiom is added: the type comes from `typedef`, and `mk`, `add`, `neg` and `mul` from
the lifting law T4 and constant specifications, so every theorem depends only on the
`arith` axioms, `hol.funext` and `hol.propext` (check with `--policy extensional`).

- `mk(x, y)` is the class of (x, y), that is x − y; `of_nat(n) = mk(n, 0)`.
- `Int(3)`, `Int(-2)` are literals: `mk(3, 0)` and `neg(mk(2, 0))`.
- `le(i, j)` is ∃n:Nat. i + of_nat(n) = j and `lt(i, j)` is ∃n. i + of_nat(S(n)) = j,
  abbreviations like the order on Nat (no new constants).
- `ring_eq(ctx, t, u)` proves a commutative ring identity between integer terms.
"""

from collections.abc import Sequence
from fractions import Fraction
from typing import Any

from axiomweave import Eq, Exists, ForAll, Fun, Iff, Lam, Prop, Term, Theory, Var
from axiomweave.core.expressions import _fresh_name
from axiomweave.errors import AxwTypeError
from axiomweave.language.linarith import LinearLaws, rule
from axiomweave.language.linform import declare_identities
from axiomweave.language.notation import binary_literal, register, typeset, view_of
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.language.ring import Algebra, prove_equal
from axiomweave.language.ring import classify as nat_classify
from axiomweave.lib.arithmetic.divisibility import (
    add_eq_zero_left,
    divisibility,
    mul_left_cancel,
)
from axiomweave.lib.arithmetic.divisibility import add_right_cancel as nat_add_right_cancel
from axiomweave.lib.arithmetic.order import le as nat_le
from axiomweave.lib.arithmetic.order import le_lt_or_eq as nat_le_lt_or_eq
from axiomweave.lib.arithmetic.order import le_total as nat_le_total
from axiomweave.lib.arithmetic.order import lt as nat_lt
from axiomweave.lib.arithmetic.order import lt_or_ge as nat_lt_or_ge
from axiomweave.lib.arithmetic.peano import (
    Nat,
    add_succ,
    numeral,
    numeral_value,
    succ,
    succ_ne_zero,
)
from axiomweave.lib.arithmetic.peano import add as nadd
from axiomweave.lib.arithmetic.peano import add_zero as nat_add_zero
from axiomweave.lib.arithmetic.peano import mul as nmul
from axiomweave.lib.arithmetic.peano import zero as nzero
from axiomweave.lib.hol.hol import hol
from axiomweave.lib.numbers.quotient import (
    Fresh,
    Quotient,
    Ring,
    Split,
    app_of,
    as_prop,
    chain,
    congr_args,
)

integer = Theory("num.int", imports=[divisibility, hol])

Rel = Fun(Nat, Nat, Prop)
C = Var("C", Rel)
u, v, x, y = (Var(name, Nat) for name in ("u", "v", "x", "y"))
_fresh = Fresh()


def _nat_vars(names: str, *avoid: Term) -> list[Term]:
    taken = {name for t in avoid for name, _ in t.free_vars()}
    result = []
    for name in names:
        fresh = name if name not in taken else _fresh_name(name, taken)
        taken.add(fresh)
        result.append(Var(fresh, Nat))
    return result


def cls(p: Term, q: Term) -> Term:
    """The class of (p, q): λu v. p + v = u + q."""
    u0, v0 = _nat_vars("uv", p, q)
    return Lam([u0, v0], Eq(nadd(p, v0), nadd(u0, q)))


def is_int(c: Term) -> Prop:
    return Exists([x, y], ForAll([u, v], Iff(as_prop(c(u, v)), Eq(nadd(x, v), nadd(u, y)))))


def pointwise(ctx: ProofContext, eq: Fact, fact: Fact, *args: Term) -> Fact:
    """G(ā) from F = G and F(ā), for F, G : Nat → Nat → Prop (or another relation type)."""
    left, _ = eq.prop.sides
    z = _fresh(left.sort, *args)
    return ctx.subst(eq, fact, (z, as_prop(z(*args))))


# --- Nat linear arithmetic with hypotheses --------------------------------------------


def nat_linear(
    ctx: ProofContext, lhs: Term, rhs: Term, facts: Sequence[tuple[Fact, Term | None]]
) -> Fact:
    """lhs = rhs from facts sₖ = tₖ (with coefficients cₖ, None for 1) when
    lhs + Σcₖtₖ = rhs + Σcₖsₖ is a polynomial identity over Nat."""
    scaled: list[Fact] = []
    for fact, coeff in facts:
        if coeff is not None:
            s, t = fact.prop.sides
            z = _fresh(Nat, coeff, s, t)
            fact = ctx.congr(fact, (z, nmul(coeff, z)))
        scaled.append(fact)
    sums = scaled[0]
    for fact in scaled[1:]:
        (s0, t0), (s1, _) = sums.prop.sides, fact.prop.sides
        sums = congr_args(ctx, nadd, (s0, s1), (sums, fact))
        del t0
    s_sum, t_sum = sums.prop.sides
    identity = prove_equal(ctx, nadd(lhs, t_sum), nadd(rhs, s_sum))
    z = _fresh(Nat, rhs, s_sum, t_sum)
    both = ctx.trans(identity, ctx.congr(sums, (z, nadd(rhs, z))))
    return ctx.mp(ctx.spec(ctx.thm(nat_add_right_cancel), t_sum, lhs, rhs), both)


# --- the type and its constructor ----------------------------------------------------

Int = integer.typedef("Int", Rel, Lam(C, is_int(C)))
a, b, c, d = (Var(name, Nat) for name in "abcd")


@integer.theorem
def mk_exists() -> Prop:
    g = Var("g", Fun(Nat, Nat, Int))
    return Exists(g, ForAll([x, y], Eq(Int.rep(g(x, y)), cls(x, y))))


@integer.proof(mk_exists)
def _prove_mk_exists(ctx: ProofContext) -> None:
    lift = ctx.lift(Int, Lam([x, y], cls(x, y)))
    closed = ctx.have(lift.prop.left)
    with ctx.focus():
        x0, y0 = ctx.intro(), ctx.intro()
        ctx.exists(x0)
        ctx.exists(y0)
        ctx.intro()
        ctx.intro()
        ctx.split()
        for _ in range(2):
            h = ctx.intro()
            ctx.exact(h)
    ctx.exact(ctx.mp(lift, closed))


mk: Any = integer.specify("mk", mk_exists)


def _rep_mk(ctx: ProofContext, p: Term, q: Term) -> Fact:
    """rep(mk p q) = cls(p, q)."""
    return ctx.spec(ctx.thm(mk), p, q)


@integer.theorem
def mk_eq() -> Prop:
    """mk a b = mk c d ↔ a + d = c + b."""
    return ForAll([a, b, c, d], Iff(Eq(mk(a, b), mk(c, d)), Eq(nadd(a, d), nadd(c, b))))


@integer.proof(mk_eq)
def _prove_mk_eq(ctx: ProofContext) -> None:
    a0, b0, c0, d0 = (ctx.intro() for _ in range(4))
    ctx.split()
    with ctx.focus():
        h = ctx.intro()
        own = pointwise(ctx, ctx.symm(_rep_mk(ctx, a0, b0)), ctx.refl(nadd(a0, b0)), a0, b0)
        moved = ctx.subst(h, own)  # rep(mk c d)(a, b)
        ctx.exact(ctx.symm(pointwise(ctx, _rep_mk(ctx, c0, d0), moved, a0, b0)))
    with ctx.focus():
        h = ctx.intro()  # a + d = c + b
        ctx.apply(ctx.spec(ctx.thm(Int.inj_law), mk(a0, b0), mk(c0, d0)))
        same = ctx.have(Eq(cls(a0, b0), cls(c0, d0)))
        with ctx.focus():
            u0 = ctx.funext("u")
            v0 = ctx.funext("v")
            ctx.propext()
            with ctx.focus():
                h1 = ctx.intro()  # a + v = u + b
                ctx.exact(
                    nat_linear(ctx, nadd(c0, v0), nadd(u0, d0), [(h1, None), (ctx.symm(h), None)])
                )
            with ctx.focus():
                h2 = ctx.intro()  # c + v = u + d
                ctx.exact(nat_linear(ctx, nadd(a0, v0), nadd(u0, b0), [(h2, None), (h, None)]))
        ctx.exact(chain(ctx, _rep_mk(ctx, a0, b0), same, ctx.symm(_rep_mk(ctx, c0, d0))))


@integer.theorem
def mk_surj() -> Prop:
    """Every integer is mk x y."""
    i = Var("i", Int)
    return ForAll(i, Exists([x, y], Eq(i, mk(x, y))))


@integer.proof(mk_surj)
def _prove_mk_surj(ctx: ProofContext) -> None:
    i0 = ctx.intro()
    x0, rest = ctx.obtain(ctx.spec(ctx.thm(Int.pred_law), i0))
    y0, hh = ctx.obtain(rest)
    ctx.exists(x0)
    ctx.exists(y0)
    ctx.apply(ctx.spec(ctx.thm(Int.inj_law), i0, mk(x0, y0)))
    same = ctx.have(Eq(Int.rep(i0), cls(x0, y0)))
    with ctx.focus():
        u0 = ctx.funext("u")
        v0 = ctx.funext("v")
        ctx.propext()
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(ctx.mp(ctx.and_left(ctx.spec(hh, u0, v0)), h))
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(ctx.mp(ctx.and_right(ctx.spec(hh, u0, v0)), h))
    ctx.exact(ctx.trans(same, ctx.symm(_rep_mk(ctx, x0, y0))))


def _base(ctx: ProofContext, r: Any, s: Any) -> Fact:
    return prove_equal(ctx, nadd(r[0], s[1]), nadd(s[0], r[1]))


Q = Quotient(integer, Int, mk, (Nat, Nat), mk_surj, mk_eq, _base)


# --- addition, negation, multiplication ---------------------------------------------------


def _f_add(r: Any, s: Any) -> tuple[Term, Term]:
    return nadd(r[0], s[0]), nadd(r[1], s[1])


def _f_neg(r: Any) -> tuple[Term, Term]:
    return r[1], r[0]


def _f_mul(r: Any, s: Any) -> tuple[Term, Term]:
    (p, q), (m, n) = r, s
    return nadd(nmul(p, m), nmul(q, n)), nadd(nmul(p, n), nmul(q, m))


def _intro_respects(
    ctx: ProofContext, arity: int
) -> tuple[list[list[Term]], list[list[Term]], list[Fact]]:
    rs = [[ctx.intro(), ctx.intro()] for _ in range(arity)]
    ss = [[ctx.intro(), ctx.intro()] for _ in range(arity)]
    rels = [Q.rel_of(ctx, r, s, ctx.intro()) for r, s in zip(rs, ss, strict=True)]
    return rs, ss, rels


@integer.theorem
def add_respects() -> Prop:
    return Q.respects(2, _f_add)


@integer.proof(add_respects)
def _prove_add_respects(ctx: ProofContext) -> None:
    rs, ss, (e1, e2) = _intro_respects(ctx, 2)
    left, right = _f_add(*rs), _f_add(*ss)
    rel = nat_linear(
        ctx, nadd(left[0], right[1]), nadd(right[0], left[1]), [(e1, None), (e2, None)]
    )
    ctx.exact(Q.mk_eq_of(ctx, left, right, rel))


@integer.theorem
def neg_respects() -> Prop:
    return Q.respects(1, _f_neg)


@integer.proof(neg_respects)
def _prove_neg_respects(ctx: ProofContext) -> None:
    rs, ss, (e1,) = _intro_respects(ctx, 1)
    left, right = _f_neg(*rs), _f_neg(*ss)
    rel = nat_linear(ctx, nadd(left[0], right[1]), nadd(right[0], left[1]), [(ctx.symm(e1), None)])
    ctx.exact(Q.mk_eq_of(ctx, left, right, rel))


@integer.theorem
def mul_respects() -> Prop:
    return Q.respects(2, _f_mul)


@integer.proof(mul_respects)
def _prove_mul_respects(ctx: ProofContext) -> None:
    rs, ss, (e1, e2) = _intro_respects(ctx, 2)
    (_, _), (c0, d0) = rs
    (a1, b1), _ = ss
    left, right = _f_mul(*rs), _f_mul(*ss)
    facts = [(e1, c0), (ctx.symm(e1), d0), (e2, a1), (ctx.symm(e2), b1)]
    rel = nat_linear(ctx, nadd(left[0], right[1]), nadd(right[0], left[1]), facts)
    ctx.exact(Q.mk_eq_of(ctx, left, right, rel))


add, add_mk = Q.lift("add", 2, _f_add, add_respects)
neg, neg_mk = Q.lift("neg", 1, _f_neg, neg_respects)
mul, mul_mk = Q.lift("mul", 2, _f_mul, mul_respects)


def of_nat(n: Term) -> Term:
    """The integer n: mk(n, 0)."""
    return mk(n, nzero)


zero: Term = of_nat(nzero)
one: Term = of_nat(succ(nzero))


def sub(i: Term, j: Term) -> Term:
    """i − j, written i + (−j)."""
    return add(i, neg(j))


def literal(value: int) -> Term:
    """`Int(3)` is mk(3, 0) and `Int(-2)` is −mk(2, 0)."""
    if type(value) is not int:
        raise AxwTypeError(f"Int literal expects an int, got {value!r}")
    return of_nat(numeral(value)) if value >= 0 else neg(of_nat(numeral(-value)))


Int.literal = literal


def _identity(name: str, count: int, build: Any, doc: str = "") -> Any:
    """A theorem ∀ī. lhs = rhs proved by representatives."""
    names = ("i", "j", "k", "l")[:count]
    variables = [Var(n, Int) for n in names]

    def statement() -> Prop:
        lhs, rhs = build(*variables)
        return ForAll(variables, Eq(lhs, rhs)) if variables else Eq(lhs, rhs)

    statement.__name__ = name
    statement.__doc__ = doc or None
    handle = integer.theorem(statement)

    @integer.proof(handle)
    def _prove(ctx: ProofContext) -> None:
        values = [ctx.intro() for _ in variables]
        lhs, rhs = build(*values)
        ctx.exact(Q.reduce_eq(ctx, lhs, rhs))

    return handle


# --- commutative ring laws (the semiring lemmas use the names of their `arith` twins) ---

add_zero = _identity("add_zero", 1, lambda i: (add(i, zero), i))
zero_add = _identity("zero_add", 1, lambda i: (add(zero, i), i))
add_comm = _identity("add_comm", 2, lambda i, j: (add(i, j), add(j, i)))
add_assoc = _identity("add_assoc", 3, lambda i, j, k: (add(add(i, j), k), add(i, add(j, k))))
add_right_comm = _identity(
    "add_right_comm", 3, lambda i, j, k: (add(add(i, j), k), add(add(i, k), j))
)
add_neg = _identity("add_neg", 1, lambda i: (add(i, neg(i)), zero))
neg_neg = _identity("neg_neg", 1, lambda i: (neg(neg(i)), i))
mul_zero = _identity("mul_zero", 1, lambda i: (mul(i, zero), zero))
zero_mul = _identity("zero_mul", 1, lambda i: (mul(zero, i), zero))
mul_one = _identity("mul_one", 1, lambda i: (mul(i, one), i))
one_mul = _identity("one_mul", 1, lambda i: (mul(one, i), i))
mul_comm = _identity("mul_comm", 2, lambda i, j: (mul(i, j), mul(j, i)))
mul_assoc = _identity("mul_assoc", 3, lambda i, j, k: (mul(mul(i, j), k), mul(i, mul(j, k))))
mul_right_comm = _identity(
    "mul_right_comm", 3, lambda i, j, k: (mul(mul(i, j), k), mul(mul(i, k), j))
)
mul_add = _identity("mul_add", 3, lambda i, j, k: (mul(i, add(j, k)), add(mul(i, j), mul(i, k))))
add_mul = _identity("add_mul", 3, lambda i, j, k: (mul(add(i, j), k), add(mul(i, k), mul(j, k))))

# decomposition t = t⁺ + (−t⁻) for `ring_eq` (quotient.Ring)
dec_atom = _identity("dec_atom", 1, lambda i: (i, add(i, neg(zero))))
dec_add = _identity(
    "dec_add",
    4,
    lambda i, j, k, l: (
        add(add(i, neg(j)), add(k, neg(l))),
        add(add(i, k), neg(add(j, l))),
    ),
)
dec_mul = _identity(
    "dec_mul",
    4,
    lambda i, j, k, l: (
        mul(add(i, neg(j)), add(k, neg(l))),
        add(add(mul(i, k), mul(j, l)), neg(add(mul(i, l), mul(j, k)))),
    ),
)
dec_neg = _identity("dec_neg", 2, lambda i, j: (neg(add(i, neg(j))), add(j, neg(i))))


@integer.theorem
def dec_eq() -> Prop:
    i, j, k, l = (Var(n, Int) for n in "ijkl")
    return ForAll([i, j, k, l], Eq(add(i, l), add(k, j)) >> Eq(add(i, neg(j)), add(k, neg(l))))


@integer.proof(dec_eq)
def _prove_dec_eq(ctx: ProofContext) -> None:
    i0, j0, k0, l0 = (ctx.intro() for _ in range(4))
    h = ctx.intro()
    rest = add(neg(j0), neg(l0))
    first = Q.reduce_eq(ctx, add(i0, neg(j0)), add(add(i0, l0), rest))
    z = Var("_z", Int)
    middle = ctx.congr(h, (z, add(z, rest)))
    last = Q.reduce_eq(ctx, add(add(k0, j0), rest), add(k0, neg(l0)))
    ctx.exact(chain(ctx, first, middle, last))


# embedding of the natural numbers, as used by `ring_eq`
_n1, _n2 = Var("m", Nat), Var("n", Nat)


@integer.theorem
def mk_split() -> Prop:
    return ForAll([_n1, _n2], Eq(mk(_n1, _n2), add(of_nat(_n1), neg(of_nat(_n2)))))


@integer.proof(mk_split)
def _prove_mk_split(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    ctx.exact(Q.reduce_eq(ctx, mk(m0, n0), add(of_nat(m0), neg(of_nat(n0)))))


def _nat_identity(name: str, count: int, build: Any) -> Any:
    variables = [_n1, _n2][:count]

    def statement() -> Prop:
        lhs, rhs = build(*variables)
        return ForAll(variables, Eq(lhs, rhs))

    statement.__name__ = name
    handle = integer.theorem(statement)

    @integer.proof(handle)
    def _prove(ctx: ProofContext) -> None:
        values = [ctx.intro() for _ in variables]
        ctx.exact(Q.reduce_eq(ctx, *build(*values)))

    return handle


of_nat_add = _nat_identity(
    "of_nat_add", 2, lambda m, n: (of_nat(nadd(m, n)), add(of_nat(m), of_nat(n)))
)
of_nat_mul = _nat_identity(
    "of_nat_mul", 2, lambda m, n: (of_nat(nmul(m, n)), mul(of_nat(m), of_nat(n)))
)
of_nat_succ = _nat_identity("of_nat_succ", 1, lambda m: (of_nat(succ(m)), add(of_nat(m), one)))


# --- ring identities -------------------------------------------------------------------


def _classify(term: Term) -> tuple[str, tuple[Term, ...]]:
    if term == zero:
        return "zero", ()
    if term == one:
        return "one", ()
    for kind, const in (("add", add), ("mul", mul)):
        args = app_of(term, const)
        if args is not None:
            return kind, args
    return "atom", ()


# Factored denominators of num.rat are products of atoms of_nat(S n): a higher degree.
ALGEBRA = Algebra("num.int", _classify, zero, one, add, mul, max_degree=16)


def _of_nat_expand(ctx: ProofContext, n: Term, factored: bool = False) -> tuple[Term, Fact]:
    """(E, of_nat(n) = E) with E built from 0, 1, +, × and of_nat(atom); when `factored`,
    of_nat(S x) is kept as a product of atoms of_nat(S m) where `_succ_factor` can."""
    kind, args = nat_classify(n)
    if kind == "zero":
        return zero, ctx.refl(zero)
    if kind == "succ":
        (m,) = args
        if factored:
            found = _succ_factor(ctx, m)
            if found is not None:
                return found
        law = ctx.spec(ctx.thm(of_nat_succ), m)
        e, fe = _of_nat_expand(ctx, m, factored)
        moved = congr_args(ctx, add, (of_nat(m), one), (fe, ctx.refl(one)))
        return add(e, one), chain(ctx, law, moved)
    if kind in ("add", "mul"):
        m, k = args
        law = ctx.spec(ctx.thm(of_nat_add if kind == "add" else of_nat_mul), m, k)
        em, fm = _of_nat_expand(ctx, m, factored)
        ek, fk = _of_nat_expand(ctx, k, factored)
        head = add if kind == "add" else mul
        moved = congr_args(ctx, head, (of_nat(m), of_nat(k)), (fm, fk))
        return head(em, ek), chain(ctx, law, moved)
    return of_nat(n), ctx.refl(of_nat(n))


@integer.theorem
def succ_prod() -> Prop:
    """(m·n + m + n) + 1 = (m + 1)(n + 1): the denominators of `num.rat`."""
    return ForAll(
        [_n1, _n2],
        Eq(
            of_nat(succ(nadd(nadd(nmul(_n1, _n2), _n1), _n2))),
            mul(of_nat(succ(_n1)), of_nat(succ(_n2))),
        ),
    )


@integer.proof(succ_prod)
def _prove_succ_prod(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    lhs = of_nat(succ(nadd(nadd(nmul(m0, n0), m0), n0)))
    ctx.exact(Q.reduce_eq(ctx, lhs, mul(of_nat(succ(m0)), of_nat(succ(n0)))))


def _succ_factor(ctx: ProofContext, x0: Term) -> tuple[Term, Fact] | None:
    """(E, of_nat(S x) = E) with E a product of of_nat(S atom), when x is built from atoms
    by (m, n) ↦ m·n + m + n; else None."""
    kind, args = nat_classify(x0)
    if kind == "zero":
        return one, ctx.refl(one)
    if kind == "atom":
        return of_nat(succ(x0)), ctx.refl(of_nat(succ(x0)))
    if kind == "succ" and not x0.free_vars():  # a numeral: 1 + … + 1
        return _of_nat_expand(ctx, succ(x0))
    if kind == "add":
        left, n0 = args
        if nat_classify(left)[0] == "add":
            prod, m0 = left._node[2]
            if app_of(prod, nmul) == (m0, n0):
                fm, fn = _succ_factor(ctx, m0), _succ_factor(ctx, n0)
                if fm is None or fn is None:
                    return None
                law = ctx.spec(ctx.thm(succ_prod), m0, n0)
                factors = (of_nat(succ(m0)), of_nat(succ(n0)))
                moved = congr_args(ctx, mul, factors, (fm[1], fn[1]))
                return mul(fm[0], fn[0]), chain(ctx, law, moved)
    return None


def _expand_factored(ctx: ProofContext, t: Term) -> Split | None:
    """Like `_expand`, but of_nat(S x) is a product of atoms of_nat(S n) when it can be
    (the denominators of `num.rat` stay products instead of polynomials)."""
    return _expand(ctx, t, True)


def _expand(ctx: ProofContext, t: Term, factored: bool = False) -> Split | None:
    args = app_of(t, mk)
    if args is None:
        return None
    p, q = args
    if q == nzero:
        e, fe = _of_nat_expand(ctx, p, factored)
        return e, None, fe
    split = ctx.spec(ctx.thm(mk_split), p, q)
    ep, fp = _of_nat_expand(ctx, p, factored)
    eq, fq = _of_nat_expand(ctx, q, factored)
    negated = congr_args(ctx, neg, (of_nat(q),), (fq,))
    moved = congr_args(ctx, add, (of_nat(p), neg(of_nat(q))), (fp, negated))
    return ep, eq, chain(ctx, split, moved)


RING = Ring("num.int", ALGEBRA, add, neg, mul, (_expand_factored, _expand))


def ring_eq(ctx: ProofContext, t: Term, u: Term) -> Fact:
    """t = u for a commutative ring identity between integer terms."""
    return RING.ring_eq(ctx, t, u)


def linear(ctx: ProofContext, lhs: Term, rhs: Term, facts: Any) -> Fact:
    """lhs = rhs from facts sₖ = tₖ and coefficients cₖ when lhs − rhs = Σcₖ(sₖ − tₖ)."""
    return RING.linear(ctx, lhs, rhs, facts)


# --- the embedding of Nat, cancellation --------------------------------------------------

i, j, k = (Var(name, Int) for name in "ijk")
m, n = Var("m", Nat), Var("n", Nat)


@integer.theorem
def of_nat_inj() -> Prop:
    return ForAll([m, n], Eq(of_nat(m), of_nat(n)) >> Eq(m, n))


@integer.proof(of_nat_inj)
def _prove_of_nat_inj(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    rel = Q.rel_of(ctx, (m0, nzero), (n0, nzero), ctx.intro())  # m + 0 = n + 0
    zero_right = ctx.thm(nat_add_zero)
    ctx.exact(chain(ctx, ctx.symm(ctx.spec(zero_right, m0)), rel, ctx.spec(zero_right, n0)))


@integer.theorem
def add_left_cancel() -> Prop:
    return ForAll([i, j, k], Eq(add(i, j), add(i, k)) >> Eq(j, k))


@integer.proof(add_left_cancel)
def _prove_add_left_cancel(ctx: ProofContext) -> None:
    i0, j0, k0 = ctx.intro(), ctx.intro(), ctx.intro()
    h = ctx.intro()
    z = Var("_z", Int)
    moved = ctx.congr(h, (z, add(neg(i0), z)))
    first = ring_eq(ctx, j0, add(neg(i0), add(i0, j0)))
    last = ring_eq(ctx, add(neg(i0), add(i0, k0)), k0)
    ctx.exact(chain(ctx, first, moved, last))


@integer.theorem
def add_right_cancel() -> Prop:
    return ForAll([k, i, j], Eq(add(i, k), add(j, k)) >> Eq(i, j))


@integer.proof(add_right_cancel)
def _prove_add_right_cancel(ctx: ProofContext) -> None:
    k0, i0, j0 = ctx.intro(), ctx.intro(), ctx.intro()
    h = ctx.intro()
    z = Var("_z", Int)
    moved = ctx.congr(h, (z, add(z, neg(k0))))
    first = ring_eq(ctx, i0, add(add(i0, k0), neg(k0)))
    last = ring_eq(ctx, add(add(j0, k0), neg(k0)), j0)
    ctx.exact(chain(ctx, first, moved, last))


@integer.theorem
def of_nat_succ_ne_zero() -> Prop:
    return ForAll(n, ~Eq(of_nat(succ(n)), zero))


@integer.proof(of_nat_succ_ne_zero)
def _prove_of_nat_succ_ne_zero(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    h = ctx.intro()
    same = ctx.mp(ctx.spec(ctx.thm(of_nat_inj), succ(n0), nzero), h)
    ctx.exact(ctx.mp(ctx.spec(ctx.thm(succ_ne_zero), n0), same))


@integer.theorem
def of_nat_ne_neg() -> Prop:
    """A natural number is not the negative of a positive one."""
    return ForAll([m, n], ~Eq(of_nat(m), neg(of_nat(succ(n)))))


@integer.proof(of_nat_ne_neg)
def _prove_of_nat_ne_neg(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    pos = of_nat(succ(n0))
    z = Var("_z", Int)
    total = chain(
        ctx,
        ring_eq(ctx, of_nat(nadd(m0, succ(n0))), add(of_nat(m0), pos)),
        ctx.congr(h, (z, add(z, pos))),
        ring_eq(ctx, add(neg(pos), pos), zero),
    )  # of_nat(m + S n) = 0
    same = ctx.mp(ctx.spec(ctx.thm(of_nat_inj), nadd(m0, succ(n0)), nzero), total)
    succ_form = ctx.trans(ctx.symm(ctx.spec(ctx.thm(add_succ), m0, n0)), same)
    ctx.exact(ctx.mp(ctx.spec(ctx.thm(succ_ne_zero), nadd(m0, n0)), succ_form))


@integer.theorem
def mul_succ_cancel() -> Prop:
    """Cancelling a positive factor: i·(n+1) = j·(n+1) → i = j."""
    factor = of_nat(succ(n))
    return ForAll([i, j, n], Eq(mul(i, factor), mul(j, factor)) >> Eq(i, j))


@integer.proof(mul_succ_cancel)
def _prove_mul_succ_cancel(ctx: ProofContext) -> None:
    i0, j0, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    h = ctx.intro()
    factor = of_nat(succ(n0))
    cache: dict[Term, Any] = {}
    fl, r = Q.mk_form(ctx, mul(i0, factor), cache)
    fr, s = Q.mk_form(ctx, mul(j0, factor), cache)
    rel = Q.rel_of(ctx, r, s, chain(ctx, ctx.symm(fl), h, fr))
    fi, (a0, b0) = cache[i0]
    fj, (c0, d0) = cache[j0]
    sn = succ(n0)
    product = chain(
        ctx,
        prove_equal(ctx, nmul(sn, nadd(a0, d0)), nadd(r[0], s[1])),
        rel,
        prove_equal(ctx, nadd(s[0], r[1]), nmul(sn, nadd(c0, b0))),
    )
    cancel = ctx.spec(ctx.thm(mul_left_cancel), sn, nadd(a0, d0), nadd(c0, b0))
    base = ctx.mp(ctx.mp(cancel, ctx.spec(ctx.thm(succ_ne_zero), n0)), product)
    ctx.exact(chain(ctx, fi, Q.mk_eq_of(ctx, (a0, b0), (c0, d0), base), ctx.symm(fj)))


# --- order --------------------------------------------------------------------------


def le(i: Term, j: Term) -> Prop:
    """i ≤ j, written ∃n:Nat. i + of_nat(n) = j."""
    for t in (i, j):
        if not isinstance(t, Term) or t.sort != Int:
            raise AxwTypeError(f"le expects terms of sort Int, got {t!r}")
    (n0,) = _nat_vars("n", i, j)
    return Exists(n0, Eq(add(i, of_nat(n0)), j))


def lt(i: Term, j: Term) -> Prop:
    """i < j, written ∃n:Nat. i + of_nat(S(n)) = j."""
    for t in (i, j):
        if not isinstance(t, Term) or t.sort != Int:
            raise AxwTypeError(f"lt expects terms of sort Int, got {t!r}")
    (n0,) = _nat_vars("n", i, j)
    return Exists(n0, Eq(add(i, of_nat(succ(n0))), j))


def _by_reps(
    ctx: ProofContext, lhs: Term, rhs: Term, facts: list[tuple[Fact, Term | None]]
) -> Fact:
    """lhs = rhs by representatives, the Nat relation by `nat_linear` from facts."""

    def base(ctx: ProofContext, r: Any, s: Any) -> Fact:
        return nat_linear(ctx, nadd(r[0], s[1]), nadd(s[0], r[1]), facts)

    return Q.reduce_eq(ctx, lhs, rhs, base)


@integer.theorem
def nat_cases() -> Prop:
    """A natural number is 0 or a successor (a Nat lemma used below)."""
    return ForAll(n, Eq(n, nzero) | Exists(m, Eq(n, succ(m))))


@integer.proof(nat_cases)
def _prove_nat_cases(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ctx.left()
        ctx.rfl()
    with ctx.focus():
        n0 = ctx.intro()
        ctx.intro()
        ctx.right()
        ctx.exists(n0)
        ctx.rfl()


@integer.theorem
def le_refl() -> Prop:
    return ForAll(i, le(i, i))


@integer.proof(le_refl)
def _prove_le_refl(ctx: ProofContext) -> None:
    i0 = ctx.intro()
    ctx.exists(nzero)
    ctx.exact(ctx.spec(ctx.thm(add_zero), i0))


@integer.theorem
def le_trans() -> Prop:
    return ForAll([i, j, k], le(i, j) >> (le(j, k) >> le(i, k)))


@integer.proof(le_trans)
def _prove_le_trans(ctx: ProofContext) -> None:
    i0, _, _ = ctx.intro(), ctx.intro(), ctx.intro()
    n0, e1 = ctx.obtain(ctx.intro())
    m0, e2 = ctx.obtain(ctx.intro())
    ctx.exists(nadd(n0, m0))
    z = Var("_z", Int)
    step = ring_eq(ctx, add(i0, of_nat(nadd(n0, m0))), add(add(i0, of_nat(n0)), of_nat(m0)))
    ctx.exact(chain(ctx, step, ctx.congr(e1, (z, add(z, of_nat(m0)))), e2))


@integer.theorem
def le_antisymm() -> Prop:
    return ForAll([i, j], le(i, j) >> (le(j, i) >> Eq(i, j)))


@integer.proof(le_antisymm)
def _prove_le_antisymm(ctx: ProofContext) -> None:
    i0, _ = ctx.intro(), ctx.intro()
    n0, e1 = ctx.obtain(ctx.intro())
    m0, e2 = ctx.obtain(ctx.intro())
    z = Var("_z", Int)
    loop = chain(
        ctx,
        ring_eq(ctx, add(i0, of_nat(nadd(n0, m0))), add(add(i0, of_nat(n0)), of_nat(m0))),
        ctx.congr(e1, (z, add(z, of_nat(m0)))),
        e2,
        ring_eq(ctx, i0, add(i0, zero)),
    )
    total = ctx.mp(ctx.spec(ctx.thm(add_left_cancel), i0, of_nat(nadd(n0, m0)), zero), loop)
    nat_sum = ctx.mp(ctx.spec(ctx.thm(of_nat_inj), nadd(n0, m0), nzero), total)
    n_zero = ctx.mp(ctx.spec(ctx.thm(add_eq_zero_left), n0, m0), nat_sum)
    ctx.exact(ctx.trans(ctx.symm(ctx.spec(ctx.thm(add_zero), i0)), ctx.subst(n_zero, e1)))


@integer.theorem
def le_total() -> Prop:
    return ForAll([i, j], le(i, j) | le(j, i))


@integer.proof(le_total)
def _prove_le_total(ctx: ProofContext) -> None:
    i0, j0 = ctx.intro(), ctx.intro()
    (a0, b0), ei = Q.obtain(ctx, i0)
    (c0, d0), ej = Q.obtain(ctx, j0)
    ctx.rewrite(ei)
    ctx.rewrite(ej)
    first, second = ctx.cases(ctx.spec(ctx.thm(nat_le_total), nadd(a0, d0), nadd(c0, b0)))
    for side, fact, (x0, y0) in (
        ("left", first, (mk(a0, b0), mk(c0, d0))),
        ("right", second, (mk(c0, d0), mk(a0, b0))),
    ):
        with ctx.focus():
            getattr(ctx, side)()
            k0, f = ctx.obtain(fact)
            ctx.exists(k0)
            ctx.exact(_by_reps(ctx, add(x0, of_nat(k0)), y0, [(f, None)]))


@integer.theorem
def add_le_add_left() -> Prop:
    return ForAll([i, j, k], le(i, j) >> le(add(k, i), add(k, j)))


@integer.proof(add_le_add_left)
def _prove_add_le_add_left(ctx: ProofContext) -> None:
    i0, _, k0 = ctx.intro(), ctx.intro(), ctx.intro()
    n0, e = ctx.obtain(ctx.intro())
    ctx.exists(n0)
    z = Var("_z", Int)
    step = ring_eq(ctx, add(add(k0, i0), of_nat(n0)), add(k0, add(i0, of_nat(n0))))
    ctx.exact(ctx.trans(step, ctx.congr(e, (z, add(k0, z)))))


@integer.theorem
def mul_nonneg() -> Prop:
    return ForAll([i, j], le(zero, i) >> (le(zero, j) >> le(zero, mul(i, j))))


@integer.proof(mul_nonneg)
def _prove_mul_nonneg(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    n0, e1 = ctx.obtain(ctx.intro())
    m0, e2 = ctx.obtain(ctx.intro())
    ctx.exists(nmul(n0, m0))
    left, right = add(zero, of_nat(n0)), add(zero, of_nat(m0))
    step = ring_eq(ctx, add(zero, of_nat(nmul(n0, m0))), mul(left, right))
    ctx.exact(ctx.trans(step, congr_args(ctx, mul, (left, right), (e1, e2))))


@integer.theorem
def mul_pos() -> Prop:
    return ForAll([i, j], lt(zero, i) >> (lt(zero, j) >> lt(zero, mul(i, j))))


@integer.proof(mul_pos)
def _prove_mul_pos(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    n0, e1 = ctx.obtain(ctx.intro())
    m0, e2 = ctx.obtain(ctx.intro())
    witness = nadd(nadd(nmul(n0, m0), n0), m0)
    ctx.exists(witness)
    left, right = add(zero, of_nat(succ(n0))), add(zero, of_nat(succ(m0)))
    step = ring_eq(ctx, add(zero, of_nat(succ(witness))), mul(left, right))
    ctx.exact(ctx.trans(step, congr_args(ctx, mul, (left, right), (e1, e2))))


@integer.theorem
def zero_lt_one() -> Prop:
    return lt(zero, one)


@integer.proof(zero_lt_one)
def _prove_zero_lt_one(ctx: ProofContext) -> None:
    ctx.exists(nzero)
    ctx.exact(ctx.spec(ctx.thm(zero_add), one))


def _succ_absurd(ctx: ProofContext, i0: Term, n0: Term, e: Fact) -> Fact:
    """⊥ from e : i + of_nat(S n) = i."""
    loop = ctx.trans(e, ring_eq(ctx, i0, add(i0, zero)))
    total = ctx.mp(ctx.spec(ctx.thm(add_left_cancel), i0, of_nat(succ(n0)), zero), loop)
    return ctx.mp(ctx.spec(ctx.thm(of_nat_succ_ne_zero), n0), total)


@integer.theorem
def lt_irrefl() -> Prop:
    return ForAll(i, ~lt(i, i))


@integer.proof(lt_irrefl)
def _prove_lt_irrefl(ctx: ProofContext) -> None:
    i0 = ctx.intro()
    n0, e = ctx.obtain(ctx.intro())
    ctx.exact(_succ_absurd(ctx, i0, n0, e))


@integer.theorem
def lt_iff_le_ne() -> Prop:
    return ForAll([i, j], Iff(lt(i, j), le(i, j) & ~Eq(i, j)))


@integer.proof(lt_iff_le_ne)
def _prove_lt_iff_le_ne(ctx: ProofContext) -> None:
    i0, j0 = ctx.intro(), ctx.intro()
    ctx.split()
    with ctx.focus():
        n0, e = ctx.obtain(ctx.intro())
        ctx.split()
        with ctx.focus():
            ctx.exists(succ(n0))
            ctx.exact(e)
        with ctx.focus():
            same = ctx.intro()
            ctx.exact(_succ_absurd(ctx, j0, n0, ctx.subst(same, e)))
    with ctx.focus():
        h = ctx.intro()
        n0, e = ctx.obtain(ctx.and_left(h))
        at_zero, positive = ctx.cases(ctx.spec(ctx.thm(nat_cases), n0))
        with ctx.focus():
            ctx.exfalso()
            same = ctx.trans(ctx.symm(ctx.spec(ctx.thm(add_zero), i0)), ctx.subst(at_zero, e))
            ctx.exact(ctx.mp(ctx.and_right(h), same))
        with ctx.focus():
            m0, f = ctx.obtain(positive)
            ctx.exists(m0)
            ctx.exact(ctx.subst(f, e))


@integer.theorem
def sign_cases() -> Prop:
    """Every integer is positive, zero or negative."""
    return ForAll(
        i,
        Exists(n, Eq(i, of_nat(succ(n)))) | (Eq(i, zero) | Exists(n, Eq(i, neg(of_nat(succ(n)))))),
    )


@integer.proof(sign_cases)
def _prove_sign_cases(ctx: ProofContext) -> None:
    i0 = ctx.intro()
    (a0, b0), ei = Q.obtain(ctx, i0)
    ctx.rewrite(ei)
    below, above = ctx.cases(ctx.spec(ctx.thm(nat_lt_or_ge), b0, a0))
    with ctx.focus():  # b < a: S(b) + k = a
        ctx.left()
        k0, f = ctx.obtain(below)
        ctx.exists(k0)
        ctx.exact(_by_reps(ctx, mk(a0, b0), of_nat(succ(k0)), [(ctx.symm(f), None)]))
    with ctx.focus():
        ctx.right()
        smaller, same = ctx.cases(ctx.mp(ctx.spec(ctx.thm(nat_le_lt_or_eq), a0, b0), above))
        with ctx.focus():  # a < b: S(a) + k = b
            ctx.right()
            k0, f = ctx.obtain(smaller)
            ctx.exists(k0)
            ctx.exact(_by_reps(ctx, mk(a0, b0), neg(of_nat(succ(k0))), [(f, None)]))
        with ctx.focus():
            ctx.left()
            ctx.exact(_by_reps(ctx, mk(a0, b0), zero, [(same, None)]))


def _difference(ctx: ProofContext, e: Fact, i0: Term) -> Fact:
    """From e : i + t = j derive t = j − i."""
    left, _ = e.prop.sides
    t = left._node[2][1]
    z = Var("_z", Int)
    return ctx.trans(ring_eq(ctx, t, sub(add(i0, t), i0)), ctx.congr(e, (z, sub(z, i0))))


@integer.theorem
def eq_dec() -> Prop:
    """Equality of integers is decidable (without classical.em)."""
    return ForAll([i, j], Eq(i, j) | ~Eq(i, j))


@integer.proof(eq_dec)
def _prove_eq_dec(ctx: ProofContext) -> None:
    i0, j0 = ctx.intro(), ctx.intro()
    diff = sub(i0, j0)
    positive, rest = ctx.cases(ctx.spec(ctx.thm(sign_cases), diff))
    with ctx.focus():
        ctx.right()
        n0, e = ctx.obtain(positive)
        same = ctx.intro()
        moved = ctx.subst(same, e)  # j − j = of_nat(S n)
        total = ctx.trans(ctx.symm(moved), ring_eq(ctx, sub(j0, j0), zero))
        ctx.exact(ctx.mp(ctx.spec(ctx.thm(of_nat_succ_ne_zero), n0), total))
    with ctx.focus():
        at_zero, negative = ctx.cases(rest)
        with ctx.focus():
            ctx.left()
            z = Var("_z", Int)
            ctx.exact(
                chain(
                    ctx,
                    ring_eq(ctx, i0, add(diff, j0)),
                    ctx.congr(at_zero, (z, add(z, j0))),
                    ring_eq(ctx, add(zero, j0), j0),
                )
            )
        with ctx.focus():
            ctx.right()
            n0, e = ctx.obtain(negative)
            same = ctx.intro()
            moved = ctx.subst(same, e)  # j − j = −of_nat(S n)
            total = ctx.trans(ring_eq(ctx, zero, sub(j0, j0)), moved)
            ctx.exact(ctx.mp(ctx.spec(ctx.thm(of_nat_ne_neg), nzero, n0), total))


@integer.theorem
def le_dec() -> Prop:
    """The order of the integers is decidable (without classical.em)."""
    return ForAll([i, j], le(i, j) | ~le(i, j))


@integer.theorem
def lt_dec() -> Prop:
    return ForAll([i, j], lt(i, j) | ~lt(i, j))


def _prove_order_dec(ctx: ProofContext, strict: bool) -> None:
    i0, j0 = ctx.intro(), ctx.intro()
    diff = sub(j0, i0)
    z = Var("_z", Int)

    def reach(e: Fact) -> Fact:  # i + t = j from j − i = t
        return ctx.trans(ctx.congr(ctx.symm(e), (z, add(i0, z))), ring_eq(ctx, add(i0, diff), j0))

    positive, rest = ctx.cases(ctx.spec(ctx.thm(sign_cases), diff))
    with ctx.focus():
        ctx.left()
        n0, e = ctx.obtain(positive)
        ctx.exists(n0 if strict else succ(n0))
        ctx.exact(reach(e))
    with ctx.focus():
        at_zero, negative = ctx.cases(rest)
        with ctx.focus():
            if strict:
                ctx.right()
                m0, f = ctx.obtain(ctx.intro())
                total = ctx.trans(_difference(ctx, f, i0), at_zero)  # of_nat(S m) = 0
                ctx.exact(ctx.mp(ctx.spec(ctx.thm(of_nat_succ_ne_zero), m0), total))
            else:
                ctx.left()
                ctx.exists(nzero)
                ctx.exact(reach(at_zero))
        with ctx.focus():
            ctx.right()
            n0, e = ctx.obtain(negative)
            m0, f = ctx.obtain(ctx.intro())
            total = ctx.trans(_difference(ctx, f, i0), e)
            value = succ(m0) if strict else m0
            ctx.exact(ctx.mp(ctx.spec(ctx.thm(of_nat_ne_neg), value, n0), total))


integer.proof(le_dec)(lambda ctx: _prove_order_dec(ctx, False))
integer.proof(lt_dec)(lambda ctx: _prove_order_dec(ctx, True))


# --- integral domain ----------------------------------------------------------------


@integer.theorem
def mul_eq_zero() -> Prop:
    return ForAll([i, j], Eq(mul(i, j), zero) >> (Eq(i, zero) | Eq(j, zero)))


@integer.proof(mul_eq_zero)
def _prove_mul_eq_zero(ctx: ProofContext) -> None:
    i0, j0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    positive, rest = ctx.cases(ctx.spec(ctx.thm(sign_cases), i0))
    with ctx.focus():
        ctx.right()
        n0, e = ctx.obtain(positive)
        factor = of_nat(succ(n0))
        moved = ctx.subst(e, h)  # S n · j = 0
        scaled = chain(
            ctx,
            ring_eq(ctx, mul(j0, factor), mul(factor, j0)),
            moved,
            ring_eq(ctx, zero, mul(zero, factor)),
        )
        ctx.exact(ctx.mp(ctx.spec(ctx.thm(mul_succ_cancel), j0, zero, n0), scaled))
    with ctx.focus():
        at_zero, negative = ctx.cases(rest)
        with ctx.focus():
            ctx.left()
            ctx.exact(at_zero)
        with ctx.focus():
            ctx.right()
            n0, e = ctx.obtain(negative)
            factor = of_nat(succ(n0))
            moved = ctx.subst(e, h)  # −(S n) · j = 0
            z = Var("_z", Int)
            scaled = chain(
                ctx,
                ring_eq(ctx, mul(j0, factor), neg(mul(neg(factor), j0))),
                ctx.congr(moved, (z, neg(z))),
                ring_eq(ctx, neg(zero), mul(zero, factor)),
            )
            ctx.exact(ctx.mp(ctx.spec(ctx.thm(mul_succ_cancel), j0, zero, n0), scaled))


@integer.theorem
def mul_right_cancel() -> Prop:
    return ForAll([i, j, k], ~Eq(k, zero) >> (Eq(mul(i, k), mul(j, k)) >> Eq(i, j)))


@integer.proof(mul_right_cancel)
def _prove_mul_right_cancel(ctx: ProofContext) -> None:
    i0, j0, k0 = ctx.intro(), ctx.intro(), ctx.intro()
    nonzero, h = ctx.intro(), ctx.intro()
    diff = sub(i0, j0)
    z = Var("_z", Int)
    product = chain(
        ctx,
        ring_eq(ctx, mul(diff, k0), sub(mul(i0, k0), mul(j0, k0))),
        ctx.symm(ctx.congr(h, (z, sub(mul(i0, k0), z)))),
        ring_eq(ctx, sub(mul(i0, k0), mul(i0, k0)), zero),
    )
    left, right = ctx.cases(ctx.mp(ctx.spec(ctx.thm(mul_eq_zero), diff, k0), product))
    with ctx.focus():
        ctx.exact(
            chain(
                ctx,
                ring_eq(ctx, i0, add(diff, j0)),
                ctx.congr(left, (z, add(z, j0))),
                ring_eq(ctx, add(zero, j0), j0),
            )
        )
    with ctx.focus():
        ctx.exfalso()
        ctx.exact(ctx.mp(nonzero, right))


# --- the embedding preserves the order ------------------------------------------------


@integer.theorem
def of_nat_le() -> Prop:
    return ForAll([m, n], Iff(nat_le(m, n), le(of_nat(m), of_nat(n))))


@integer.proof(of_nat_le)
def _prove_of_nat_le(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    z = Var("_z", Nat)
    ctx.split()
    with ctx.focus():
        k0, f = ctx.obtain(ctx.intro())
        ctx.exists(k0)
        sums = ctx.symm(ctx.spec(ctx.thm(of_nat_add), m0, k0))
        ctx.exact(ctx.trans(sums, ctx.congr(f, (z, of_nat(z)))))
    with ctx.focus():
        k0, f = ctx.obtain(ctx.intro())
        ctx.exists(k0)
        total = ctx.trans(ctx.spec(ctx.thm(of_nat_add), m0, k0), f)
        ctx.exact(ctx.mp(ctx.spec(ctx.thm(of_nat_inj), nadd(m0, k0), n0), total))


@integer.theorem
def of_nat_lt() -> Prop:
    return ForAll([m, n], Iff(nat_lt(m, n), lt(of_nat(m), of_nat(n))))


@integer.proof(of_nat_lt)
def _prove_of_nat_lt(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    z = Var("_z", Nat)
    ctx.split()
    with ctx.focus():
        k0, f = ctx.obtain(ctx.intro())  # S m + k = n
        ctx.exists(k0)
        step = ring_eq(ctx, add(of_nat(m0), of_nat(succ(k0))), of_nat(nadd(succ(m0), k0)))
        ctx.exact(ctx.trans(step, ctx.congr(f, (z, of_nat(z)))))
    with ctx.focus():
        k0, f = ctx.obtain(ctx.intro())
        ctx.exists(k0)
        step = ring_eq(ctx, of_nat(nadd(succ(m0), k0)), add(of_nat(m0), of_nat(succ(k0))))
        total = ctx.trans(step, f)
        ctx.exact(ctx.mp(ctx.spec(ctx.thm(of_nat_inj), nadd(succ(m0), k0), n0), total))


@integer.theorem
def of_nat_succ_pos() -> Prop:
    return ForAll(n, lt(zero, of_nat(succ(n))))


@integer.proof(of_nat_succ_pos)
def _prove_of_nat_succ_pos(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.exists(n0)
    ctx.exact(ctx.spec(ctx.thm(zero_add), of_nat(succ(n0))))


@integer.theorem
def pos_ne_zero() -> Prop:
    return ForAll(i, lt(zero, i) >> ~Eq(i, zero))


@integer.proof(pos_ne_zero)
def _prove_pos_ne_zero(ctx: ProofContext) -> None:
    ctx.intro()
    n0, e = ctx.obtain(ctx.intro())
    same = ctx.intro()
    ctx.exact(_succ_absurd(ctx, zero, n0, ctx.subst(same, e)))


# --- notation (language-spec §23) ------------------------------------------------------


def _constant(term: Term) -> Fraction | None:
    """The value of mk(a, b) with numerals a, b (so Int(3) = mk(3, 0) is 3)."""
    node = term._node
    if node[0] == "app" and node[1].name == mk.name:
        a, b = (numeral_value(arg) for arg in node[2])
        if a is not None and b is not None:
            return Fraction(a - b)
    return None


def _binary(value: int) -> Term:
    """A Python int in the notation: a binary numeral of 0 and 1 (`Int(n)` stays unary)."""
    return binary_literal(value, zero, one, add, mul, neg)


register(
    Int,
    __name__,
    add=add,
    mul=mul,
    neg=neg,
    le=le,
    lt=lt,
    literal=_binary,
    ring=ring_eq,
    view=view_of(add, mul, neg, _constant),
)


# --- order laws for linarith (M12f, language-spec §23.4) ---------------------------------------


@integer.theorem
def le_of_lt() -> Prop:
    return ForAll([i, j], lt(i, j) >> le(i, j))


@integer.proof(le_of_lt)
def _prove_le_of_lt(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    n0, e = ctx.obtain(ctx.intro())
    ctx.exists(succ(n0))
    ctx.exact(e)


@integer.theorem
def lt_or_le() -> Prop:
    """i < j or j ≤ i (without classical.em)."""
    return ForAll([i, j], lt(i, j) | le(j, i))


@integer.proof(lt_or_le)
def _prove_lt_or_le(ctx: ProofContext) -> None:
    i0, j0 = ctx.intro(), ctx.intro()
    below, above = ctx.cases(ctx.spec(ctx.thm(le_total), i0, j0))
    with ctx.focus():
        n0, e = ctx.obtain(below)  # i + n = j
        none, some = ctx.cases(ctx.spec(ctx.thm(nat_cases), n0))
        with ctx.focus():
            ctx.right()
            ctx.exists(nzero)
            at_zero = ctx.subst(none, e)  # i + 0 = j
            ctx.exact(linear(ctx, add(j0, of_nat(nzero)), i0, [(at_zero, neg(one))]))
        with ctx.focus():
            m0, is_succ = ctx.obtain(some)
            ctx.left()
            ctx.exists(m0)
            ctx.exact(ctx.subst(is_succ, e))
    with ctx.focus():
        ctx.right()
        ctx.exact(above)


@integer.theorem
def sub_pos() -> Prop:
    return ForAll([i, j], lt(i, j) >> lt(zero, sub(j, i)))


@integer.proof(sub_pos)
def _prove_sub_pos(ctx: ProofContext) -> None:
    i0, j0 = ctx.intro(), ctx.intro()
    n0, e = ctx.obtain(ctx.intro())  # i + (n + 1) = j
    ctx.exists(n0)
    ctx.exact(linear(ctx, add(zero, of_nat(succ(n0))), sub(j0, i0), [(e, one)]))


@integer.theorem
def sub_nonneg() -> Prop:
    return ForAll([i, j], le(i, j) >> le(zero, sub(j, i)))


@integer.proof(sub_nonneg)
def _prove_sub_nonneg(ctx: ProofContext) -> None:
    i0, j0 = ctx.intro(), ctx.intro()
    n0, e = ctx.obtain(ctx.intro())  # i + n = j
    ctx.exists(n0)
    ctx.exact(linear(ctx, add(zero, of_nat(n0)), sub(j0, i0), [(e, one)]))


def _sum_of(ctx: ProofContext, offset: tuple[bool, bool]) -> None:
    """0 ≤ / < i + j from the two hypotheses; offset[k] is True for a strict one."""
    i0, j0 = ctx.intro(), ctx.intro()
    a0, e1 = ctx.obtain(ctx.intro())
    b0, e2 = ctx.obtain(ctx.intro())
    witness = nadd(a0, b0)
    if offset == (True, True):
        witness = nadd(a0, succ(b0))
    ctx.exists(witness)
    strict = offset[0] or offset[1]
    total = of_nat(succ(witness)) if strict else of_nat(witness)
    ctx.exact(linear(ctx, add(zero, total), add(i0, j0), [(e1, one), (e2, one)]))


@integer.theorem
def add_pos() -> Prop:
    return ForAll([i, j], lt(zero, i) >> (lt(zero, j) >> lt(zero, add(i, j))))


@integer.proof(add_pos)
def _prove_add_pos(ctx: ProofContext) -> None:
    _sum_of(ctx, (True, True))


@integer.theorem
def add_pos_of_nonneg() -> Prop:
    return ForAll([i, j], le(zero, i) >> (lt(zero, j) >> lt(zero, add(i, j))))


@integer.proof(add_pos_of_nonneg)
def _prove_add_pos_of_nonneg(ctx: ProofContext) -> None:
    _sum_of(ctx, (False, True))


@integer.theorem
def add_nonneg() -> Prop:
    return ForAll([i, j], le(zero, i) >> (le(zero, j) >> le(zero, add(i, j))))


@integer.proof(add_nonneg)
def _prove_add_nonneg(ctx: ProofContext) -> None:
    _sum_of(ctx, (False, False))


register(
    Int,
    __name__,
    linarith=LinearLaws(
        zero_lt_one=rule(zero_lt_one),
        lt_irrefl=rule(lt_irrefl),
        le_refl=rule(le_refl),
        le_of_lt=rule(le_of_lt),
        lt_or_le=rule(lt_or_le),
        le_antisymm=rule(le_antisymm),
        sub_pos=rule(sub_pos),
        sub_nonneg=rule(sub_nonneg),
        add_pos=rule(add_pos),
        add_pos_of_nonneg=rule(add_pos_of_nonneg),
        add_nonneg=rule(add_nonneg),
        mul_pos=rule(mul_pos),
        mul_nonneg=rule(mul_nonneg),
        identities=declare_identities(integer, Int, add, mul, neg, zero, one, ring_eq),
    ),
)


# --- LaTeX display (tooling-spec §5.3) --------------------------------------------------

typeset(Int, r"\mathbb{Z}")
