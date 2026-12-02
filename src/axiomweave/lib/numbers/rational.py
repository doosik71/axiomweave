"""The rational numbers `num.rat` (M12c, logic-spec §19.8, language-spec §20).

`Rat` is the type of classes of fractions a/b of integers with a positive denominator,
each class a binary predicate Int → Int → Prop: the class of p/q (q > 0) is
{(a, b) | 0 < b ∧ a·q = p·b}. As for `num.int`, no axiom is added; every theorem
depends only on the `arith` axioms, `hol.funext` and `hol.propext`.

- `mk(p, n)` is p/(n + 1) for an integer p and a natural number n, so the denominator
  is positive by construction; `of_int(i) = mk(i, 0)`, `of_nat(n) = of_int(Int.of_nat(n))`.
- `inv` is total with inv(0) = 0, and `div(x, y) = x · inv(y)` (so x/0 = 0).
- `Rat(1, 2)` is the literal mk(1, 1); a zero denominator is rejected.
- `le(x, y)` is ∃m n:Nat. x + mk(m, n) = y and `lt(x, y)` the same with m + 1, so the
  order is "y − x is a non-negative (positive) fraction".
- `ring_eq(ctx, t, u)` proves a commutative ring identity by representatives.
"""

from fractions import Fraction
from typing import Any

from axiomweave import Eq, Exists, ForAll, Fun, Iff, Lam, Prop, Term, Theory, Var
from axiomweave.core.expressions import _fresh_name
from axiomweave.errors import AxwTypeError, TacticError
from axiomweave.language.linarith import LinearLaws, rule
from axiomweave.language.linform import declare_identities
from axiomweave.language.notation import binary_literal, register, typeset, view_of
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.language.ring import Algebra, prove_equal
from axiomweave.lib.arithmetic.divisibility import add_eq_zero_left
from axiomweave.lib.arithmetic.divisibility import mul_eq_zero as nat_mul_eq_zero
from axiomweave.lib.arithmetic.order import le as nat_le
from axiomweave.lib.arithmetic.peano import Nat, numeral, numeral_value, succ, succ_ne_zero
from axiomweave.lib.arithmetic.peano import add as nadd
from axiomweave.lib.arithmetic.peano import mul as nmul
from axiomweave.lib.arithmetic.peano import zero as nzero
from axiomweave.lib.numbers import integer as I
from axiomweave.lib.numbers.integer import Int, integer, pointwise
from axiomweave.lib.numbers.quotient import Quotient, Ring, app_of, as_prop, chain, congr_args

rational = Theory("num.rat", imports=[integer])

IRel = Fun(Int, Int, Prop)
C = Var("C", IRel)
p, q = Var("p", Int), Var("q", Int)
ia, ib = Var("a", Int), Var("b", Int)
n, m, k = Var("n", Nat), Var("m", Nat), Var("k", Nat)


def S(t: Term) -> Term:
    """t + 1 as an integer, for t : Nat."""
    return I.of_nat(succ(t))


def den(t: Term, u: Term) -> Term:
    """t·u + t + u, the denominator index of a product: S(den t u) = S(t)·S(u)."""
    return nadd(nadd(nmul(t, u), t), u)


def _int_vars(names: str, *avoid: Term) -> list[Term]:
    taken = {name for t in avoid for name, _ in t.free_vars()}
    result = []
    for name in names:
        fresh = name if name not in taken else _fresh_name(name, taken)
        taken.add(fresh)
        result.append(Var(fresh, Int))
    return result


def cls(num: Term, dnm: Term) -> Term:
    """The class of num/dnm: λa b. 0 < b ∧ a·dnm = num·b."""
    a0, b0 = _int_vars("ab", num, dnm)
    return Lam([a0, b0], I.lt(I.zero, b0) & Eq(I.mul(a0, dnm), I.mul(num, b0)))


def is_rat(c: Term) -> Prop:
    body = Iff(as_prop(c(ia, ib)), I.lt(I.zero, ib) & Eq(I.mul(ia, q), I.mul(p, ib)))
    return Exists([p, q], I.lt(I.zero, q) & ForAll([ia, ib], body))


# --- the type and its constructor -------------------------------------------------------

Rat = rational.typedef("Rat", IRel, Lam(C, is_rat(C)))


@rational.theorem
def mk_exists() -> Prop:
    g = Var("g", Fun(Int, Nat, Rat))
    return Exists(g, ForAll([p, n], Eq(Rat.rep(g(p, n)), cls(p, S(n)))))


@rational.proof(mk_exists)
def _prove_mk_exists(ctx: ProofContext) -> None:
    lift = ctx.lift(Rat, Lam([p, n], cls(p, S(n))))
    closed = ctx.have(lift.prop.left)
    with ctx.focus():
        p0, n0 = ctx.intro(), ctx.intro()
        ctx.exists(p0)
        ctx.exists(S(n0))
        ctx.split()
        ctx.exact(ctx.spec(ctx.thm(I.of_nat_succ_pos), n0))
        ctx.intro()
        ctx.intro()
        ctx.split()
        for _ in range(2):
            h = ctx.intro()
            ctx.exact(h)
    ctx.exact(ctx.mp(lift, closed))


mk: Any = rational.specify("mk", mk_exists)


def _rep_mk(ctx: ProofContext, num: Term, index: Term) -> Fact:
    """rep(mk num index) = cls(num, S index)."""
    return ctx.spec(ctx.thm(mk), num, index)


def _own(ctx: ProofContext, num: Term, index: Term) -> Fact:
    """rep(mk num index)(num, S index): a fraction is in its own class."""
    inside = ctx.and_intro(
        ctx.spec(ctx.thm(I.of_nat_succ_pos), index), ctx.refl(I.mul(num, S(index)))
    )
    return pointwise(ctx, ctx.symm(_rep_mk(ctx, num, index)), inside, num, S(index))


@rational.theorem
def mk_eq() -> Prop:
    """mk p n = mk q m ↔ p·(m + 1) = q·(n + 1)."""
    return ForAll([p, n, q, m], Iff(Eq(mk(p, n), mk(q, m)), Eq(I.mul(p, S(m)), I.mul(q, S(n)))))


@rational.proof(mk_eq)
def _prove_mk_eq(ctx: ProofContext) -> None:
    p0, n0, q0, m0 = (ctx.intro() for _ in range(4))
    ctx.split()
    with ctx.focus():
        h = ctx.intro()
        moved = ctx.subst(h, _own(ctx, p0, n0))  # rep(mk q m)(p, S n)
        ctx.exact(ctx.and_right(pointwise(ctx, _rep_mk(ctx, q0, m0), moved, p0, S(n0))))
    with ctx.focus():
        h = ctx.intro()  # p·S m = q·S n
        ctx.apply(ctx.spec(ctx.thm(Rat.inj_law), mk(p0, n0), mk(q0, m0)))
        same = ctx.have(Eq(cls(p0, S(n0)), cls(q0, S(m0))))
        with ctx.focus():
            a0 = ctx.funext("a")
            b0 = ctx.funext("b")
            ctx.propext()
            with ctx.focus():
                h1 = ctx.intro()  # 0 < b ∧ a·S n = p·b
                ctx.split()
                ctx.exact(ctx.and_left(h1))
                lhs, rhs = I.mul(a0, S(m0)), I.mul(q0, b0)
                big = I.linear(
                    ctx,
                    I.mul(lhs, S(n0)),
                    I.mul(rhs, S(n0)),
                    [(ctx.and_right(h1), S(m0)), (h, b0)],
                )
                ctx.exact(ctx.mp(ctx.spec(ctx.thm(I.mul_succ_cancel), lhs, rhs, n0), big))
            with ctx.focus():
                h2 = ctx.intro()  # 0 < b ∧ a·S m = q·b
                ctx.split()
                ctx.exact(ctx.and_left(h2))
                lhs, rhs = I.mul(a0, S(n0)), I.mul(p0, b0)
                big = I.linear(
                    ctx,
                    I.mul(lhs, S(m0)),
                    I.mul(rhs, S(m0)),
                    [(ctx.and_right(h2), S(n0)), (h, I.neg(b0))],
                )
                ctx.exact(ctx.mp(ctx.spec(ctx.thm(I.mul_succ_cancel), lhs, rhs, m0), big))
        ctx.exact(chain(ctx, _rep_mk(ctx, p0, n0), same, ctx.symm(_rep_mk(ctx, q0, m0))))


@rational.theorem
def mk_surj() -> Prop:
    """Every rational number is mk p n."""
    x = Var("x", Rat)
    return ForAll(x, Exists([p, n], Eq(x, mk(p, n))))


@rational.proof(mk_surj)
def _prove_mk_surj(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    p0, rest = ctx.obtain(ctx.spec(ctx.thm(Rat.pred_law), x0))
    _, hh = ctx.obtain(rest)
    k0, e = ctx.obtain(ctx.and_left(hh))  # 0 + S k = q
    q_is = ctx.trans(ctx.symm(ctx.spec(ctx.thm(I.zero_add), S(k0))), e)  # S k = q
    ctx.exists(p0)
    ctx.exists(k0)
    ctx.apply(ctx.spec(ctx.thm(Rat.inj_law), x0, mk(p0, k0)))
    same = ctx.have(Eq(Rat.rep(x0), cls(p0, S(k0))))
    with ctx.focus():
        a0 = ctx.funext("a")
        b0 = ctx.funext("b")
        ctx.propext()
        law = ctx.spec(ctx.and_right(hh), a0, b0)
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(ctx.subst(ctx.symm(q_is), ctx.mp(ctx.and_left(law), h)))
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(ctx.mp(ctx.and_right(law), ctx.subst(q_is, h)))
    ctx.exact(ctx.trans(same, ctx.symm(_rep_mk(ctx, p0, k0))))


def _base(ctx: ProofContext, r: Any, s: Any) -> Fact:
    return I.ring_eq(ctx, I.mul(r[0], S(s[1])), I.mul(s[0], S(r[1])))


def _direct(ctx: ProofContext, r: Any, s: Any) -> Fact | None:
    """mk(p, n) = mk(q, m) from p = q and n = m when the denominators agree as Nat
    polynomials: much smaller than cross-multiplying."""
    try:
        same_den = prove_equal(ctx, r[1], s[1])
        same_num = I.ring_eq(ctx, r[0], s[0])
    except TacticError:
        return None
    return congr_args(ctx, mk, tuple(r), (same_num, same_den))


Q = Quotient(rational, Rat, mk, (Int, Nat), mk_surj, mk_eq, _base, _direct)


def ring_eq(ctx: ProofContext, t: Term, u: Term) -> Fact:
    """t = u for a commutative ring identity between rational terms: first with the
    semiring normalizer over Rat (atoms stay atoms), else by representatives, which also
    computes with fractions such as 1/2 + 1/3 = 5/6 (the atoms then get representatives
    in the current goal)."""
    try:
        return RING.ring_eq(ctx, t, u)
    except TacticError:
        return Q.reduce_eq(ctx, t, u)


# --- addition, negation, multiplication ---------------------------------------------------


def _f_add(r: Any, s: Any) -> tuple[Term, Term]:
    (p0, n0), (q0, m0) = r, s
    return I.add(I.mul(p0, S(m0)), I.mul(q0, S(n0))), den(n0, m0)


def _f_neg(r: Any) -> tuple[Term, Term]:
    return I.neg(r[0]), r[1]


def _f_mul(r: Any, s: Any) -> tuple[Term, Term]:
    (p0, n0), (q0, m0) = r, s
    return I.mul(p0, q0), den(n0, m0)


def _intro_respects(ctx: ProofContext, arity: int) -> tuple[Any, Any, list[Fact]]:
    rs = [[ctx.intro(), ctx.intro()] for _ in range(arity)]
    ss = [[ctx.intro(), ctx.intro()] for _ in range(arity)]
    rels = [Q.rel_of(ctx, r, s, ctx.intro()) for r, s in zip(rs, ss, strict=True)]
    return rs, ss, rels


def _close_respects(ctx: ProofContext, f: Any, rs: Any, ss: Any, facts: Any) -> None:
    left, right = f(*rs), f(*ss)
    rel = I.linear(ctx, I.mul(left[0], S(right[1])), I.mul(right[0], S(left[1])), facts)
    ctx.exact(Q.mk_eq_of(ctx, left, right, rel))


@rational.theorem
def add_respects() -> Prop:
    return Q.respects(2, _f_add)


@rational.proof(add_respects)
def _prove_add_respects(ctx: ProofContext) -> None:
    rs, ss, (e1, e2) = _intro_respects(ctx, 2)
    (_, n0), (_, m0) = rs
    (_, n1), (_, m1) = ss
    facts = [(e1, I.mul(S(m0), S(m1))), (e2, I.mul(S(n0), S(n1)))]
    _close_respects(ctx, _f_add, rs, ss, facts)


@rational.theorem
def neg_respects() -> Prop:
    return Q.respects(1, _f_neg)


@rational.proof(neg_respects)
def _prove_neg_respects(ctx: ProofContext) -> None:
    rs, ss, (e1,) = _intro_respects(ctx, 1)
    _close_respects(ctx, _f_neg, rs, ss, [(e1, I.neg(I.one))])


@rational.theorem
def mul_respects() -> Prop:
    return Q.respects(2, _f_mul)


@rational.proof(mul_respects)
def _prove_mul_respects(ctx: ProofContext) -> None:
    rs, ss, (e1, e2) = _intro_respects(ctx, 2)
    (_, n0), (q0, _) = rs
    (p1, _), (_, m1) = ss
    facts = [(e1, I.mul(q0, S(m1))), (e2, I.mul(p1, S(n0)))]
    _close_respects(ctx, _f_mul, rs, ss, facts)


add, add_mk = Q.lift("add", 2, _f_add, add_respects)
neg, neg_mk = Q.lift("neg", 1, _f_neg, neg_respects)
mul, mul_mk = Q.lift("mul", 2, _f_mul, mul_respects)


def of_int(i: Term) -> Term:
    """The integer i as a rational number: mk(i, 0) = i/1."""
    return mk(i, nzero)


def of_nat(t: Term) -> Term:
    """The natural number t as a rational number."""
    return of_int(I.of_nat(t))


zero: Term = of_int(I.zero)
one: Term = of_int(I.one)


def sub(x: Term, y: Term) -> Term:
    """x − y, written x + (−y)."""
    return add(x, neg(y))


def literal(num: int, dnm: int = 1) -> Term:
    """`Rat(1, 2)` is mk(1, 1) = 1/2; `Rat(3)` is 3/1. A zero denominator is rejected."""
    for value in (num, dnm):
        if type(value) is not int:
            raise AxwTypeError(f"Rat literal expects ints, got {value!r}")
    if dnm == 0:
        raise AxwTypeError(f"Rat({num}, 0): the denominator of a literal may not be 0")
    if dnm < 0:
        num, dnm = -num, -dnm
    return mk(I.literal(num), numeral(dnm - 1))


Rat.literal = literal

x, y, z = (Var(name, Rat) for name in "xyz")


def _identity(name: str, count: int, build: Any, doc: str = "") -> Any:
    """A theorem ∀x̄. lhs = rhs proved by representatives."""
    variables = [x, y, z][:count]

    def statement() -> Prop:
        lhs, rhs = build(*variables)
        return ForAll(variables, Eq(lhs, rhs)) if variables else Eq(lhs, rhs)

    statement.__name__ = name
    statement.__doc__ = doc or None
    handle = rational.theorem(statement)

    @rational.proof(handle)
    def _prove(ctx: ProofContext) -> None:
        values = [ctx.intro() for _ in variables]
        ctx.exact(Q.reduce_eq(ctx, *build(*values)))

    return handle


# --- field laws ---------------------------------------------------------------------------

add_zero = _identity("add_zero", 1, lambda a: (add(a, zero), a))
zero_add = _identity("zero_add", 1, lambda a: (add(zero, a), a))
add_comm = _identity("add_comm", 2, lambda a, b: (add(a, b), add(b, a)))
add_assoc = _identity("add_assoc", 3, lambda a, b, c: (add(add(a, b), c), add(a, add(b, c))))
add_neg = _identity("add_neg", 1, lambda a: (add(a, neg(a)), zero))
neg_neg = _identity("neg_neg", 1, lambda a: (neg(neg(a)), a))
mul_one = _identity("mul_one", 1, lambda a: (mul(a, one), a))
one_mul = _identity("one_mul", 1, lambda a: (mul(one, a), a))
mul_zero = _identity("mul_zero", 1, lambda a: (mul(a, zero), zero))
mul_comm = _identity("mul_comm", 2, lambda a, b: (mul(a, b), mul(b, a)))
mul_assoc = _identity("mul_assoc", 3, lambda a, b, c: (mul(mul(a, b), c), mul(a, mul(b, c))))
mul_add = _identity("mul_add", 3, lambda a, b, c: (mul(a, add(b, c)), add(mul(a, b), mul(a, c))))
add_mul = _identity("add_mul", 3, lambda a, b, c: (mul(add(a, b), c), add(mul(a, c), mul(b, c))))


add_right_comm = _identity(
    "add_right_comm", 3, lambda a, b, c: (add(add(a, b), c), add(add(a, c), b))
)
mul_right_comm = _identity(
    "mul_right_comm", 3, lambda a, b, c: (mul(mul(a, b), c), mul(mul(a, c), b))
)
zero_mul = _identity("zero_mul", 1, lambda a: (mul(zero, a), zero))

# decomposition t = t⁺ + (−t⁻) for `ring_eq` (quotient.Ring), proved from sign lemmas and
# the semiring normalizer (much smaller than by representatives)
w1, w2, w3, w4 = (Var(name, Rat) for name in ("a", "b", "c", "d"))


def _identity4(name: str, count: int, build: Any) -> Any:
    variables = [w1, w2, w3, w4][:count]

    def statement() -> Prop:
        lhs, rhs = build(*variables)
        return ForAll(variables, Eq(lhs, rhs)) if variables else Eq(lhs, rhs)

    statement.__name__ = name
    handle = rational.theorem(statement)

    @rational.proof(handle)
    def _prove(ctx: ProofContext) -> None:
        values = [ctx.intro() for _ in variables]
        ctx.exact(Q.reduce_eq(ctx, *build(*values)))

    return handle


neg_zero = _identity4("neg_zero", 0, lambda: (neg(zero), zero))
neg_add = _identity4("neg_add", 2, lambda a, b: (neg(add(a, b)), add(neg(a), neg(b))))
neg_mul = _identity4("neg_mul", 2, lambda a, b: (mul(neg(a), b), neg(mul(a, b))))
mul_neg = _identity4("mul_neg", 2, lambda a, b: (mul(a, neg(b)), neg(mul(a, b))))
neg_mul_neg = _identity4("neg_mul_neg", 2, lambda a, b: (mul(neg(a), neg(b)), mul(a, b)))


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


ALGEBRA = Algebra("num.rat", _classify, zero, one, add, mul)


def _semiring(ctx: ProofContext, t: Term, u: Term) -> Fact:
    """t = u as a semiring identity (negations are atoms)."""
    return prove_equal(ctx, t, u, ALGEBRA)


def _decomposition(name: str, count: int, build: Any, prove: Any) -> Any:
    variables = [w1, w2, w3, w4][:count]

    def statement() -> Prop:
        lhs, rhs = build(*variables)
        return ForAll(variables, Eq(lhs, rhs))

    statement.__name__ = name
    handle = rational.theorem(statement)

    @rational.proof(handle)
    def _prove(ctx: ProofContext) -> None:
        ctx.exact(prove(ctx, *[ctx.intro() for _ in variables]))

    return handle


def _law(ctx: ProofContext, handle: Any, *terms: Term) -> Fact:
    return ctx.spec(ctx.thm(handle), *terms) if terms else ctx.thm(handle)


_w = Var("_w", Rat)


def _prove_dec_atom(ctx: ProofContext, a0: Term) -> Fact:
    zero_is = ctx.symm(_law(ctx, neg_zero))  # 0 = −0
    return ctx.trans(ctx.symm(_law(ctx, add_zero, a0)), ctx.congr(zero_is, (_w, add(a0, _w))))


def _prove_dec_add(ctx: ProofContext, a0: Term, b0: Term, c0: Term, d0: Term) -> Fact:
    left = add(add(a0, neg(b0)), add(c0, neg(d0)))
    regroup = _semiring(ctx, left, add(add(a0, c0), add(neg(b0), neg(d0))))
    joined = ctx.congr(ctx.symm(_law(ctx, neg_add, b0, d0)), (_w, add(add(a0, c0), _w)))
    return ctx.trans(regroup, joined)


def _prove_dec_neg(ctx: ProofContext, a0: Term, b0: Term) -> Fact:
    spread = _law(ctx, neg_add, a0, neg(b0))  # −(a + −b) = −a + −−b
    back = ctx.congr(_law(ctx, neg_neg, b0), (_w, add(neg(a0), _w)))
    return chain(ctx, spread, back, _semiring(ctx, add(neg(a0), b0), add(b0, neg(a0))))


def _prove_dec_mul(ctx: ProofContext, a0: Term, b0: Term, c0: Term, d0: Term) -> Fact:
    ac, bd, ad, bc = mul(a0, c0), mul(b0, d0), mul(a0, d0), mul(b0, c0)
    mixed = add(mul(a0, neg(d0)), mul(neg(b0), c0))
    signed = add(ac, mul(neg(b0), neg(d0)))
    expand = _semiring(ctx, mul(add(a0, neg(b0)), add(c0, neg(d0))), add(signed, mixed))
    first = ctx.congr(_law(ctx, neg_mul_neg, b0, d0), (_w, add(ac, _w)))  # → ac + bd
    parts = congr_args(
        ctx,
        add,
        (mul(a0, neg(d0)), mul(neg(b0), c0)),
        (_law(ctx, mul_neg, a0, d0), _law(ctx, neg_mul, b0, c0)),
    )
    second = ctx.trans(parts, ctx.symm(_law(ctx, neg_add, ad, bc)))  # → −(ad + bc)
    del bd
    return ctx.trans(expand, congr_args(ctx, add, (signed, mixed), (first, second)))


dec_atom = _decomposition("dec_atom", 1, lambda a: (a, add(a, neg(zero))), _prove_dec_atom)
dec_add = _decomposition(
    "dec_add",
    4,
    lambda a, b, c, d: (add(add(a, neg(b)), add(c, neg(d))), add(add(a, c), neg(add(b, d)))),
    _prove_dec_add,
)
dec_mul = _decomposition(
    "dec_mul",
    4,
    lambda a, b, c, d: (
        mul(add(a, neg(b)), add(c, neg(d))),
        add(add(mul(a, c), mul(b, d)), neg(add(mul(a, d), mul(b, c)))),
    ),
    _prove_dec_mul,
)
dec_neg = _decomposition(
    "dec_neg", 2, lambda a, b: (neg(add(a, neg(b))), add(b, neg(a))), _prove_dec_neg
)


@rational.theorem
def dec_eq() -> Prop:
    return ForAll(
        [w1, w2, w3, w4],
        Eq(add(w1, w4), add(w3, w2)) >> Eq(add(w1, neg(w2)), add(w3, neg(w4))),
    )


@rational.proof(dec_eq)
def _prove_dec_eq(ctx: ProofContext) -> None:
    a0, b0, c0, d0 = (ctx.intro() for _ in range(4))
    h = ctx.intro()
    rest = add(neg(b0), neg(d0))
    left = add(a0, neg(b0))
    first = chain(
        ctx,
        ctx.symm(_law(ctx, add_zero, left)),
        ctx.congr(ctx.symm(_law(ctx, add_neg, d0)), (_w, add(left, _w))),
        _semiring(ctx, add(left, add(d0, neg(d0))), add(add(a0, d0), rest)),
    )
    right = add(c0, neg(d0))
    last = chain(
        ctx,
        _semiring(ctx, add(add(c0, b0), rest), add(right, add(b0, neg(b0)))),
        ctx.congr(_law(ctx, add_neg, b0), (_w, add(right, _w))),
        _law(ctx, add_zero, right),
    )
    ctx.exact(chain(ctx, first, ctx.congr(h, (_w, add(_w, rest))), last))


RING = Ring("num.rat", ALGEBRA, add, neg, mul)


@rational.theorem
def add_left_cancel() -> Prop:
    return ForAll([x, y, z], Eq(add(x, y), add(x, z)) >> Eq(y, z))


@rational.proof(add_left_cancel)
def _prove_add_left_cancel(ctx: ProofContext) -> None:
    x0, y0, z0 = ctx.intro(), ctx.intro(), ctx.intro()
    h = ctx.intro()
    w = Var("_w", Rat)
    first = ring_eq(ctx, y0, add(neg(x0), add(x0, y0)))
    last = ring_eq(ctx, add(neg(x0), add(x0, z0)), z0)
    ctx.exact(chain(ctx, first, ctx.congr(h, (w, add(neg(x0), w))), last))


@rational.theorem
def mk_zero() -> Prop:
    """0/(n + 1) = 0."""
    return ForAll(n, Eq(mk(I.zero, n), zero))


@rational.proof(mk_zero)
def _prove_mk_zero(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.exact(Q.reduce_eq(ctx, mk(I.zero, n0), zero))


@rational.theorem
def zero_ne_one() -> Prop:
    return ~Eq(zero, one)


@rational.proof(zero_ne_one)
def _prove_zero_ne_one(ctx: ProofContext) -> None:
    h = ctx.intro()
    rel = Q.rel_of(ctx, (I.zero, nzero), (I.one, nzero), h)  # 0·1 = 1·1
    total = chain(
        ctx,
        I.ring_eq(ctx, I.one, I.mul(I.one, S(nzero))),
        ctx.symm(rel),
        I.ring_eq(ctx, I.mul(I.zero, S(nzero)), I.zero),
    )
    ctx.exact(ctx.mp(ctx.spec(ctx.thm(I.of_nat_succ_ne_zero), nzero), total))


# --- the inverse (inv 0 = 0) ---------------------------------------------------------------

ic, id_ = Var("c", Int), Var("d", Int)


def inv_class(t: Term) -> Term:
    """The class of inv(t): λc d. 0 < d ∧ ∃a b. rep(t)(a, b) ∧ ((a ≠ 0 ∧ c·a = b·d) ∨
    (a = 0 ∧ c = 0)), i.e. b/a for every representative a/b of t, and 0 when t = 0."""
    nonzero = ~Eq(ia, I.zero) & Eq(I.mul(ic, ia), I.mul(ib, id_))
    at_zero = Eq(ia, I.zero) & Eq(ic, I.zero)
    inside = Exists([ia, ib], Rat.rep(t)(ia, ib) & (nonzero | at_zero))
    return Lam([ic, id_], I.lt(I.zero, id_) & inside)


@rational.theorem
def neg_succ_ne_zero() -> Prop:
    """−(k + 1) ≠ 0 in Int."""
    return ForAll(k, ~Eq(I.neg(S(k)), I.zero))


@rational.proof(neg_succ_ne_zero)
def _prove_neg_succ_ne_zero(ctx: ProofContext) -> None:
    k0 = ctx.intro()
    h = ctx.intro()
    w = Var("_w", Int)
    total = chain(
        ctx,
        I.ring_eq(ctx, S(k0), I.neg(I.neg(S(k0)))),
        ctx.congr(h, (w, I.neg(w))),
        I.ring_eq(ctx, I.neg(I.zero), I.zero),
    )
    ctx.exact(ctx.mp(ctx.spec(ctx.thm(I.of_nat_succ_ne_zero), k0), total))


def _inv_class_theorem(name: str, sign: int) -> Any:
    """inv_class(mk(top, n)) = rep(mk(image)) where top is S k (sign 1), 0 (sign 0) or
    −S k (sign −1) and the image is S n / S k, 0 or −S n / S k."""

    def parts(k0: Term, n0: Term) -> tuple[Term, Term, Term]:
        if sign > 0:
            return S(k0), S(n0), k0
        if sign < 0:
            return I.neg(S(k0)), I.neg(S(n0)), k0
        return I.zero, I.zero, nzero

    variables = [k, n] if sign else [n]

    def statement() -> Prop:
        top, image, index = parts(k, n)
        return ForAll(variables, Eq(inv_class(mk(top, n)), Rat.rep(mk(image, index))))

    statement.__name__ = name
    handle = rational.theorem(statement)

    @rational.proof(handle)
    def _prove(ctx: ProofContext) -> None:
        k0, n0 = (ctx.intro(), ctx.intro()) if sign else (k, ctx.intro())
        c0 = ctx.funext("c")
        d0 = ctx.funext("d")
        ctx.propext()
        top, image, index = parts(k0, n0)
        back = ctx.symm(_rep_mk(ctx, image, index))
        if sign > 0:
            top_ne = ctx.spec(ctx.thm(I.of_nat_succ_ne_zero), k0)
        elif sign < 0:
            top_ne = ctx.spec(ctx.thm(neg_succ_ne_zero), k0)
        with ctx.focus():
            h = ctx.intro()
            pos_d = ctx.and_left(h)
            a0, rest = ctx.obtain(ctx.and_right(h))
            b0, rest = ctx.obtain(rest)
            inside = pointwise(ctx, _rep_mk(ctx, top, n0), ctx.and_left(rest), a0, b0)
            pos_b, e1 = ctx.and_left(inside), ctx.and_right(inside)  # a·S n = top·b
            b_ne = ctx.mp(ctx.spec(ctx.thm(I.pos_ne_zero), b0), pos_b)
            nonzero, at_zero = ctx.cases(ctx.and_right(rest))
            with ctx.focus():
                if sign == 0:  # a·S n = 0 with a ≠ 0
                    ctx.exfalso()
                    product = ctx.trans(e1, I.ring_eq(ctx, I.mul(I.zero, b0), I.zero))
                    cases = ctx.mp(ctx.spec(ctx.thm(I.mul_eq_zero), a0, S(n0)), product)
                    left, right = ctx.cases(cases)
                    with ctx.focus():
                        ctx.exact(ctx.mp(ctx.and_left(nonzero), left))
                    with ctx.focus():
                        ctx.exact(ctx.mp(ctx.spec(ctx.thm(I.of_nat_succ_ne_zero), n0), right))
                else:  # c·S k = image·d after cancelling b
                    e2 = ctx.and_right(nonzero)  # c·a = b·d
                    lhs, rhs = I.mul(c0, S(k0)), I.mul(image, d0)
                    coeff = I.neg(c0) if sign > 0 else c0
                    facts = [(e1, coeff), (e2, image)]
                    big = I.linear(ctx, I.mul(lhs, b0), I.mul(rhs, b0), facts)
                    cancel = ctx.spec(ctx.thm(I.mul_right_cancel), lhs, rhs, b0)
                    eq = ctx.mp(ctx.mp(cancel, b_ne), big)
                    ctx.exact(pointwise(ctx, back, ctx.and_intro(pos_d, eq), c0, d0))
            with ctx.focus():
                if sign == 0:  # c = 0
                    w = Var("_w", Int)
                    eq = chain(
                        ctx,
                        ctx.congr(ctx.and_right(at_zero), (w, I.mul(w, I.one))),
                        I.ring_eq(ctx, I.mul(I.zero, I.one), I.mul(I.zero, d0)),
                    )
                    ctx.exact(pointwise(ctx, back, ctx.and_intro(pos_d, eq), c0, d0))
                else:  # a = 0 gives top·b = 0
                    ctx.exfalso()
                    moved = ctx.subst(ctx.and_left(at_zero), e1)  # 0·S n = top·b
                    zero_product = I.ring_eq(ctx, I.mul(I.zero, S(n0)), I.zero)
                    product = ctx.trans(ctx.symm(moved), zero_product)
                    cases = ctx.mp(ctx.spec(ctx.thm(I.mul_eq_zero), top, b0), product)
                    left, right = ctx.cases(cases)
                    with ctx.focus():
                        ctx.exact(ctx.mp(top_ne, left))
                    with ctx.focus():
                        ctx.exact(ctx.mp(b_ne, right))
        with ctx.focus():
            h = ctx.intro()
            inside = pointwise(ctx, _rep_mk(ctx, image, index), h, c0, d0)
            ctx.split()
            ctx.exact(ctx.and_left(inside))
            ctx.exists(top)
            ctx.exists(S(n0))
            ctx.split()
            ctx.exact(_own(ctx, top, n0))
            eq = ctx.and_right(inside)  # c·S index = image·d
            if sign == 0:
                ctx.right()
                ctx.split()
                ctx.rfl()
                ctx.exact(
                    chain(
                        ctx,
                        I.ring_eq(ctx, c0, I.mul(c0, I.one)),
                        eq,
                        I.ring_eq(ctx, I.mul(I.zero, d0), I.zero),
                    )
                )
            else:
                ctx.left()
                ctx.split()
                ctx.exact(top_ne)
                if sign > 0:
                    ctx.exact(eq)
                else:
                    lhs, rhs = I.mul(c0, top), I.mul(S(n0), d0)
                    ctx.exact(I.linear(ctx, lhs, rhs, [(eq, I.neg(I.one))]))

    return handle


inv_class_pos = _inv_class_theorem("inv_class_pos", 1)
inv_class_zero = _inv_class_theorem("inv_class_zero", 0)
inv_class_neg = _inv_class_theorem("inv_class_neg", -1)


@rational.theorem
def inv_exists() -> Prop:
    g = Var("g", Fun(Rat, Rat))
    return Exists(g, ForAll(x, Eq(Rat.rep(g(x)), inv_class(x))))


@rational.proof(inv_exists)
def _prove_inv_exists(ctx: ProofContext) -> None:
    lift = ctx.lift(Rat, Lam(x, inv_class(x)))
    closed = ctx.have(lift.prop.left)
    with ctx.focus():
        x0 = ctx.intro()
        (p0, n0), ex = Q.obtain(ctx, x0)
        ctx.rewrite(ex)
        positive, rest = ctx.cases(ctx.spec(ctx.thm(I.sign_cases), p0))
        w = Var("_c", IRel)

        def close(law: Fact, value: Term) -> None:
            pred = ctx.spec(ctx.thm(Rat.pred_law), value)
            ctx.exact(ctx.subst(ctx.symm(law), pred, (w, Rat.holds(w))))

        with ctx.focus():
            k0, e = ctx.obtain(positive)
            ctx.rewrite(e)
            close(ctx.spec(ctx.thm(inv_class_pos), k0, n0), mk(S(n0), k0))
        with ctx.focus():
            at_zero, negative = ctx.cases(rest)
            with ctx.focus():
                ctx.rewrite(at_zero)
                close(ctx.spec(ctx.thm(inv_class_zero), n0), zero)
            with ctx.focus():
                k0, e = ctx.obtain(negative)
                ctx.rewrite(e)
                close(ctx.spec(ctx.thm(inv_class_neg), k0, n0), mk(I.neg(S(n0)), k0))
    ctx.exact(ctx.mp(lift, closed))


inv: Any = rational.specify("inv", inv_exists)


def div(a: Term, b: Term) -> Term:
    """a / b, written a · inv(b) (so a / 0 = 0)."""
    return mul(a, inv(b))


def _inv_mk_theorem(name: str, class_thm: Any, sign: int) -> Any:
    variables = [k, n] if sign else [n]

    def values(k0: Term, n0: Term) -> tuple[Term, Term]:
        if sign > 0:
            return mk(S(k0), n0), mk(S(n0), k0)
        if sign < 0:
            return mk(I.neg(S(k0)), n0), mk(I.neg(S(n0)), k0)
        return mk(I.zero, n0), zero

    def statement() -> Prop:
        source, image = values(k, n)
        return ForAll(variables, Eq(inv(source), image))

    statement.__name__ = name
    handle = rational.theorem(statement)

    @rational.proof(handle)
    def _prove(ctx: ProofContext) -> None:
        args = [ctx.intro() for _ in variables]
        k0, n0 = (args[0], args[1]) if sign else (k, args[0])
        source, image = values(k0, n0)
        ctx.apply(ctx.spec(ctx.thm(Rat.inj_law), inv(source), image))
        law = ctx.spec(ctx.thm(inv), source)
        ctx.exact(ctx.trans(law, ctx.spec(ctx.thm(class_thm), *args)))

    return handle


inv_mk_pos = _inv_mk_theorem("inv_mk_pos", inv_class_pos, 1)
inv_mk_zero = _inv_mk_theorem("inv_mk_zero", inv_class_zero, 0)
inv_mk_neg = _inv_mk_theorem("inv_mk_neg", inv_class_neg, -1)


@rational.theorem
def inv_zero() -> Prop:
    """The convention for 0: inv(0) = 0."""
    return Eq(inv(zero), zero)


@rational.proof(inv_zero)
def _prove_inv_zero(ctx: ProofContext) -> None:
    ctx.exact(ctx.spec(ctx.thm(inv_mk_zero), nzero))


@rational.theorem
def mul_inv() -> Prop:
    return ForAll(x, ~Eq(x, zero) >> Eq(mul(x, inv(x)), one))


@rational.proof(mul_inv)
def _prove_mul_inv(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    nonzero = ctx.intro()
    (p0, n0), ex = Q.obtain(ctx, x0)
    nonzero = ctx.subst(ex, nonzero)
    ctx.rewrite(ex)
    positive, rest = ctx.cases(ctx.spec(ctx.thm(I.sign_cases), p0))
    with ctx.focus():
        k0, e = ctx.obtain(positive)
        ctx.rewrite(e)
        ctx.rewrite(ctx.spec(ctx.thm(inv_mk_pos), k0, n0))
        ctx.exact(Q.reduce_eq(ctx, mul(mk(S(k0), n0), mk(S(n0), k0)), one))
    with ctx.focus():
        at_zero, negative = ctx.cases(rest)
        with ctx.focus():
            ctx.exfalso()
            moved = ctx.subst(at_zero, nonzero)  # mk(0, n) ≠ 0
            ctx.exact(ctx.mp(moved, ctx.spec(ctx.thm(mk_zero), n0)))
        with ctx.focus():
            k0, e = ctx.obtain(negative)
            ctx.rewrite(e)
            ctx.rewrite(ctx.spec(ctx.thm(inv_mk_neg), k0, n0))
            value = mul(mk(I.neg(S(k0)), n0), mk(I.neg(S(n0)), k0))
            ctx.exact(Q.reduce_eq(ctx, value, one))


# --- order ---------------------------------------------------------------------------


def _nat_pair(*avoid: Term) -> tuple[Term, Term]:
    taken = {name for t in avoid for name, _ in t.free_vars()}
    first = "m" if "m" not in taken else _fresh_name("m", taken)
    taken.add(first)
    second = "n" if "n" not in taken else _fresh_name("n", taken)
    return Var(first, Nat), Var(second, Nat)


def _check_rat(*terms: Term) -> None:
    for t in terms:
        if not isinstance(t, Term) or t.sort != Rat:
            raise AxwTypeError(f"expected terms of sort Rat, got {t!r}")


def le(a: Term, b: Term) -> Prop:
    """a ≤ b, written ∃m n:Nat. a + m/(n + 1) = b."""
    _check_rat(a, b)
    m0, n0 = _nat_pair(a, b)
    return Exists([m0, n0], Eq(add(a, mk(I.of_nat(m0), n0)), b))


def lt(a: Term, b: Term) -> Prop:
    """a < b, written ∃m n:Nat. a + (m + 1)/(n + 1) = b."""
    _check_rat(a, b)
    m0, n0 = _nat_pair(a, b)
    return Exists([m0, n0], Eq(add(a, mk(S(m0), n0)), b))


def _obtain2(ctx: ProofContext, fact: Fact) -> tuple[Term, Term, Fact]:
    m0, rest = ctx.obtain(fact)
    n0, rest = ctx.obtain(rest)
    return m0, n0, rest


def _rel(ctx: ProofContext, lhs: Term, rhs: Term, eq: Fact) -> tuple[Fact, Any, Any]:
    """From eq : lhs = rhs, the relation of their representatives r̄, s̄."""
    cache: dict[Term, Any] = {}
    fl, r = Q.mk_form(ctx, lhs, cache)
    fr, s = Q.mk_form(ctx, rhs, cache)
    return Q.rel_of(ctx, r, s, chain(ctx, ctx.symm(fl), eq, fr)), r, s


@rational.theorem
def le_refl() -> Prop:
    return ForAll(x, le(x, x))


@rational.proof(le_refl)
def _prove_le_refl(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.exists(nzero)
    ctx.exists(nzero)
    ctx.exact(ctx.spec(ctx.thm(add_zero), x0))


@rational.theorem
def le_trans() -> Prop:
    return ForAll([x, y, z], le(x, y) >> (le(y, z) >> le(x, z)))


@rational.proof(le_trans)
def _prove_le_trans(ctx: ProofContext) -> None:
    x0, _, _ = ctx.intro(), ctx.intro(), ctx.intro()
    m1, n1, e1 = _obtain2(ctx, ctx.intro())
    m2, n2, e2 = _obtain2(ctx, ctx.intro())
    top = nadd(nmul(m1, succ(n2)), nmul(m2, succ(n1)))
    ctx.exists(top)
    ctx.exists(den(n1, n2))
    first, second = mk(I.of_nat(m1), n1), mk(I.of_nat(m2), n2)
    w = Var("_w", Rat)
    parts = Q.reduce_eq(ctx, mk(I.of_nat(top), den(n1, n2)), add(first, second))
    step = ctx.trans(
        ctx.congr(parts, (w, add(x0, w))),
        ring_eq(ctx, add(x0, add(first, second)), add(add(x0, first), second)),
    )
    ctx.exact(chain(ctx, step, ctx.congr(e1, (w, add(w, second))), e2))


@rational.theorem
def le_antisymm() -> Prop:
    return ForAll([x, y], le(x, y) >> (le(y, x) >> Eq(x, y)))


@rational.proof(le_antisymm)
def _prove_le_antisymm(ctx: ProofContext) -> None:
    x0, _ = ctx.intro(), ctx.intro()
    m1, n1, e1 = _obtain2(ctx, ctx.intro())
    m2, n2, e2 = _obtain2(ctx, ctx.intro())
    first, second = mk(I.of_nat(m1), n1), mk(I.of_nat(m2), n2)
    w = Var("_w", Rat)
    loop = chain(
        ctx,
        ring_eq(ctx, add(x0, add(first, second)), add(add(x0, first), second)),
        ctx.congr(e1, (w, add(w, second))),
        e2,
        ctx.symm(ctx.spec(ctx.thm(add_zero), x0)),
    )
    total = ctx.mp(ctx.spec(ctx.thm(add_left_cancel), x0, add(first, second), zero), loop)
    rel, r, s = _rel(ctx, add(first, second), zero, total)  # N·1 = 0·S D
    top = nadd(nmul(m1, succ(n2)), nmul(m2, succ(n1)))
    as_int = chain(
        ctx,
        I.ring_eq(ctx, I.of_nat(top), I.mul(r[0], S(s[1]))),
        rel,
        I.ring_eq(ctx, I.mul(s[0], S(r[1])), I.zero),
    )
    nat_zero = ctx.mp(ctx.spec(ctx.thm(I.of_nat_inj), top, nzero), as_int)
    part = ctx.mp(
        ctx.spec(ctx.thm(add_eq_zero_left), nmul(m1, succ(n2)), nmul(m2, succ(n1))), nat_zero
    )
    left, right = ctx.cases(ctx.mp(ctx.spec(ctx.thm(nat_mul_eq_zero), m1, succ(n2)), part))
    with ctx.focus():
        reached = ctx.subst(left, e1)  # x + mk(0, n1) = y
        zero_part = ctx.congr(ctx.spec(ctx.thm(mk_zero), n1), (w, add(x0, w)))
        ctx.exact(
            chain(ctx, ctx.symm(ctx.spec(ctx.thm(add_zero), x0)), ctx.symm(zero_part), reached)
        )
    with ctx.focus():
        ctx.exfalso()
        ctx.exact(ctx.mp(ctx.spec(ctx.thm(succ_ne_zero), n2), right))


def _sub_cases(ctx: ProofContext, x0: Term, y0: Term) -> tuple[Term, Term, Fact, Fact]:
    """Representatives of y − x and the sign cases of the numerator."""
    (p0, n0), e = Q.obtain(ctx, sub(y0, x0))
    return p0, n0, e, ctx.spec(ctx.thm(I.sign_cases), p0)


def _reach(ctx: ProofContext, x0: Term, y0: Term, e: Fact) -> Fact:
    """x + t = y from e : y − x = t."""
    w = Var("_w", Rat)
    moved = ctx.congr(ctx.symm(e), (w, add(x0, w)))
    return ctx.trans(moved, ring_eq(ctx, add(x0, sub(y0, x0)), y0))


@rational.theorem
def le_total() -> Prop:
    return ForAll([x, y], le(x, y) | le(y, x))


@rational.proof(le_total)
def _prove_le_total(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    _, n0, e, cases = _sub_cases(ctx, x0, y0)
    positive, rest = ctx.cases(cases)
    with ctx.focus():
        ctx.left()
        k0, f = ctx.obtain(positive)
        ctx.exists(succ(k0))
        ctx.exists(n0)
        ctx.exact(_reach(ctx, x0, y0, ctx.subst(f, e)))
    with ctx.focus():
        at_zero, negative = ctx.cases(rest)
        with ctx.focus():
            ctx.left()
            ctx.exists(nzero)
            ctx.exists(n0)
            ctx.exact(_reach(ctx, x0, y0, ctx.subst(at_zero, e)))
        with ctx.focus():
            ctx.right()
            k0, f = ctx.obtain(negative)
            ctx.exists(succ(k0))
            ctx.exists(n0)
            moved = ctx.subst(f, e)  # y − x = mk(−S k, n)
            w = Var("_w", Rat)
            ctx.exact(
                chain(
                    ctx,
                    ctx.congr(
                        Q.reduce_eq(ctx, mk(S(k0), n0), neg(mk(I.neg(S(k0)), n0))),
                        (w, add(y0, w)),
                    ),
                    ctx.congr(ctx.symm(moved), (w, add(y0, neg(w)))),
                    ring_eq(ctx, add(y0, neg(sub(y0, x0))), x0),
                )
            )


@rational.theorem
def add_le_add_left() -> Prop:
    return ForAll([x, y, z], le(x, y) >> le(add(z, x), add(z, y)))


@rational.proof(add_le_add_left)
def _prove_add_le_add_left(ctx: ProofContext) -> None:
    x0, _, z0 = ctx.intro(), ctx.intro(), ctx.intro()
    m0, n0, e = _obtain2(ctx, ctx.intro())
    ctx.exists(m0)
    ctx.exists(n0)
    part = mk(I.of_nat(m0), n0)
    w = Var("_w", Rat)
    step = ring_eq(ctx, add(add(z0, x0), part), add(z0, add(x0, part)))
    ctx.exact(ctx.trans(step, ctx.congr(e, (w, add(z0, w)))))


@rational.theorem
def mul_nonneg() -> Prop:
    return ForAll([x, y], le(zero, x) >> (le(zero, y) >> le(zero, mul(x, y))))


@rational.proof(mul_nonneg)
def _prove_mul_nonneg(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    m1, n1, e1 = _obtain2(ctx, ctx.intro())
    m2, n2, e2 = _obtain2(ctx, ctx.intro())
    ctx.exists(nmul(m1, m2))
    ctx.exists(den(n1, n2))
    left, right = add(zero, mk(I.of_nat(m1), n1)), add(zero, mk(I.of_nat(m2), n2))
    first, second = mk(I.of_nat(m1), n1), mk(I.of_nat(m2), n2)
    value = mk(I.of_nat(nmul(m1, m2)), den(n1, n2))
    step = chain(
        ctx,
        ring_eq(ctx, add(zero, value), value),
        Q.reduce_eq(ctx, value, mul(first, second)),
        ring_eq(ctx, mul(first, second), mul(left, right)),
    )
    ctx.exact(ctx.trans(step, congr_args(ctx, mul, (left, right), (e1, e2))))


@rational.theorem
def zero_lt_one() -> Prop:
    return lt(zero, one)


@rational.proof(zero_lt_one)
def _prove_zero_lt_one(ctx: ProofContext) -> None:
    ctx.exists(nzero)
    ctx.exists(nzero)
    ctx.exact(ctx.spec(ctx.thm(zero_add), one))


def _positive_absurd(ctx: ProofContext, x0: Term, m0: Term, n0: Term, e: Fact) -> Fact:
    """⊥ from e : x + mk(S m, n) = x."""
    loop = ctx.trans(e, ctx.symm(ctx.spec(ctx.thm(add_zero), x0)))
    part = mk(S(m0), n0)
    total = ctx.mp(ctx.spec(ctx.thm(add_left_cancel), x0, part, zero), loop)
    rel, r, s = _rel(ctx, part, zero, total)  # S m·1 = 0·S n
    as_int = chain(
        ctx,
        I.ring_eq(ctx, S(m0), I.mul(r[0], S(s[1]))),
        rel,
        I.ring_eq(ctx, I.mul(s[0], S(r[1])), I.zero),
    )
    return ctx.mp(ctx.spec(ctx.thm(I.of_nat_succ_ne_zero), m0), as_int)


@rational.theorem
def lt_irrefl() -> Prop:
    return ForAll(x, ~lt(x, x))


@rational.proof(lt_irrefl)
def _prove_lt_irrefl(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    m0, n0, e = _obtain2(ctx, ctx.intro())
    ctx.exact(_positive_absurd(ctx, x0, m0, n0, e))


@rational.theorem
def lt_iff_le_ne() -> Prop:
    return ForAll([x, y], Iff(lt(x, y), le(x, y) & ~Eq(x, y)))


@rational.proof(lt_iff_le_ne)
def _prove_lt_iff_le_ne(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    ctx.split()
    with ctx.focus():
        m0, n0, e = _obtain2(ctx, ctx.intro())
        ctx.split()
        with ctx.focus():
            ctx.exists(succ(m0))
            ctx.exists(n0)
            ctx.exact(e)
        with ctx.focus():
            same = ctx.intro()
            ctx.exact(_positive_absurd(ctx, y0, m0, n0, ctx.subst(same, e)))
    with ctx.focus():
        h = ctx.intro()
        m0, n0, e = _obtain2(ctx, ctx.and_left(h))
        at_zero, positive = ctx.cases(ctx.spec(ctx.thm(I.nat_cases), m0))
        with ctx.focus():
            ctx.exfalso()
            w = Var("_w", Rat)
            zero_part = ctx.congr(ctx.spec(ctx.thm(mk_zero), n0), (w, add(x0, w)))
            same = chain(
                ctx,
                ctx.symm(ctx.spec(ctx.thm(add_zero), x0)),
                ctx.symm(zero_part),
                ctx.subst(at_zero, e),
            )
            ctx.exact(ctx.mp(ctx.and_right(h), same))
        with ctx.focus():
            k0, f = ctx.obtain(positive)
            ctx.exists(k0)
            ctx.exists(n0)
            ctx.exact(ctx.subst(f, e))


# --- decidability -----------------------------------------------------------------------


@rational.theorem
def eq_dec() -> Prop:
    """Equality of rational numbers is decidable (without classical.em)."""
    return ForAll([x, y], Eq(x, y) | ~Eq(x, y))


@rational.proof(eq_dec)
def _prove_eq_dec(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    (p0, n0), ex = Q.obtain(ctx, x0)
    (q0, m0), ey = Q.obtain(ctx, y0)
    same, different = ctx.cases(ctx.spec(ctx.thm(I.eq_dec), I.mul(p0, S(m0)), I.mul(q0, S(n0))))
    with ctx.focus():
        ctx.left()
        middle = Q.mk_eq_of(ctx, (p0, n0), (q0, m0), same)
        ctx.exact(chain(ctx, ex, middle, ctx.symm(ey)))
    with ctx.focus():
        ctx.right()
        h = ctx.intro()
        rel = Q.rel_of(ctx, (p0, n0), (q0, m0), chain(ctx, ctx.symm(ex), h, ey))
        ctx.exact(ctx.mp(different, rel))


@rational.theorem
def le_dec() -> Prop:
    """The order of the rational numbers is decidable (without classical.em)."""
    return ForAll([x, y], le(x, y) | ~le(x, y))


@rational.theorem
def lt_dec() -> Prop:
    return ForAll([x, y], lt(x, y) | ~lt(x, y))


def _difference(ctx: ProofContext, x0: Term, part: Term, f: Fact) -> Fact:
    """part = y − x from f : x + part = y."""
    w = Var("_w", Rat)
    step = ring_eq(ctx, part, sub(add(x0, part), x0))
    return ctx.trans(step, ctx.congr(f, (w, sub(w, x0))))


def _prove_order_dec(ctx: ProofContext, strict: bool) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    _, n0, e, cases = _sub_cases(ctx, x0, y0)
    positive, rest = ctx.cases(cases)
    with ctx.focus():
        ctx.left()
        k0, f = ctx.obtain(positive)
        ctx.exists(k0 if strict else succ(k0))
        ctx.exists(n0)
        ctx.exact(_reach(ctx, x0, y0, ctx.subst(f, e)))
    with ctx.focus():
        at_zero, negative = ctx.cases(rest)
        with ctx.focus():
            if not strict:
                ctx.left()
                ctx.exists(nzero)
                ctx.exists(n0)
                ctx.exact(_reach(ctx, x0, y0, ctx.subst(at_zero, e)))
            else:
                ctx.right()
                m1, n1, f = _obtain2(ctx, ctx.intro())
                part = mk(S(m1), n1)
                same = ctx.trans(_difference(ctx, x0, part, f), ctx.subst(at_zero, e))
                rel, r, s = _rel(ctx, part, mk(I.zero, n0), same)  # S m·S n = 0·S n1
                as_int = chain(
                    ctx,
                    I.ring_eq(ctx, S(den(m1, n0)), I.mul(r[0], S(s[1]))),
                    rel,
                    I.ring_eq(ctx, I.mul(s[0], S(r[1])), I.zero),
                )
                ctx.exact(ctx.mp(ctx.spec(ctx.thm(I.of_nat_succ_ne_zero), den(m1, n0)), as_int))
        with ctx.focus():
            ctx.right()
            k0, g = ctx.obtain(negative)
            m1, n1, f = _obtain2(ctx, ctx.intro())
            top = succ(m1) if strict else m1
            part = mk(I.of_nat(top), n1)
            target = mk(I.neg(S(k0)), n0)
            same = ctx.trans(_difference(ctx, x0, part, f), ctx.subst(g, e))
            rel, r, s = _rel(ctx, part, target, same)  # top·S n = −S k·S n1
            as_int = chain(
                ctx,
                I.ring_eq(ctx, I.of_nat(nmul(top, succ(n0))), I.mul(r[0], S(s[1]))),
                rel,
                I.ring_eq(ctx, I.mul(s[0], S(r[1])), I.neg(S(den(k0, n1)))),
            )
            absurd = ctx.spec(ctx.thm(I.of_nat_ne_neg), nmul(top, succ(n0)), den(k0, n1))
            ctx.exact(ctx.mp(absurd, as_int))


rational.proof(le_dec)(lambda ctx: _prove_order_dec(ctx, False))
rational.proof(lt_dec)(lambda ctx: _prove_order_dec(ctx, True))


# --- embeddings Nat → Int → Rat ----------------------------------------------------------

i, j = Var("i", Int), Var("j", Int)


@rational.theorem
def of_int_inj() -> Prop:
    return ForAll([i, j], Eq(of_int(i), of_int(j)) >> Eq(i, j))


@rational.proof(of_int_inj)
def _prove_of_int_inj(ctx: ProofContext) -> None:
    i0, j0 = ctx.intro(), ctx.intro()
    rel = Q.rel_of(ctx, (i0, nzero), (j0, nzero), ctx.intro())  # i·1 = j·1
    ctx.exact(
        chain(
            ctx,
            I.ring_eq(ctx, i0, I.mul(i0, S(nzero))),
            rel,
            I.ring_eq(ctx, I.mul(j0, S(nzero)), j0),
        )
    )


def _int_identity(name: str, count: int, build: Any) -> Any:
    variables = [i, j][:count]

    def statement() -> Prop:
        lhs, rhs = build(*variables)
        return ForAll(variables, Eq(lhs, rhs))

    statement.__name__ = name
    handle = rational.theorem(statement)

    @rational.proof(handle)
    def _prove(ctx: ProofContext) -> None:
        values = [ctx.intro() for _ in variables]
        ctx.exact(Q.reduce_eq(ctx, *build(*values)))

    return handle


of_int_add = _int_identity(
    "of_int_add", 2, lambda a, b: (of_int(I.add(a, b)), add(of_int(a), of_int(b)))
)
of_int_mul = _int_identity(
    "of_int_mul", 2, lambda a, b: (of_int(I.mul(a, b)), mul(of_int(a), of_int(b)))
)
of_int_neg = _int_identity("of_int_neg", 1, lambda a: (of_int(I.neg(a)), neg(of_int(a))))


@rational.theorem
def of_int_le() -> Prop:
    return ForAll([i, j], Iff(I.le(i, j), le(of_int(i), of_int(j))))


@rational.proof(of_int_le)
def _prove_of_int_le(ctx: ProofContext) -> None:
    i0, j0 = ctx.intro(), ctx.intro()
    ctx.split()
    with ctx.focus():
        k0, e = ctx.obtain(ctx.intro())  # i + of_nat k = j
        ctx.exists(k0)
        ctx.exists(nzero)
        w = Var("_w", Int)
        step = Q.reduce_eq(
            ctx, add(of_int(i0), mk(I.of_nat(k0), nzero)), of_int(I.add(i0, I.of_nat(k0)))
        )
        ctx.exact(ctx.trans(step, ctx.congr(e, (w, of_int(w)))))
    with ctx.focus():
        m0, n0, f = _obtain2(ctx, ctx.intro())
        rel, _, _ = _rel(ctx, add(of_int(i0), mk(I.of_nat(m0), n0)), of_int(j0), f)
        diff = I.sub(j0, i0)
        w = Var("_w", Int)

        def reach(g: Fact) -> Fact:  # i + t = j from j − i = t
            moved = ctx.congr(ctx.symm(g), (w, I.add(i0, w)))
            return ctx.trans(moved, I.ring_eq(ctx, I.add(i0, diff), j0))

        positive, rest = ctx.cases(ctx.spec(ctx.thm(I.sign_cases), diff))
        with ctx.focus():
            k0, g = ctx.obtain(positive)
            ctx.exists(succ(k0))
            ctx.exact(reach(g))
        with ctx.focus():
            at_zero, negative = ctx.cases(rest)
            with ctx.focus():
                ctx.exists(nzero)
                ctx.exact(reach(at_zero))
            with ctx.focus():
                ctx.exfalso()
                k0, g = ctx.obtain(negative)
                # m = (j − i)·S n = −S k·S n
                as_int = I.linear(
                    ctx, I.of_nat(m0), I.neg(S(den(k0, n0))), [(rel, I.one), (g, S(n0))]
                )
                ctx.exact(ctx.mp(ctx.spec(ctx.thm(I.of_nat_ne_neg), m0, den(k0, n0)), as_int))


@rational.theorem
def of_nat_inj() -> Prop:
    return ForAll([m, n], Eq(of_nat(m), of_nat(n)) >> Eq(m, n))


@rational.proof(of_nat_inj)
def _prove_of_nat_inj(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    same = ctx.mp(ctx.spec(ctx.thm(of_int_inj), I.of_nat(m0), I.of_nat(n0)), h)
    ctx.exact(ctx.mp(ctx.spec(ctx.thm(I.of_nat_inj), m0, n0), same))


@rational.theorem
def of_nat_add() -> Prop:
    return ForAll([m, n], Eq(of_nat(nadd(m, n)), add(of_nat(m), of_nat(n))))


@rational.proof(of_nat_add)
def _prove_of_nat_add(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    ctx.exact(Q.reduce_eq(ctx, of_nat(nadd(m0, n0)), add(of_nat(m0), of_nat(n0))))


@rational.theorem
def of_nat_mul() -> Prop:
    return ForAll([m, n], Eq(of_nat(nmul(m, n)), mul(of_nat(m), of_nat(n))))


@rational.proof(of_nat_mul)
def _prove_of_nat_mul(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    ctx.exact(Q.reduce_eq(ctx, of_nat(nmul(m0, n0)), mul(of_nat(m0), of_nat(n0))))


@rational.theorem
def of_nat_le() -> Prop:
    return ForAll([m, n], Iff(nat_le(m, n), le(of_nat(m), of_nat(n))))


@rational.proof(of_nat_le)
def _prove_of_nat_le(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    to_int = ctx.spec(ctx.thm(I.of_nat_le), m0, n0)
    to_rat = ctx.spec(ctx.thm(of_int_le), I.of_nat(m0), I.of_nat(n0))
    ctx.split()
    with ctx.focus():
        h = ctx.intro()
        ctx.exact(ctx.mp(ctx.and_left(to_rat), ctx.mp(ctx.and_left(to_int), h)))
    with ctx.focus():
        h = ctx.intro()
        ctx.exact(ctx.mp(ctx.and_right(to_int), ctx.mp(ctx.and_right(to_rat), h)))


# --- more order lemmas (used by the Dedekind reals, M12d) --------------------------------


def half(t: Term) -> Term:
    """t / 2, written t · (1/2)."""
    return mul(t, literal(1, 2))


def mid(a: Term, b: Term) -> Term:
    """The midpoint (a + b) / 2."""
    return half(add(a, b))


def _iff(ctx: ProofContext, handle: Any, *terms: Term) -> tuple[Fact, Fact]:
    both = ctx.spec(ctx.thm(handle), *terms)
    return ctx.and_left(both), ctx.and_right(both)


@rational.theorem
def le_of_lt() -> Prop:
    return ForAll([x, y], lt(x, y) >> le(x, y))


@rational.proof(le_of_lt)
def _prove_le_of_lt(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    forward, _ = _iff(ctx, lt_iff_le_ne, x0, y0)
    ctx.exact(ctx.and_left(ctx.mp(forward, ctx.intro())))


@rational.theorem
def ne_of_lt() -> Prop:
    return ForAll([x, y], lt(x, y) >> ~Eq(x, y))


@rational.proof(ne_of_lt)
def _prove_ne_of_lt(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    forward, _ = _iff(ctx, lt_iff_le_ne, x0, y0)
    ctx.exact(ctx.and_right(ctx.mp(forward, ctx.intro())))


def _lt_of(ctx: ProofContext, x0: Term, y0: Term, below: Fact, different: Fact) -> Fact:
    _, backward = _iff(ctx, lt_iff_le_ne, x0, y0)
    return ctx.mp(backward, ctx.and_intro(below, different))


@rational.theorem
def lt_of_lt_of_le() -> Prop:
    return ForAll([x, y, z], lt(x, y) >> (le(y, z) >> lt(x, z)))


@rational.proof(lt_of_lt_of_le)
def _prove_lt_of_lt_of_le(ctx: ProofContext) -> None:
    x0, y0, z0 = ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    below = ctx.mp(ctx.spec(ctx.thm(le_of_lt), x0, y0), h1)
    total = ctx.mp(ctx.mp(ctx.spec(ctx.thm(le_trans), x0, y0, z0), below), h2)
    different = ctx.have(~Eq(x0, z0))
    with ctx.focus():
        same = ctx.intro()
        back = ctx.subst(ctx.symm(same), h2)  # le y x
        equal = ctx.mp(ctx.mp(ctx.spec(ctx.thm(le_antisymm), x0, y0), below), back)
        ctx.exact(ctx.mp(ctx.mp(ctx.spec(ctx.thm(ne_of_lt), x0, y0), h1), equal))
    ctx.exact(_lt_of(ctx, x0, z0, total, different))


@rational.theorem
def lt_of_le_of_lt() -> Prop:
    return ForAll([x, y, z], le(x, y) >> (lt(y, z) >> lt(x, z)))


@rational.proof(lt_of_le_of_lt)
def _prove_lt_of_le_of_lt(ctx: ProofContext) -> None:
    x0, y0, z0 = ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    above = ctx.mp(ctx.spec(ctx.thm(le_of_lt), y0, z0), h2)
    total = ctx.mp(ctx.mp(ctx.spec(ctx.thm(le_trans), x0, y0, z0), h1), above)
    different = ctx.have(~Eq(x0, z0))
    with ctx.focus():
        same = ctx.intro()
        back = ctx.subst(same, h1)  # le z y
        equal = ctx.mp(ctx.mp(ctx.spec(ctx.thm(le_antisymm), y0, z0), above), back)
        ctx.exact(ctx.mp(ctx.mp(ctx.spec(ctx.thm(ne_of_lt), y0, z0), h2), equal))
    ctx.exact(_lt_of(ctx, x0, z0, total, different))


@rational.theorem
def lt_trans() -> Prop:
    return ForAll([x, y, z], lt(x, y) >> (lt(y, z) >> lt(x, z)))


@rational.proof(lt_trans)
def _prove_lt_trans(ctx: ProofContext) -> None:
    x0, y0, z0 = ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    above = ctx.mp(ctx.spec(ctx.thm(le_of_lt), y0, z0), h2)
    ctx.exact(ctx.mp(ctx.mp(ctx.spec(ctx.thm(lt_of_lt_of_le), x0, y0, z0), h1), above))


@rational.theorem
def lt_or_le() -> Prop:
    """x < y or y ≤ x (without classical.em)."""
    return ForAll([x, y], lt(x, y) | le(y, x))


@rational.proof(lt_or_le)
def _prove_lt_or_le(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    below, above = ctx.cases(ctx.spec(ctx.thm(le_total), x0, y0))
    with ctx.focus():
        same, different = ctx.cases(ctx.spec(ctx.thm(eq_dec), x0, y0))
        with ctx.focus():
            ctx.right()
            ctx.rewrite(same)
            ctx.exact(ctx.spec(ctx.thm(le_refl), y0))
        with ctx.focus():
            ctx.left()
            ctx.exact(_lt_of(ctx, x0, y0, below, different))
    with ctx.focus():
        ctx.right()
        ctx.exact(above)


@rational.theorem
def not_lt_of_le() -> Prop:
    return ForAll([x, y], le(x, y) >> ~lt(y, x))


@rational.proof(not_lt_of_le)
def _prove_not_lt_of_le(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    loop = ctx.mp(ctx.mp(ctx.spec(ctx.thm(lt_of_le_of_lt), x0, y0, x0), h1), h2)
    ctx.exact(ctx.mp(ctx.spec(ctx.thm(lt_irrefl), x0), loop))


@rational.theorem
def add_lt_add_left() -> Prop:
    return ForAll([x, y, z], lt(x, y) >> lt(add(z, x), add(z, y)))


@rational.proof(add_lt_add_left)
def _prove_add_lt_add_left(ctx: ProofContext) -> None:
    x0, _, z0 = ctx.intro(), ctx.intro(), ctx.intro()
    m0, n0, e = _obtain2(ctx, ctx.intro())
    ctx.exists(m0)
    ctx.exists(n0)
    part = mk(S(m0), n0)
    w = Var("_w", Rat)
    step = ring_eq(ctx, add(add(z0, x0), part), add(z0, add(x0, part)))
    ctx.exact(ctx.trans(step, ctx.congr(e, (w, add(z0, w)))))


@rational.theorem
def lt_add_pos() -> Prop:
    """0 < e → x < x + e."""
    return ForAll([x, y], lt(zero, y) >> lt(x, add(x, y)))


@rational.proof(lt_add_pos)
def _prove_lt_add_pos(ctx: ProofContext) -> None:
    x0, _ = ctx.intro(), ctx.intro()
    m0, n0, f = _obtain2(ctx, ctx.intro())  # 0 + δ = e
    ctx.exists(m0)
    ctx.exists(n0)
    part = mk(S(m0), n0)
    w = Var("_w", Rat)
    step = ring_eq(ctx, add(x0, part), add(x0, add(zero, part)))
    ctx.exact(ctx.trans(step, ctx.congr(f, (w, add(x0, w)))))


@rational.theorem
def sub_pos() -> Prop:
    """x < y ↔ 0 < y − x."""
    return ForAll([x, y], Iff(lt(x, y), lt(zero, sub(y, x))))


@rational.proof(sub_pos)
def _prove_sub_pos(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    w = Var("_w", Rat)
    ctx.split()
    with ctx.focus():
        m0, n0, e = _obtain2(ctx, ctx.intro())  # x + δ = y
        ctx.exists(m0)
        ctx.exists(n0)
        part = mk(S(m0), n0)
        step = ring_eq(ctx, add(zero, part), sub(add(x0, part), x0))
        ctx.exact(ctx.trans(step, ctx.congr(e, (w, sub(w, x0)))))
    with ctx.focus():
        m0, n0, f = _obtain2(ctx, ctx.intro())  # 0 + δ = y − x
        ctx.exists(m0)
        ctx.exists(n0)
        part = mk(S(m0), n0)
        ctx.exact(
            chain(
                ctx,
                ring_eq(ctx, add(x0, part), add(x0, add(zero, part))),
                ctx.congr(f, (w, add(x0, w))),
                ring_eq(ctx, add(x0, sub(y0, x0)), y0),
            )
        )


@rational.theorem
def neg_lt_neg() -> Prop:
    return ForAll([x, y], lt(x, y) >> lt(neg(y), neg(x)))


@rational.proof(neg_lt_neg)
def _prove_neg_lt_neg(ctx: ProofContext) -> None:
    x0, _ = ctx.intro(), ctx.intro()
    m0, n0, e = _obtain2(ctx, ctx.intro())  # x + δ = y
    ctx.exists(m0)
    ctx.exists(n0)
    part = mk(S(m0), n0)
    w = Var("_w", Rat)
    moved = ctx.symm(ctx.congr(e, (w, add(neg(w), part))))  # −y + δ = −(x + δ) + δ
    ctx.exact(ctx.trans(moved, ring_eq(ctx, add(neg(add(x0, part)), part), neg(x0))))


@rational.theorem
def mid_gt() -> Prop:
    """x < y → x < (x + y)/2."""
    return ForAll([x, y], lt(x, y) >> lt(x, mid(x, y)))


@rational.theorem
def mid_lt() -> Prop:
    """x < y → (x + y)/2 < y."""
    return ForAll([x, y], lt(x, y) >> lt(mid(x, y), y))


def _prove_mid(ctx: ProofContext, upper: bool) -> None:
    x0, _ = ctx.intro(), ctx.intro()
    m0, n0, e = _obtain2(ctx, ctx.intro())  # x + δ = y
    part = mk(S(m0), n0)
    small = mk(S(m0), den(n0, numeral(1)))  # δ/2
    ctx.exists(m0)
    ctx.exists(den(n0, numeral(1)))
    w = Var("_w", Rat)
    expanded = add(x0, part)
    if not upper:  # x + δ/2 = (x + y)/2
        step = ring_eq(ctx, add(x0, small), mid(x0, expanded))
        ctx.exact(ctx.trans(step, ctx.congr(e, (w, mid(x0, w)))))
    else:  # (x + y)/2 + δ/2 = y
        ctx.exact(
            chain(
                ctx,
                ctx.symm(ctx.congr(e, (w, add(mid(x0, w), small)))),
                ring_eq(ctx, add(mid(x0, expanded), small), expanded),
                e,
            )
        )


rational.proof(mid_gt)(lambda ctx: _prove_mid(ctx, False))
rational.proof(mid_lt)(lambda ctx: _prove_mid(ctx, True))


@rational.theorem
def half_pos() -> Prop:
    return ForAll(x, lt(zero, x) >> lt(zero, half(x)))


@rational.proof(half_pos)
def _prove_half_pos(ctx: ProofContext) -> None:
    ctx.intro()
    m0, n0, f = _obtain2(ctx, ctx.intro())  # 0 + δ = x
    ctx.exists(m0)
    ctx.exists(den(n0, numeral(1)))
    w = Var("_w", Rat)
    small = mk(S(m0), den(n0, numeral(1)))
    step = ring_eq(ctx, add(zero, small), half(add(zero, mk(S(m0), n0))))
    ctx.exact(ctx.trans(step, ctx.congr(f, (w, half(w)))))


@rational.theorem
def mul_lt_mul_pos() -> Prop:
    """x < y → 0 < z → x·z < y·z."""
    return ForAll([x, y, z], lt(x, y) >> (lt(zero, z) >> lt(mul(x, z), mul(y, z))))


@rational.proof(mul_lt_mul_pos)
def _prove_mul_lt_mul_pos(ctx: ProofContext) -> None:
    x0, _, _ = ctx.intro(), ctx.intro(), ctx.intro()
    m1, n1, e1 = _obtain2(ctx, ctx.intro())  # x + δ1 = y
    m2, n2, e2 = _obtain2(ctx, ctx.intro())  # 0 + δ2 = z
    ctx.exists(den(m1, m2))
    ctx.exists(den(n1, n2))
    ctx.rewrite(e1, reverse=True)
    ctx.rewrite(e2, reverse=True)
    first, second = mk(S(m1), n1), add(zero, mk(S(m2), n2))
    lhs = add(mul(x0, second), mk(S(den(m1, m2)), den(n1, n2)))
    ctx.exact(ring_eq(ctx, lhs, mul(add(x0, first), second)))


@rational.theorem
def archimedean() -> Prop:
    """Every rational number is below a natural number."""
    k_ = Var("k", Nat)
    return ForAll(x, Exists(k_, lt(x, of_nat(k_))))


@rational.proof(archimedean)
def _prove_archimedean(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    (p0, n0), ex = Q.obtain(ctx, x0)
    (a0, b0), ep = I.Q.obtain(ctx, p0)
    ctx.rewrite(ex)
    ctx.rewrite(ep)
    ctx.exists(succ(a0))
    top = nadd(nadd(nmul(a0, n0), n0), b0)
    ctx.exists(top)
    ctx.exists(n0)
    value = mk(I.mk(a0, b0), n0)
    ctx.exact(ring_eq(ctx, add(value, mk(S(top), n0)), of_nat(succ(a0))))


@rational.theorem
def le_lt_or_eq() -> Prop:
    return ForAll([x, y], le(x, y) >> (lt(x, y) | Eq(x, y)))


@rational.proof(le_lt_or_eq)
def _prove_le_lt_or_eq(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    below = ctx.intro()
    same, different = ctx.cases(ctx.spec(ctx.thm(eq_dec), x0, y0))
    with ctx.focus():
        ctx.right()
        ctx.exact(same)
    with ctx.focus():
        ctx.left()
        ctx.exact(_lt_of(ctx, x0, y0, below, different))


@rational.theorem
def add_lt_add() -> Prop:
    a, b, c, d = (Var(name, Rat) for name in "abcd")
    return ForAll([a, b, c, d], lt(a, b) >> (lt(c, d) >> lt(add(a, c), add(b, d))))


@rational.proof(add_lt_add)
def _prove_add_lt_add(ctx: ProofContext) -> None:
    a0, b0, c0, d0 = (ctx.intro() for _ in range(4))
    h1, h2 = ctx.intro(), ctx.intro()
    first = ctx.mp(ctx.spec(ctx.thm(add_lt_add_left), c0, d0, a0), h2)  # a + c < a + d
    shifted = ctx.mp(ctx.spec(ctx.thm(add_lt_add_left), a0, b0, d0), h1)  # d + a < d + b
    w = Var("_w", Rat)
    turned = ctx.subst(ring_eq(ctx, add(d0, a0), add(a0, d0)), shifted, (w, lt(w, add(d0, b0))))
    second = ctx.subst(ring_eq(ctx, add(d0, b0), add(b0, d0)), turned, (w, lt(add(a0, d0), w)))
    ctx.exact(
        ctx.mp(
            ctx.mp(ctx.spec(ctx.thm(lt_trans), add(a0, c0), add(a0, d0), add(b0, d0)), first),
            second,
        )
    )


@rational.theorem
def add_pos() -> Prop:
    return ForAll([x, y], lt(zero, x) >> (lt(zero, y) >> lt(zero, add(x, y))))


@rational.proof(add_pos)
def _prove_add_pos(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    both = ctx.mp(ctx.mp(ctx.spec(ctx.thm(add_lt_add), zero, x0, zero, y0), h1), h2)
    w = Var("_w", Rat)
    ctx.exact(ctx.subst(ring_eq(ctx, add(zero, zero), zero), both, (w, lt(w, add(x0, y0)))))


@rational.theorem
def sub_lt_self() -> Prop:
    """0 < y → x − y < x."""
    return ForAll([x, y], lt(zero, y) >> lt(sub(x, y), x))


@rational.proof(sub_lt_self)
def _prove_sub_lt_self(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    up = ctx.mp(ctx.spec(ctx.thm(lt_add_pos), sub(x0, y0), y0), ctx.intro())
    w = Var("_w", Rat)
    back = ring_eq(ctx, add(sub(x0, y0), y0), x0)
    ctx.exact(ctx.subst(back, up, (w, lt(sub(x0, y0), w))))


@rational.theorem
def half_add_half() -> Prop:
    return ForAll(x, Eq(add(half(x), half(x)), x))


@rational.proof(half_add_half)
def _prove_half_add_half(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.exact(ring_eq(ctx, add(half(x0), half(x0)), x0))


@rational.theorem
def add_right_cancel() -> Prop:
    return ForAll([z, x, y], Eq(add(x, z), add(y, z)) >> Eq(x, y))


@rational.proof(add_right_cancel)
def _prove_add_right_cancel(ctx: ProofContext) -> None:
    z0, x0, y0 = ctx.intro(), ctx.intro(), ctx.intro()
    h = ctx.intro()
    w = Var("_w", Rat)
    first = ring_eq(ctx, x0, add(add(x0, z0), neg(z0)))
    last = ring_eq(ctx, add(add(y0, z0), neg(z0)), y0)
    ctx.exact(chain(ctx, first, ctx.congr(h, (w, add(w, neg(z0)))), last))


def linear(ctx: ProofContext, lhs: Term, rhs: Term, facts: Any) -> Fact:
    """lhs = rhs from facts sₖ = tₖ and coefficients cₖ when lhs − rhs = Σcₖ(sₖ − tₖ) is a
    ring identity over Rat atoms."""
    return RING.linear(ctx, lhs, rhs, facts)


@rational.theorem
def of_nat_succ() -> Prop:
    return ForAll(n, Eq(of_nat(succ(n)), add(of_nat(n), one)))


@rational.proof(of_nat_succ)
def _prove_of_nat_succ(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.exact(Q.reduce_eq(ctx, of_nat(succ(n0)), add(of_nat(n0), one)))


@rational.theorem
def two_quarters() -> Prop:
    """t − (t/4 + t/4) = t/2."""
    quarter = half(half(x))
    return ForAll(x, Eq(sub(x, add(quarter, quarter)), half(x)))


@rational.proof(two_quarters)
def _prove_two_quarters(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    facts = [
        (ctx.spec(ctx.thm(half_add_half), x0), neg(one)),
        (ctx.spec(ctx.thm(half_add_half), half(x0)), neg(one)),
    ]
    quarter = half(half(x0))
    ctx.exact(linear(ctx, sub(x0, add(quarter, quarter)), half(x0), facts))


@rational.theorem
def half_quarter() -> Prop:
    """t − (t/2 + t/4) = t/4."""
    quarter = half(half(x))
    return ForAll(x, Eq(sub(x, add(half(x), quarter)), quarter))


@rational.proof(half_quarter)
def _prove_half_quarter(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    facts = [
        (ctx.spec(ctx.thm(half_add_half), x0), neg(one)),
        (ctx.spec(ctx.thm(half_add_half), half(x0)), neg(one)),
    ]
    quarter = half(half(x0))
    ctx.exact(linear(ctx, sub(x0, add(half(x0), quarter)), quarter, facts))


# --- products and inverses in the order (used by the Dedekind reals, M12d step 2) ---------

rq, ra, rb, rc, rd = (Var(name, Rat) for name in "qabcd")


def pos_lt(ctx: ProofContext, lo: Term, hi: Term, gap: Term, pos: Fact, facts: Any = ()) -> Fact:
    """lo < hi from pos : 0 < gap and the identity lo + gap = hi: a ring identity or, with
    facts sₖ = tₖ and coefficients cₖ, a `linear` consequence of them."""
    up = ctx.mp(ctx.spec(ctx.thm(lt_add_pos), lo, gap), pos)  # lo < lo + gap
    total = add(lo, gap)
    same = linear(ctx, total, hi, facts) if facts else ring_eq(ctx, total, hi)
    return ctx.subst(same, up, (_w, lt(lo, _w)))


def gap_pos(ctx: ProofContext, lo: Term, hi: Term, fact: Fact) -> Fact:
    """0 < hi − lo from lo < hi."""
    forward, _ = _iff(ctx, sub_pos, lo, hi)
    return ctx.mp(forward, fact)


def _use(ctx: ProofContext, handle: Any, terms: Any, *facts: Fact) -> Fact:
    """Instantiate a theorem and discharge its hypotheses in order."""
    result = ctx.spec(ctx.thm(handle), *terms)
    for fact in facts:
        result = ctx.mp(result, fact)
    return result


@rational.theorem
def mul_pos() -> Prop:
    return ForAll([x, y], lt(zero, x) >> (lt(zero, y) >> lt(zero, mul(x, y))))


@rational.proof(mul_pos)
def _prove_mul_pos(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    raised = _use(ctx, mul_lt_mul_pos, (zero, x0, y0), h1, h2)  # 0·y < x·y
    ctx.exact(ctx.subst(ring_eq(ctx, mul(zero, y0), zero), raised, (_w, lt(_w, mul(x0, y0)))))


@rational.theorem
def add_pos_of_nonneg() -> Prop:
    """0 ≤ x → 0 < y → 0 < x + y."""
    return ForAll([x, y], le(zero, x) >> (lt(zero, y) >> lt(zero, add(x, y))))


@rational.proof(add_pos_of_nonneg)
def _prove_add_pos_of_nonneg(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    up = _use(ctx, lt_add_pos, (x0, y0), h2)
    ctx.exact(_use(ctx, lt_of_le_of_lt, (zero, x0, add(x0, y0)), h1, up))


@rational.theorem
def inv_pos() -> Prop:
    return ForAll(x, lt(zero, x) >> lt(zero, inv(x)))


def _nonzero(ctx: ProofContext, t: Term, pos: Fact) -> Fact:
    """t ≠ 0 from 0 < t."""
    nonzero = ctx.have(~Eq(t, zero))
    with ctx.focus():
        same = ctx.intro()
        ctx.exact(ctx.mp(_use(ctx, ne_of_lt, (zero, t), pos), ctx.symm(same)))
    return nonzero


@rational.proof(inv_pos)
def _prove_inv_pos(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    h = ctx.intro()
    one_is = _use(ctx, mul_inv, (x0,), _nonzero(ctx, x0, h))  # x·inv x = 1
    positive, nonpos = ctx.cases(ctx.spec(ctx.thm(lt_or_le), zero, inv(x0)))
    with ctx.focus():
        ctx.exact(positive)
    with ctx.focus():
        ctx.exfalso()
        smaller, same = ctx.cases(_use(ctx, le_lt_or_eq, (inv(x0), zero), nonpos))
        with ctx.focus():
            prod = _use(ctx, mul_lt_mul_pos, (inv(x0), zero, x0), smaller, h)
            to_one = ctx.trans(ring_eq(ctx, mul(inv(x0), x0), mul(x0, inv(x0))), one_is)
            moved = ctx.subst(to_one, prod, (_w, lt(_w, mul(zero, x0))))
            moved = ctx.subst(ring_eq(ctx, mul(zero, x0), zero), moved, (_w, lt(one, _w)))
            loop = _use(ctx, lt_trans, (zero, one, zero), ctx.thm(zero_lt_one), moved)
            ctx.exact(ctx.mp(ctx.spec(ctx.thm(lt_irrefl), zero), loop))
        with ctx.focus():
            to_zero = chain(
                ctx,
                ctx.symm(ring_eq(ctx, mul(x0, zero), zero)),
                ctx.symm(ctx.congr(same, (_w, mul(x0, _w)))),
                one_is,
            )
            ctx.exact(ctx.mp(ctx.thm(zero_ne_one), to_zero))


def inverse_facts(ctx: ProofContext, t: Term, pos: Fact) -> tuple[Fact, Fact]:
    """0 < inv t and t·inv t = 1 from 0 < t."""
    return _use(ctx, inv_pos, (t,), pos), _use(ctx, mul_inv, (t,), _nonzero(ctx, t, pos))


@rational.theorem
def mul_lt_mul() -> Prop:
    """0 < a → a < c → 0 < b → b < d → a·b < c·d."""
    conclusion = lt(mul(ra, rb), mul(rc, rd))
    return ForAll(
        [ra, rb, rc, rd],
        lt(zero, ra) >> (lt(ra, rc) >> (lt(zero, rb) >> (lt(rb, rd) >> conclusion))),
    )


@rational.proof(mul_lt_mul)
def _prove_mul_lt_mul(ctx: ProofContext) -> None:
    a0, b0, c0, d0 = (ctx.intro() for _ in range(4))
    pa, ac, pb, bd = (ctx.intro() for _ in range(4))
    first = _use(ctx, mul_lt_mul_pos, (a0, c0, b0), ac, pb)  # ab < cb
    pc = _use(ctx, lt_trans, (zero, a0, c0), pa, ac)
    second = _use(ctx, mul_lt_mul_pos, (b0, d0, c0), bd, pc)  # bc < dc
    second = ctx.subst(ring_eq(ctx, mul(b0, c0), mul(c0, b0)), second, (_w, lt(_w, mul(d0, c0))))
    second = ctx.subst(ring_eq(ctx, mul(d0, c0), mul(c0, d0)), second, (_w, lt(mul(c0, b0), _w)))
    ctx.exact(_use(ctx, lt_trans, (mul(a0, b0), mul(c0, b0), mul(c0, d0)), first, second))


@rational.theorem
def sq_lt() -> Prop:
    """0 ≤ x → x < y → x·x < y·y."""
    return ForAll([x, y], le(zero, x) >> (lt(x, y) >> lt(mul(x, x), mul(y, y))))


@rational.proof(sq_lt)
def _prove_sq_lt(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    positive, same = ctx.cases(_use(ctx, le_lt_or_eq, (zero, x0), h1))
    with ctx.focus():
        ctx.exact(_use(ctx, mul_lt_mul, (x0, x0, y0, y0), positive, h2, positive, h2))
    with ctx.focus():
        py = ctx.subst(ctx.symm(same), h2)  # 0 < y
        square = _use(ctx, mul_pos, (y0, y0), py, py)
        moved = ctx.subst(ring_eq(ctx, zero, mul(zero, zero)), square, (_w, lt(_w, mul(y0, y0))))
        ctx.exact(ctx.subst(same, moved, (_w, lt(mul(_w, _w), mul(y0, y0)))))


@rational.theorem
def lt_mul_of_le() -> Prop:
    """q < a·b → 0 < a → b ≤ c → q < a·c."""
    return ForAll(
        [rq, ra, rb, rc],
        lt(rq, mul(ra, rb)) >> (lt(zero, ra) >> (le(rb, rc) >> lt(rq, mul(ra, rc)))),
    )


@rational.proof(lt_mul_of_le)
def _prove_lt_mul_of_le(ctx: ProofContext) -> None:
    q0, a0, b0, c0 = (ctx.intro() for _ in range(4))
    below, pa, bc = ctx.intro(), ctx.intro(), ctx.intro()
    smaller, same = ctx.cases(_use(ctx, le_lt_or_eq, (b0, c0), bc))
    with ctx.focus():
        raised = _use(ctx, mul_lt_mul_pos, (b0, c0, a0), smaller, pa)
        raised = ctx.subst(
            ring_eq(ctx, mul(b0, a0), mul(a0, b0)), raised, (_w, lt(_w, mul(c0, a0)))
        )
        raised = ctx.subst(
            ring_eq(ctx, mul(c0, a0), mul(a0, c0)), raised, (_w, lt(mul(a0, b0), _w))
        )
        ctx.exact(_use(ctx, lt_trans, (q0, mul(a0, b0), mul(a0, c0)), below, raised))
    with ctx.focus():
        ctx.exact(ctx.subst(same, below, (_w, lt(q0, mul(a0, _w)))))


def _between(
    ctx: ProofContext, lo: Term, hi: Term, fact: Fact, name: str
) -> tuple[Term, Fact, Fact]:
    """A fresh r with lo < r < hi (the midpoint, kept opaque so identities stay small)."""
    v = Var(name, Rat)
    found = ctx.have(Exists(v, lt(lo, v) & lt(v, hi)))
    with ctx.focus():
        ctx.exists(mid(lo, hi))
        ctx.exact(
            ctx.and_intro(_use(ctx, mid_gt, (lo, hi), fact), _use(ctx, mid_lt, (lo, hi), fact))
        )
    r0, both = ctx.obtain(found)
    return r0, ctx.and_left(both), ctx.and_right(both)


re_ = Var("e", Rat)


@rational.theorem
def fraction_exists() -> Prop:
    """For 0 < d and 0 < l some 0 < e < 1 has e·(l + d) = d (e = d/(l + d))."""
    return ForAll(
        [rb, rc],
        lt(zero, rb)
        >> (
            lt(zero, rc)
            >> Exists(re_, lt(zero, re_) & (lt(re_, one) & Eq(mul(re_, add(rc, rb)), rb)))
        ),
    )


@rational.proof(fraction_exists)
def _prove_fraction_exists(ctx: ProofContext) -> None:
    d0, l0 = ctx.intro(), ctx.intro()
    d_pos, l_pos = ctx.intro(), ctx.intro()
    big = add(l0, d0)
    big_pos = _use(ctx, add_pos, (l0, d0), l_pos, d_pos)
    inv_big_pos, big_inv = inverse_facts(ctx, big, big_pos)
    value = mul(d0, inv(big))
    ctx.exists(value)
    part = _use(ctx, mul_pos, (l0, inv(big)), l_pos, inv_big_pos)
    below = pos_lt(ctx, value, one, mul(l0, inv(big)), part, [(big_inv, one)])
    scale = linear(ctx, mul(value, big), d0, [(big_inv, d0)])
    pos = _use(ctx, mul_pos, (d0, inv(big)), d_pos, inv_big_pos)
    ctx.exact(ctx.and_intro(pos, ctx.and_intro(below, scale)))


def _fraction(
    ctx: ProofContext, d0: Term, l0: Term, d_pos: Fact, l_pos: Fact
) -> tuple[Term, Fact, Fact, Fact]:
    """(e, 0 < e, e < 1, e·(l + d) = d)."""
    e0, rest = ctx.obtain(_use(ctx, fraction_exists, (d0, l0), d_pos, l_pos))
    pos, rest = ctx.and_left(rest), ctx.and_right(rest)
    return e0, pos, ctx.and_left(rest), ctx.and_right(rest)


@rational.theorem
def sq_open() -> Prop:
    """0 ≤ p → p·p < t → some r > p has r·r < t."""
    return ForAll(
        [ra, rb],
        le(zero, ra) >> (lt(mul(ra, ra), rb) >> Exists(rc, lt(ra, rc) & lt(mul(rc, rc), rb))),
    )


@rational.proof(sq_open)
def _prove_sq_open(ctx: ProofContext) -> None:
    p0, t0 = ctx.intro(), ctx.intro()
    hp, ht = ctx.intro(), ctx.intro()
    d0 = sub(t0, mul(p0, p0))
    d_pos = gap_pos(ctx, mul(p0, p0), t0, ht)
    one_pos = ctx.thm(zero_lt_one)
    two = add(one, one)
    two_pos = _use(ctx, add_pos, (one, one), one_pos, one_pos)
    inner = _use(ctx, add_pos_of_nonneg, (p0, two), hp, two_pos)
    lead = add(p0, add(p0, two))  # 2p + 2
    lead_pos = _use(ctx, add_pos_of_nonneg, (p0, add(p0, two)), hp, inner)
    eps, eps_pos, eps_one, scale = _fraction(ctx, d0, lead, d_pos, lead_pos)
    rest_e = sub(one, eps)
    rest_pos = gap_pos(ctx, eps, one, eps_one)
    tail = add(one, d0)
    tail_pos = _use(ctx, add_pos, (one, d0), one_pos, d_pos)
    factor = add(rest_e, tail)
    factor_pos = _use(ctx, add_pos, (rest_e, tail), rest_pos, tail_pos)
    gap = mul(eps, factor)  # t − (p + ε)² = ε·((1 − ε) + (1 + d))
    gap_fact = _use(ctx, mul_pos, (eps, factor), eps_pos, factor_pos)
    r0 = add(p0, eps)
    below = pos_lt(ctx, mul(r0, r0), t0, gap, gap_fact, [(scale, one)])
    ctx.exists(r0)
    ctx.exact(ctx.and_intro(_use(ctx, lt_add_pos, (p0, eps), eps_pos), below))


@rational.theorem
def mul_approx() -> Prop:
    """For q < a·b with a, b > 0, some positive c < a and d < b still have q < c·d."""
    parts = lt(zero, rc) & (lt(rc, ra) & (lt(zero, rd) & (lt(rd, rb) & lt(rq, mul(rc, rd)))))
    return ForAll(
        [rq, ra, rb],
        lt(zero, ra) >> (lt(zero, rb) >> (lt(rq, mul(ra, rb)) >> Exists([rc, rd], parts))),
    )


def _halve_below(ctx: ProofContext, t: Term, pos: Fact) -> tuple[Fact, Fact]:
    """0 < t/2 and t/2 < t from 0 < t."""
    small = _use(ctx, half_pos, (t,), pos)
    return small, pos_lt(ctx, half(t), t, half(t), small)


def _positive_times(ctx: ProofContext, s: Term, t: Term, ps: Fact, pt: Fact) -> Fact:
    return _use(ctx, mul_pos, (s, t), ps, pt)


@rational.proof(mul_approx)
def _prove_mul_approx(ctx: ProofContext) -> None:
    q0, a0, b0 = ctx.intro(), ctx.intro(), ctx.intro()
    pa, pb, below = ctx.intro(), ctx.intro(), ctx.intro()
    negative, nonneg = ctx.cases(ctx.spec(ctx.thm(lt_or_le), q0, zero))

    def finish(c0: Term, d0: Term, facts: list[Fact]) -> None:
        ctx.exists(c0)
        ctx.exists(d0)
        result = facts[-1]
        for fact in reversed(facts[:-1]):
            result = ctx.and_intro(fact, result)
        ctx.exact(result)

    with ctx.focus():
        c0, pc, ca = _between(ctx, zero, a0, pa, "c")
        d0, pd, db = _between(ctx, zero, b0, pb, "d")
        prod = _positive_times(ctx, c0, d0, pc, pd)
        qcd = _use(ctx, lt_trans, (q0, zero, mul(c0, d0)), negative, prod)
        finish(c0, d0, [pc, ca, pd, db, qcd])
    with ctx.focus():
        ab = mul(a0, b0)
        r0, qr, rab = _between(ctx, q0, ab, below, "r")
        pr = _use(ctx, lt_of_le_of_lt, (zero, q0, r0), nonneg, qr)
        inv_b_pos, b_inv = inverse_facts(ctx, b0, pb)
        s0 = mul(r0, inv(b0))  # r/b < a
        ps = _positive_times(ctx, r0, inv(b0), pr, inv_b_pos)
        pw = _positive_times(ctx, sub(ab, r0), inv(b0), gap_pos(ctx, r0, ab, rab), inv_b_pos)
        sa = pos_lt(ctx, s0, a0, mul(sub(ab, r0), inv(b0)), pw, [(b_inv, a0)])
        c0, sc, ca = _between(ctx, s0, a0, sa, "c")
        pc = _use(ctx, lt_trans, (zero, s0, c0), ps, sc)
        pw = _positive_times(ctx, sub(c0, s0), b0, gap_pos(ctx, s0, c0, sc), pb)
        rcb = pos_lt(ctx, r0, mul(c0, b0), mul(sub(c0, s0), b0), pw, [(b_inv, neg(r0))])
        qcb = _use(ctx, lt_trans, (q0, r0, mul(c0, b0)), qr, rcb)
        inv_c_pos, c_inv = inverse_facts(ctx, c0, pc)
        t0 = mul(q0, inv(c0))  # q/c < b
        inv_c_nonneg = _use(ctx, le_of_lt, (zero, inv(c0)), inv_c_pos)
        nonneg_t = _use(ctx, mul_nonneg, (q0, inv(c0)), nonneg, inv_c_nonneg)
        top = sub(mul(c0, b0), q0)
        pw = _positive_times(ctx, top, inv(c0), gap_pos(ctx, q0, mul(c0, b0), qcb), inv_c_pos)
        tb = pos_lt(ctx, t0, b0, mul(top, inv(c0)), pw, [(c_inv, b0)])
        d0, td, db = _between(ctx, t0, b0, tb, "d")
        pd = _use(ctx, lt_of_le_of_lt, (zero, t0, d0), nonneg_t, td)
        pw = _positive_times(ctx, c0, sub(d0, t0), pc, gap_pos(ctx, t0, d0, td))
        qcd = pos_lt(ctx, q0, mul(c0, d0), mul(c0, sub(d0, t0)), pw, [(c_inv, neg(q0))])
        finish(c0, d0, [pc, ca, pd, db, qcd])


@rational.theorem
def nonneg_split() -> Prop:
    """Every rational number is a difference of two non-negative ones."""
    return ForAll(ra, Exists([rb, rc], le(zero, rb) & (le(zero, rc) & Eq(ra, sub(rb, rc)))))


@rational.proof(nonneg_split)
def _prove_nonneg_split(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    negative, nonneg = ctx.cases(ctx.spec(ctx.thm(lt_or_le), a0, zero))
    refl_zero = ctx.spec(ctx.thm(le_refl), zero)
    with ctx.focus():
        ctx.exists(zero)
        ctx.exists(neg(a0))
        flipped = _use(ctx, neg_lt_neg, (a0, zero), negative)  # −0 < −a
        flipped = ctx.subst(ring_eq(ctx, neg(zero), zero), flipped, (_w, lt(_w, neg(a0))))
        upper = _use(ctx, le_of_lt, (zero, neg(a0)), flipped)
        equal = ring_eq(ctx, a0, sub(zero, neg(a0)))
        ctx.exact(ctx.and_intro(refl_zero, ctx.and_intro(upper, equal)))
    with ctx.focus():
        ctx.exists(a0)
        ctx.exists(zero)
        equal = ring_eq(ctx, a0, sub(a0, zero))
        ctx.exact(ctx.and_intro(nonneg, ctx.and_intro(refl_zero, equal)))


@rational.theorem
def inv_step() -> Prop:
    """0 ≤ q → 0 < u → q·u < a → some b > 0 has q < a·b and b·u < 1 (and a > 0)."""
    found = lt(zero, ra) & (lt(zero, rc) & (lt(rq, mul(ra, rc)) & lt(mul(rc, rb), one)))
    return ForAll(
        [rq, ra, rb],
        le(zero, rq) >> (lt(zero, rb) >> (lt(mul(rq, rb), ra) >> Exists(rc, found))),
    )


@rational.proof(inv_step)
def _prove_inv_step(ctx: ProofContext) -> None:
    q0, a0, u0 = ctx.intro(), ctx.intro(), ctx.intro()
    nonneg, pu, key = ctx.intro(), ctx.intro(), ctx.intro()
    qu = mul(q0, u0)
    qu_nonneg = _use(ctx, mul_nonneg, (q0, u0), nonneg, _use(ctx, le_of_lt, (zero, u0), pu))
    pa = _use(ctx, lt_of_le_of_lt, (zero, qu, a0), qu_nonneg, key)
    inv_a_pos, a_inv = inverse_facts(ctx, a0, pa)
    inv_u_pos, u_inv = inverse_facts(ctx, u0, pu)
    s0 = mul(q0, inv(a0))  # q/a < 1/u
    t0 = inv(u0)
    factor = mul(inv(a0), t0)
    part = _use(
        ctx,
        mul_pos,
        (sub(a0, qu), factor),
        gap_pos(ctx, qu, a0, key),
        _use(ctx, mul_pos, (inv(a0), t0), inv_a_pos, inv_u_pos),
    )
    st = pos_lt(ctx, s0, t0, mul(sub(a0, qu), factor), part, [(a_inv, t0), (u_inv, neg(s0))])
    b0 = mid(s0, t0)
    sb = _use(ctx, mid_gt, (s0, t0), st)
    bt = _use(ctx, mid_lt, (s0, t0), st)
    inv_a_nonneg = _use(ctx, le_of_lt, (zero, inv(a0)), inv_a_pos)
    s_nonneg = _use(ctx, mul_nonneg, (q0, inv(a0)), nonneg, inv_a_nonneg)
    pb = _use(ctx, lt_of_le_of_lt, (zero, s0, b0), s_nonneg, sb)
    part = _use(ctx, mul_pos, (a0, sub(b0, s0)), pa, gap_pos(ctx, s0, b0, sb))
    q_ab = pos_lt(ctx, q0, mul(a0, b0), mul(a0, sub(b0, s0)), part, [(a_inv, neg(q0))])
    part = _use(ctx, mul_pos, (sub(t0, b0), u0), gap_pos(ctx, b0, t0, bt), pu)
    bu = pos_lt(ctx, mul(b0, u0), one, mul(sub(t0, b0), u0), part, [(u_inv, one)])
    ctx.exists(b0)
    ctx.exact(ctx.and_intro(pa, ctx.and_intro(pb, ctx.and_intro(q_ab, bu))))


@rational.theorem
def inv_approx() -> Prop:
    """For 0 ≤ q < 1 and p > 0 there is e > 0 such that whenever p < a + e, some b > 0 has
    q < a·b and b·(a + e) < 1 (and a > 0): the estimate behind 1/x for reals."""
    u = add(ra, re_)
    found = lt(zero, ra) & (lt(zero, rc) & (lt(rq, mul(ra, rc)) & lt(mul(rc, u), one)))
    inner = ForAll(ra, lt(rb, u) >> Exists(rc, found))
    return ForAll(
        [rq, rb],
        le(zero, rq) >> (lt(rq, one) >> (lt(zero, rb) >> Exists(re_, lt(zero, re_) & inner))),
    )


@rational.proof(inv_approx)
def _prove_inv_approx(ctx: ProofContext) -> None:
    q0, p0 = ctx.intro(), ctx.intro()
    nonneg, q_one, pp = ctx.intro(), ctx.intro(), ctx.intro()
    rest_q = sub(one, q0)
    rest_pos = gap_pos(ctx, q0, one, q_one)
    total = mul(p0, rest_q)
    v = Var("e", Rat)
    found = ctx.have(Exists(v, lt(zero, v) & Eq(add(v, v), total)))
    with ctx.focus():
        ctx.exists(half(total))
        positive = _use(ctx, half_pos, (total,), _use(ctx, mul_pos, (p0, rest_q), pp, rest_pos))
        ctx.exact(ctx.and_intro(positive, _use(ctx, half_add_half, (total,))))
    e0, rest = ctx.obtain(found)
    e_pos, halves = ctx.and_left(rest), ctx.and_right(rest)
    ctx.exists(e0)
    ctx.split()
    ctx.exact(e_pos)
    a0 = ctx.intro()
    pu_ = ctx.intro()  # p < a + e
    u0 = add(a0, e0)
    pu = _use(ctx, lt_trans, (zero, p0, u0), pp, pu_)
    room = sub(u0, p0)  # a − q·u = (u − p)(1 − q) + e
    gap = add(mul(room, rest_q), e0)
    gap_fact = _use(
        ctx,
        add_pos,
        (mul(room, rest_q), e0),
        _use(ctx, mul_pos, (room, rest_q), gap_pos(ctx, p0, u0, pu_), rest_pos),
        e_pos,
    )
    key = pos_lt(ctx, mul(q0, u0), a0, gap, gap_fact, [(halves, one)])
    ctx.exact(_use(ctx, inv_step, (q0, a0, u0), nonneg, pu, key))


@rational.theorem
def sq_step() -> Prop:
    """For 0 < e < 1 with e·(2v + 1 + (t − q)) = t − q: every 0 ≤ a < v with t < (a + e)²
    has q < a²."""
    d = sub(rb, rq)
    scale = Eq(mul(re_, add(add(add(rc, rc), one), d)), d)
    b_ = add(ra, re_)
    tail = le(zero, ra) >> (lt(ra, rc) >> (lt(rb, mul(b_, b_)) >> lt(rq, mul(ra, ra))))
    return ForAll(
        [rq, rb, rc, re_, ra],
        lt(rq, rb) >> (lt(zero, re_) >> (lt(re_, one) >> (scale >> tail))),
    )


@rational.proof(sq_step)
def _prove_sq_step(ctx: ProofContext) -> None:
    q0, t0, v0, e0, a0 = (ctx.intro() for _ in range(5))
    qt, e_pos, e_one, scale = (ctx.intro() for _ in range(4))
    _, av, t_bb = ctx.intro(), ctx.intro(), ctx.intro()
    d0 = sub(t0, q0)
    d_pos = gap_pos(ctx, q0, t0, qt)
    b0 = add(a0, e0)
    room = gap_pos(ctx, a0, v0, av)  # 0 < v − a
    rest_e = sub(one, e0)
    rest_pos = gap_pos(ctx, e0, one, e_one)
    inner = add(add(sub(v0, a0), sub(v0, a0)), add(rest_e, d0))
    inner_pos = _use(
        ctx,
        add_pos,
        (add(sub(v0, a0), sub(v0, a0)), add(rest_e, d0)),
        _use(ctx, add_pos, (sub(v0, a0), sub(v0, a0)), room, room),
        _use(ctx, add_pos, (rest_e, d0), rest_pos, d_pos),
    )
    excess = sub(mul(b0, b0), t0)
    gap = add(excess, mul(e0, inner))
    gap_fact = _use(
        ctx,
        add_pos,
        (excess, mul(e0, inner)),
        gap_pos(ctx, t0, mul(b0, b0), t_bb),
        _use(ctx, mul_pos, (e0, inner), e_pos, inner_pos),
    )
    ctx.exact(pos_lt(ctx, q0, mul(a0, a0), gap, gap_fact, [(scale, one)]))


@rational.theorem
def sq_approx() -> Prop:
    """For q < t and v > 0 there is e > 0 such that every 0 ≤ a < v with t < (a + e)² has
    q < a²: the estimate behind √x for reals."""
    b_ = add(ra, re_)
    inner = ForAll(ra, le(zero, ra) >> (lt(ra, rc) >> (lt(rb, mul(b_, b_)) >> lt(rq, mul(ra, ra)))))
    return ForAll([rq, rb, rc], lt(rq, rb) >> (lt(zero, rc) >> Exists(re_, lt(zero, re_) & inner)))


@rational.proof(sq_approx)
def _prove_sq_approx(ctx: ProofContext) -> None:
    q0, t0, v0 = ctx.intro(), ctx.intro(), ctx.intro()
    qt, pv = ctx.intro(), ctx.intro()
    d0 = sub(t0, q0)
    d_pos = gap_pos(ctx, q0, t0, qt)
    lead = add(add(v0, v0), one)  # 2v + 1
    two_v = _use(ctx, add_pos, (v0, v0), pv, pv)
    lead_pos = _use(ctx, add_pos, (add(v0, v0), one), two_v, ctx.thm(zero_lt_one))
    e0, e_pos, e_one, scale = _fraction(ctx, d0, lead, d_pos, lead_pos)
    ctx.exists(e0)
    ctx.split()
    ctx.exact(e_pos)
    a0 = ctx.intro()
    ctx.exact(_use(ctx, sq_step, (q0, t0, v0, e0, a0), qt, e_pos, e_one, scale))


# --- notation (language-spec §23) ------------------------------------------------------


def _int_value(term: Term) -> Fraction | None:
    node = term._node
    if node[0] == "app" and node[1].name == I.neg.name:
        inner = _int_value(node[2][0])
        return None if inner is None else -inner
    return I._constant(term)


def _constant(term: Term) -> Fraction | None:
    """The value of mk(i, n) = i/(n + 1) with i an integer literal and n a numeral."""
    node = term._node
    if node[0] == "app" and node[1].name == mk.name:
        top, index = _int_value(node[2][0]), numeral_value(node[2][1])
        if top is not None and index is not None:
            return top / (index + 1)
    return None


def _binary(value: int) -> Term:
    """A Python int in the notation: a binary numeral of 0 and 1 (`Int(n)` stays unary)."""
    return binary_literal(value, zero, one, add, mul, neg)


register(
    Rat,
    __name__,
    add=add,
    mul=mul,
    neg=neg,
    le=le,
    lt=lt,
    literal=_binary,
    ring=ring_eq,
    view=view_of(add, mul, neg, _constant),
    interpreted={inv.name: "inv"},  # 1/x with 1/0 = 0: inv_zero, mul_inv
)


# --- order laws for linarith (M12f, language-spec §23.4) ---------------------------------------


@rational.theorem
def sub_nonneg() -> Prop:
    return ForAll([x, y], le(x, y) >> le(zero, sub(y, x)))


@rational.proof(sub_nonneg)
def _prove_sub_nonneg(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    m0, rest = ctx.obtain(ctx.intro())
    n0, e = ctx.obtain(rest)  # x + m/(n + 1) = y
    ctx.exists(m0)
    ctx.exists(n0)
    ctx.exact(linear(ctx, add(zero, mk(I.of_nat(m0), n0)), sub(y0, x0), [(e, one)]))


@rational.theorem
def add_nonneg() -> Prop:
    return ForAll([x, y], le(zero, x) >> (le(zero, y) >> le(zero, add(x, y))))


@rational.proof(add_nonneg)
def _prove_add_nonneg(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    hx, hy = ctx.intro(), ctx.intro()
    w = Var("_w", Rat)
    pos_x, zero_x = ctx.cases(_use(ctx, le_lt_or_eq, (zero, x0), hx))
    with ctx.focus():
        pos_y, zero_y = ctx.cases(_use(ctx, le_lt_or_eq, (zero, y0), hy))
        with ctx.focus():
            both = _use(ctx, add_pos, (x0, y0), pos_x, pos_y)
            ctx.exact(_use(ctx, le_of_lt, (zero, add(x0, y0)), both))
        with ctx.focus():
            same = linear(ctx, x0, add(x0, y0), [(zero_y, one)])  # y = 0
            ctx.exact(ctx.subst(same, hx, (w, le(zero, w))))
    with ctx.focus():
        same = linear(ctx, y0, add(x0, y0), [(zero_x, one)])  # x = 0
        ctx.exact(ctx.subst(same, hy, (w, le(zero, w))))


register(
    Rat,
    __name__,
    linarith=LinearLaws(
        zero_lt_one=rule(zero_lt_one),
        lt_irrefl=rule(lt_irrefl),
        le_refl=rule(le_refl),
        le_of_lt=rule(le_of_lt),
        lt_or_le=rule(lt_or_le),
        le_antisymm=rule(le_antisymm),
        sub_pos=rule(sub_pos, iff="left"),
        sub_nonneg=rule(sub_nonneg),
        add_pos=rule(add_pos),
        add_pos_of_nonneg=rule(add_pos_of_nonneg),
        add_nonneg=rule(add_nonneg),
        mul_pos=rule(mul_pos),
        mul_nonneg=rule(mul_nonneg),
        identities=declare_identities(rational, Rat, add, mul, neg, zero, one, ring_eq),
    ),
)


# --- LaTeX display (tooling-spec §5.3) --------------------------------------------------

typeset(Rat, r"\mathbb{Q}")
typeset(inv, r"#1^{-1}")  # div(a, b) is shown as written, a · b⁻¹
