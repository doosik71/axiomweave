"""Linear normal forms with binary coefficients (M12f, language-spec §23.4).

`linarith` proves its final identity T = 0 here rather than with the number system's
`ring_eq`, whose semiring normal form counts a coefficient c as c unit monomials. A linear
form Σ cᵢ·aᵢ + k (atoms aᵢ in a fixed order) is written with binary numerals

    B(0) = 0,   B(1) = 1,   B(n) = (1 + 1)·B(n div 2) + B(n mod 2)   (n ≥ 2),

and every step is an instance of one of a few identities over variables (such as
(2x + 1) + (2y + 1) = 2((x + y) + 1) + 0), declared once in the number library as theorems
`lin_<name>` and proved there with its `ring_eq`. So the proof grows with the number of binary digits, not with the coefficients.
A product of two non-constant terms is an atom.
"""

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from typing import TYPE_CHECKING, Any

from axiomweave.core.expressions import Eq, ForAll, Sort, Term, Var
from axiomweave.language.ring import atom_key

if TYPE_CHECKING:
    from axiomweave.language.proof import Fact, ProofContext


@dataclass(frozen=True)
class Form:
    """Σ coeff·atom + const, atoms sorted by key, no zero coefficients."""

    entries: tuple[tuple[str, int], ...]
    const: int


class _Terms:
    """The term builders shared by the identities and the normalizer."""

    def __init__(
        self,
        sort: Sort,
        add: Callable[[Term, Term], Any],
        mul: Callable[[Term, Term], Any],
        neg: Callable[[Term], Any],
        zero: Term,
        one: Term,
    ) -> None:
        self.sort = sort
        self._add, self._mul, self._neg = add, mul, neg
        self.zero, self.one = zero, one
        self.two = self.add(one, one)

    def add(self, a: Term, b: Term) -> Term:
        return self._add(a, b)  # type: ignore[no-any-return]

    def mul(self, a: Term, b: Term) -> Term:
        return self._mul(a, b)  # type: ignore[no-any-return]

    def neg(self, a: Term) -> Term:
        return self._neg(a)  # type: ignore[no-any-return]

    def nat(self, n: int) -> Term:
        """B(n) for n ≥ 0."""
        if n <= 1:
            return self.zero if n == 0 else self.one
        return self.add(self.mul(self.two, self.nat(n // 2)), self.nat(n % 2))

    def num(self, n: int) -> Term:
        """B(n), or −B(−n) for n < 0."""
        return self.nat(n) if n >= 0 else self.neg(self.nat(-n))


_NAMES = ("x", "y", "z", "u", "v")


def declare_identities(
    theory: Any,
    sort: Sort,
    add: Callable[[Term, Term], Any],
    mul: Callable[[Term, Term], Any],
    neg: Callable[[Term], Any],
    zero: Term,
    one: Term,
    ring: Callable[["ProofContext", Term, Term], "Fact"],
) -> dict[str, Any]:
    """Declare the identities of the normalizer in `theory` as theorems `lin_<name>`, each
    proved by the number system's `ring` (language-spec §23.4). Returns name ↦ handle."""
    terms = _Terms(sort, add, mul, neg, zero, one)
    handles: dict[str, Any] = {}
    for name, (count, build) in _IDENTITIES.items():
        variables = [Var(n, sort) for n in _NAMES[:count]]

        def statement(variables: list[Term] = variables, build: Any = build) -> Any:
            lhs, rhs = build(terms, *variables)
            return ForAll(variables, Eq(lhs, rhs)) if variables else Eq(lhs, rhs)

        handles[name] = _declare(theory, f"lin_{name}", statement, terms, count, build, ring)
    return handles


def _declare(
    theory: Any,
    name: str,
    statement: Callable[..., Any],
    terms: _Terms,
    count: int,
    build: Callable[..., tuple[Term, Term]],
    ring: Callable[["ProofContext", Term, Term], "Fact"],
) -> Any:
    def make() -> Any:
        return statement()

    make.__name__ = name
    make.__doc__ = "An identity of the binary linear normalizer of linarith."
    handle = theory.theorem(make)

    def prove(ctx: "ProofContext") -> None:
        values = [ctx.intro() for _ in range(count)]
        left, right = build(terms, *values)
        ctx.exact(ring(ctx, left, right))

    theory.proof(handle)(prove)
    return handle


class LinearNormalizer(_Terms):
    """Proves t = canon(form(t)) for one proof context and number system."""

    def __init__(
        self,
        ctx: "ProofContext",
        sort: Sort,
        add: Callable[[Term, Term], Any],
        mul: Callable[[Term, Term], Any],
        neg: Callable[[Term], Any],
        zero: Term,
        one: Term,
        ring: Callable[["ProofContext", Term, Term], "Fact"],
        view: Callable[[Term], Any],
        identities: dict[str, Any],
    ) -> None:
        super().__init__(sort, add, mul, neg, zero, one)
        self.ctx = ctx
        self.ring = ring
        self.view = view
        self.identities = identities
        self.atoms: dict[str, Term] = {}
        self._memo: dict[Term, tuple[Form, Fact]] = {}

    def canon(self, form: Form) -> Term:
        result = self.num(form.const)
        for key, c in reversed(form.entries):
            result = self.add(self.mul(self.num(c), self.atoms[key]), result)
        return result

    def _rest(self, form: Form) -> Form:
        return Form(form.entries[1:], form.const)

    def lemma(self, name: str, *terms: Term) -> "Fact":
        """An instance of the library identity `lin_<name>`."""
        fact = self.ctx.thm(self.identities[name])
        return self.ctx.spec(fact, *terms) if terms else fact

    def _hole(self, *terms: Term) -> Term:
        taken = {n for t in terms for n in (t._names or ())}  # free and bound
        i = 0
        while f"_lh{i}" in taken:
            i += 1
        return Var(f"_lh{i}", self.sort)

    def congr(self, fact: "Fact", build: Callable[[Term], Term]) -> "Fact":
        """build(a) = build(b) from a = b."""
        left, right = fact.prop.sides
        if left == right:
            return self.ctx.refl(build(left))  # build(a) = build(a), not the fact a = a
        z = self._hole(left, right, build(self.zero))
        return self.ctx.congr(fact, (z, build(z)))

    def chain(self, *facts: "Fact") -> "Fact":
        result = facts[0]
        for fact in facts[1:]:
            left, right = fact.prop.sides
            if left == right:
                continue
            first, second = result.prop.sides
            result = fact if first == second else self.ctx.trans(result, fact)
        return result

    def refl(self, t: Term) -> "Fact":
        return self.ctx.refl(t)

    # --- natural-number numerals ------------------------------------------------------------

    def add_nat(self, n: int, m: int) -> "Fact":
        """B(n) + B(m) = B(n + m)."""
        if n == 0:
            return self.lemma("zero_add", self.nat(m))
        if m == 0:
            return self.lemma("add_zero", self.nat(n))
        if n == 1 and m == 1:
            return self.lemma("one_one")
        if n == 1:
            q, r = divmod(m, 2)
            if r == 0:
                return self.lemma("one_even", self.nat(q))
            inner = self.add_nat(q, 1)  # B(q) + 1 = B(q + 1)
            step = self.lemma("one_odd", self.nat(q))
            return self.chain(
                step, self.congr(inner, lambda z: self.add(self.mul(self.two, z), self.zero))
            )
        if m == 1:
            swap = self.lemma("comm", self.nat(n), self.one)
            return self.chain(swap, self.add_nat(1, n))
        (q1, r1), (q2, r2) = divmod(n, 2), divmod(m, 2)
        x, y = self.nat(q1), self.nat(q2)
        inner = self.add_nat(q1, q2)  # x + y = B(q1 + q2)
        if r1 and r2:
            step = self.lemma("pair_11", x, y)  # … = 2((x + y) + 1) + 0
            carry = self.chain(
                self.congr(inner, lambda z: self.add(z, self.one)), self.add_nat(q1 + q2, 1)
            )
            return self.chain(
                step, self.congr(carry, lambda z: self.add(self.mul(self.two, z), self.zero))
            )
        name = {(0, 0): "pair_00", (0, 1): "pair_01", (1, 0): "pair_10"}[(r1, r2)]
        step = self.lemma(name, x, y)  # … = 2(x + y) + B(r1 + r2)
        tail = self.nat(r1 + r2)
        return self.chain(step, self.congr(inner, lambda z: self.add(self.mul(self.two, z), tail)))

    def mul_nat(self, n: int, m: int) -> "Fact":
        """B(n)·B(m) = B(n·m)."""
        if n == 0:
            return self.lemma("zero_mul", self.nat(m))
        if m == 0:
            return self.lemma("mul_zero", self.nat(n))
        if n == 1:
            return self.lemma("one_mul", self.nat(m))
        if m == 1:
            return self.lemma("mul_one", self.nat(n))
        q, r = divmod(n, 2)
        x, y = self.nat(q), self.nat(m)
        inner = self.mul_nat(q, m)  # x·y = B(q·m)
        doubled = self.congr(inner, lambda z: self.add(self.mul(self.two, z), self.zero))
        if r == 0:  # (2x + 0)·y = 2(x·y) + 0 = B(2qm)
            return self.chain(self.lemma("mul_even", x, y), doubled)
        step = self.lemma("mul_odd", x, y)  # (2x + 1)·y = (2(x·y) + 0) + y
        rewritten = self.congr(doubled, lambda z: self.add(z, y))
        return self.chain(step, rewritten, self.add_nat(2 * q * m, m))

    # --- signed numerals --------------------------------------------------------------------

    def add_num(self, a: int, b: int) -> "Fact":
        """num(a) + num(b) = num(a + b)."""
        if a == 0:
            return self.lemma("zero_add", self.num(b))
        if b == 0:
            return self.lemma("add_zero", self.num(a))
        if a > 0 and b > 0:
            return self.add_nat(a, b)
        if a < 0 and b < 0:
            step = self.lemma("neg_add_neg", self.nat(-a), self.nat(-b))  # = −(B(−a) + B(−b))
            return self.chain(step, self.congr(self.add_nat(-a, -b), self.neg))
        if a < 0:  # b > 0
            swap = self.lemma("comm", self.num(a), self.num(b))
            return self.chain(swap, self.add_num(b, a))
        m = -b  # a > 0 > b: B(a) + −B(m)
        if a >= m:  # B(a) = B(a − m) + B(m)
            split = self.ctx.symm(self.add_nat(a - m, m))
            moved = self.congr(split, lambda z: self.add(z, self.neg(self.nat(m))))
            return self.chain(moved, self.lemma("add_sub_cancel", self.nat(a - m), self.nat(m)))
        split = self.ctx.symm(self.add_nat(a, m - a))  # B(m) = B(a) + B(m − a)
        moved = self.congr(split, lambda z: self.add(self.nat(a), self.neg(z)))
        return self.chain(moved, self.lemma("add_neg_add", self.nat(a), self.nat(m - a)))

    def neg_num(self, a: int) -> "Fact":
        """−num(a) = num(−a)."""
        if a == 0:
            return self.lemma("neg_zero")
        if a > 0:
            return self.refl(self.neg(self.nat(a)))
        return self.lemma("neg_neg", self.nat(-a))

    def mul_num(self, a: int, b: int) -> "Fact":
        """num(a)·num(b) = num(a·b)."""
        if a == 0:
            return self.lemma("zero_mul", self.num(b))
        if b == 0:
            return self.lemma("mul_zero", self.num(a))
        if a > 0 and b > 0:
            return self.mul_nat(a, b)
        x, y = self.nat(abs(a)), self.nat(abs(b))
        inner = self.mul_nat(abs(a), abs(b))
        if a < 0 and b < 0:
            return self.chain(self.lemma("neg_mul_neg", x, y), inner)
        name = "neg_mul" if a < 0 else "mul_neg"
        return self.chain(self.lemma(name, x, y), self.congr(inner, self.neg))

    # --- linear forms -------------------------------------------------------------------------

    def merge(self, f: Form, g: Form) -> tuple[Form, "Fact"]:
        """canon(f) + canon(g) = canon(f + g)."""
        if not f.entries and not g.entries:
            return Form((), f.const + g.const), self.add_num(f.const, g.const)
        if not f.entries:  # K + (e + R) = e + (K + R)
            (key, c), rest = g.entries[0], self._rest(g)
            e = self.mul(self.num(c), self.atoms[key])
            step = self.lemma("swap", self.canon(f), e, self.canon(rest))
            form, inner = self.merge(f, rest)
            return Form(((key, c), *form.entries), form.const), self.chain(
                step, self.congr(inner, lambda z: self.add(e, z))
            )
        if not g.entries:
            return self._first_left(f, g)
        (k1, c1), (k2, c2) = f.entries[0], g.entries[0]
        if k1 < k2:
            return self._first_left(f, g)
        if k2 < k1:
            e = self.mul(self.num(c2), self.atoms[k2])
            rest = self._rest(g)
            step = self.lemma("swap", self.canon(f), e, self.canon(rest))
            form, inner = self.merge(f, rest)
            return Form(((k2, c2), *form.entries), form.const), self.chain(
                step, self.congr(inner, lambda z: self.add(e, z))
            )
        atom = self.atoms[k1]
        r1, r2 = self._rest(f), self._rest(g)
        step = self.lemma(
            "collect", self.num(c1), self.num(c2), atom, self.canon(r1), self.canon(r2)
        )  # = (c1 + c2)·a + (R1 + R2)
        coeff = self.add_num(c1, c2)
        form, inner = self.merge(r1, r2)
        tail = self.canon(form)
        joined = self.chain(
            step,
            self.congr(
                coeff,
                lambda z: self.add(self.mul(z, atom), self.add(self.canon(r1), self.canon(r2))),
            ),
            self.congr(inner, lambda z: self.add(self.mul(self.num(c1 + c2), atom), z)),
        )
        if c1 + c2 == 0:  # 0·a + R = R
            return form, self.chain(joined, self.lemma("drop", atom, tail))
        return Form(((k1, c1 + c2), *form.entries), form.const), joined

    def _first_left(self, f: Form, g: Form) -> tuple[Form, "Fact"]:
        """(e + R) + G = e + (R + G), then merge R with G."""
        (key, c), rest = f.entries[0], self._rest(f)
        e = self.mul(self.num(c), self.atoms[key])
        step = self.lemma("assoc", e, self.canon(rest), self.canon(g))
        form, inner = self.merge(rest, g)
        return Form(((key, c), *form.entries), form.const), self.chain(
            step, self.congr(inner, lambda z: self.add(e, z))
        )

    def negate(self, f: Form) -> tuple[Form, "Fact"]:
        """−canon(f) = canon(−f)."""
        if not f.entries:
            return Form((), -f.const), self.neg_num(f.const)
        (key, c), rest = f.entries[0], self._rest(f)
        atom = self.atoms[key]
        step = self.lemma("neg_entry", self.num(c), atom, self.canon(rest))
        form, inner = self.negate(rest)
        result = self.chain(
            step,
            self.congr(
                self.neg_num(c), lambda z: self.add(self.mul(z, atom), self.neg(self.canon(rest)))
            ),
            self.congr(inner, lambda z: self.add(self.mul(self.num(-c), atom), z)),
        )
        return Form(((key, -c), *form.entries), form.const), result

    def scale(self, k: int, f: Form) -> tuple[Form, "Fact"]:
        """num(k)·canon(f) = canon(k·f)."""
        if k == 0:
            return Form((), 0), self.lemma("zero_mul", self.canon(f))
        if not f.entries:
            return Form((), k * f.const), self.mul_num(k, f.const)
        (key, c), rest = f.entries[0], self._rest(f)
        atom = self.atoms[key]
        step = self.lemma("scale_entry", self.num(k), self.num(c), atom, self.canon(rest))
        form, inner = self.scale(k, rest)
        result = self.chain(
            step,
            self.congr(
                self.mul_num(k, c),
                lambda z: self.add(self.mul(z, atom), self.mul(self.num(k), self.canon(rest))),
            ),
            self.congr(inner, lambda z: self.add(self.mul(self.num(k * c), atom), z)),
        )
        return Form(((key, k * c), *form.entries), form.const), result

    def atom(self, t: Term) -> tuple[Form, "Fact"]:
        key = atom_key(t)
        self.atoms.setdefault(key, t)
        return Form(((key, 1),), 0), self.lemma("atom", t)

    def normalize(self, t: Term) -> tuple[Form, "Fact"]:
        """(form, t = canon(form)); a repeated subterm is normalized once."""
        cached = self._memo.get(t)
        if cached is None:
            cached = self._normalize(t)
            self._memo[t] = cached
        return cached

    def _normalize(self, t: Term) -> tuple[Form, "Fact"]:
        parts = self.view(t)
        if parts is None:
            return self.atom(t)
        kind, args = parts
        if kind == "const":
            value = Fraction(args[0])
            if value.denominator != 1:  # a rational literal p/q is an atom (see linarith)
                return self.atom(t)
            n = int(value)
            target = self.num(n)
            fact = self.refl(t) if t == target else self.ring(self.ctx, t, target)
            return Form((), n), fact
        if kind == "neg":
            form, fact = self.normalize(args[0])
            result, flipped = self.negate(form)
            return result, self.chain(self.congr(fact, self.neg), flipped)
        f1, e1 = self.normalize(args[0])
        f2, e2 = self.normalize(args[1])
        if kind == "add":
            both = self.chain(
                self.congr(e1, lambda z: self.add(z, args[1])),
                self.congr(e2, lambda z: self.add(self.canon(f1), z)),
            )
            form, merged = self.merge(f1, f2)
            return form, self.chain(both, merged)
        both = self.chain(
            self.congr(e1, lambda z: self.mul(z, args[1])),
            self.congr(e2, lambda z: self.mul(self.canon(f1), z)),
        )
        if not f1.entries:
            form, scaled = self.scale(f1.const, f2)
            return form, self.chain(both, scaled)
        if not f2.entries:
            swap = self.lemma("mul_comm", self.canon(f1), self.canon(f2))
            form, scaled = self.scale(f2.const, f1)
            return form, self.chain(both, swap, scaled)
        return self.atom(t)  # a product of non-constants


def _id(
    count: int, build: Callable[..., tuple[Term, Term]]
) -> tuple[int, Callable[..., tuple[Term, Term]]]:
    return count, build


def _pair(r1: int, r2: int) -> Callable[..., tuple[Term, Term]]:
    def build(n: LinearNormalizer, x: Term, y: Term) -> tuple[Term, Term]:
        left = n.add(n.add(n.mul(n.two, x), n.nat(r1)), n.add(n.mul(n.two, y), n.nat(r2)))
        return left, n.add(n.mul(n.two, n.add(x, y)), n.nat(r1 + r2))

    return build


_IDENTITIES: dict[str, tuple[int, Callable[..., tuple[Term, Term]]]] = {
    "zero_add": _id(1, lambda n, x: (n.add(n.zero, x), x)),
    "add_zero": _id(1, lambda n, x: (n.add(x, n.zero), x)),
    "comm": _id(2, lambda n, x, y: (n.add(x, y), n.add(y, x))),
    "one_one": _id(0, lambda n: (n.add(n.one, n.one), n.nat(2))),
    "one_even": _id(
        1,
        lambda n, x: (
            n.add(n.one, n.add(n.mul(n.two, x), n.zero)),
            n.add(n.mul(n.two, x), n.one),
        ),
    ),
    "one_odd": _id(
        1,
        lambda n, x: (
            n.add(n.one, n.add(n.mul(n.two, x), n.one)),
            n.add(n.mul(n.two, n.add(x, n.one)), n.zero),
        ),
    ),
    "pair_00": _id(2, _pair(0, 0)),
    "pair_01": _id(2, _pair(0, 1)),
    "pair_10": _id(2, _pair(1, 0)),
    "pair_11": _id(
        2,
        lambda n, x, y: (
            n.add(n.add(n.mul(n.two, x), n.one), n.add(n.mul(n.two, y), n.one)),
            n.add(n.mul(n.two, n.add(n.add(x, y), n.one)), n.zero),
        ),
    ),
    "zero_mul": _id(1, lambda n, x: (n.mul(n.zero, x), n.zero)),
    "mul_zero": _id(1, lambda n, x: (n.mul(x, n.zero), n.zero)),
    "one_mul": _id(1, lambda n, x: (n.mul(n.one, x), x)),
    "mul_one": _id(1, lambda n, x: (n.mul(x, n.one), x)),
    "mul_even": _id(
        2,
        lambda n, x, y: (
            n.mul(n.add(n.mul(n.two, x), n.zero), y),
            n.add(n.mul(n.two, n.mul(x, y)), n.zero),
        ),
    ),
    "mul_odd": _id(
        2,
        lambda n, x, y: (
            n.mul(n.add(n.mul(n.two, x), n.one), y),
            n.add(n.add(n.mul(n.two, n.mul(x, y)), n.zero), y),
        ),
    ),
    "neg_add_neg": _id(2, lambda n, x, y: (n.add(n.neg(x), n.neg(y)), n.neg(n.add(x, y)))),
    "add_sub_cancel": _id(2, lambda n, x, y: (n.add(n.add(x, y), n.neg(y)), x)),
    "add_neg_add": _id(2, lambda n, x, y: (n.add(x, n.neg(n.add(x, y))), n.neg(y))),
    "neg_zero": _id(0, lambda n: (n.neg(n.zero), n.zero)),
    "neg_neg": _id(1, lambda n, x: (n.neg(n.neg(x)), x)),
    "neg_mul_neg": _id(2, lambda n, x, y: (n.mul(n.neg(x), n.neg(y)), n.mul(x, y))),
    "neg_mul": _id(2, lambda n, x, y: (n.mul(n.neg(x), y), n.neg(n.mul(x, y)))),
    "mul_neg": _id(2, lambda n, x, y: (n.mul(x, n.neg(y)), n.neg(n.mul(x, y)))),
    "swap": _id(3, lambda n, x, y, z: (n.add(x, n.add(y, z)), n.add(y, n.add(x, z)))),
    "assoc": _id(3, lambda n, x, y, z: (n.add(n.add(x, y), z), n.add(x, n.add(y, z)))),
    "collect": _id(
        5,
        lambda n, c, d, a, u, v: (
            n.add(n.add(n.mul(c, a), u), n.add(n.mul(d, a), v)),
            n.add(n.mul(n.add(c, d), a), n.add(u, v)),
        ),
    ),
    "drop": _id(2, lambda n, a, u: (n.add(n.mul(n.zero, a), u), u)),
    "neg_entry": _id(
        3,
        lambda n, c, a, u: (
            n.neg(n.add(n.mul(c, a), u)),
            n.add(n.mul(n.neg(c), a), n.neg(u)),
        ),
    ),
    "scale_entry": _id(
        4,
        lambda n, k, c, a, u: (
            n.mul(k, n.add(n.mul(c, a), u)),
            n.add(n.mul(n.mul(k, c), a), n.mul(k, u)),
        ),
    ),
    "mul_comm": _id(2, lambda n, x, y: (n.mul(x, y), n.mul(y, x))),
    "atom": _id(1, lambda n, x: (x, n.add(n.mul(n.one, x), n.zero))),
}
