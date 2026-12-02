"""Linear arithmetic `ctx.linarith` (M12f, language-spec §23.4).

The goal (s < t, s ≤ t, s = t or ⊥) and the hypotheses (comparisons and equations of one
number sort) are read as linear forms over atoms: every maximal non-linear subterm, such as a
product of variables or an inverse, is an atom. Exact Fourier–Motzkin elimination over the
rationals finds non-negative coefficients (a Farkas certificate) for which the hypotheses,
together with 0 < 1 and the negated goal, add up to 0 < 0. The proof is rebuilt from the
number system's verified order laws: each hypothesis becomes 0 < b − a or 0 ≤ b − a, integer
multiples are sums by doubling, and the library's `ring_eq` proves that the total is 0.
No external tool is used, and an elimination that fails to close is a `TacticError`.
"""

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from math import lcm
from typing import TYPE_CHECKING, Any

from axiomweave.core.expressions import Falsehood, Prop, Sort, Term, Var
from axiomweave.errors import TacticError
from axiomweave.language.linform import Form, LinearNormalizer, _Terms
from axiomweave.language.ring import atom_key

if TYPE_CHECKING:
    from axiomweave.language.proof import Fact, ProofContext

#: A law of the number system: (ctx, terms, facts) ↦ fact.
Rule = Callable[["ProofContext", Sequence[Term], Sequence["Fact"]], "Fact"]

#: Bounds that keep the elimination small (language-spec §23.4).
MAX_CONSTRAINTS = 400
MAX_HYPOTHESES = 40


def rule(handle: Any, iff: str | None = None) -> Rule:
    """A Rule from a theorem ∀x̄. A₁ → … → B (or the → half of ∀x̄. A ↔ B, iff="left")."""

    def apply(ctx: "ProofContext", terms: Sequence[Term], facts: Sequence["Fact"]) -> "Fact":
        fact = ctx.spec(ctx.thm(handle), *terms) if terms else ctx.thm(handle)
        if iff == "left":
            fact = ctx.and_left(fact)
        for arg in facts:
            fact = ctx.mp(fact, arg)
        return fact

    return apply


@dataclass(frozen=True)
class LinearLaws:
    """The order laws `linarith` rebuilds proofs from (terms in brackets, facts after)."""

    zero_lt_one: Rule  # [] → 0 < 1
    lt_irrefl: Rule  # [a] → ¬(a < a)
    le_refl: Rule  # [a] → a ≤ a
    le_of_lt: Rule  # [a, b] a < b → a ≤ b
    lt_or_le: Rule  # [a, b] → a < b ∨ b ≤ a
    le_antisymm: Rule  # [a, b] a ≤ b, b ≤ a → a = b
    sub_pos: Rule  # [a, b] a < b → 0 < b − a
    sub_nonneg: Rule  # [a, b] a ≤ b → 0 ≤ b − a
    add_pos: Rule  # [a, b] 0 < a, 0 < b → 0 < a + b
    add_pos_of_nonneg: Rule  # [a, b] 0 ≤ a, 0 < b → 0 < a + b
    add_nonneg: Rule  # [a, b] 0 ≤ a, 0 ≤ b → 0 ≤ a + b
    mul_pos: Rule  # [a, b] 0 < a, 0 < b → 0 < a·b
    mul_nonneg: Rule  # [a, b] 0 ≤ a, 0 ≤ b → 0 ≤ a·b
    identities: dict[str, Any]  # name ↦ theorem lin_<name> (linform.declare_identities)


@dataclass(frozen=True)
class _Ops:
    """The parts of a number system that linarith needs, all present."""

    sort: Sort
    add: Callable[[Term, Term], Any]
    mul: Callable[[Term, Term], Any]
    neg: Callable[[Term], Any]
    le: Callable[[Term, Term], Any]
    lt: Callable[[Term, Term], Any]
    literal: Callable[[int], Term]
    ring: Callable[["ProofContext", Term, Term], "Fact"]
    view: Callable[[Term], Any]
    laws: LinearLaws


def _systems() -> list[_Ops]:
    from axiomweave.language.notation import _SYSTEMS

    result = []
    for s in _SYSTEMS.values():
        parts = (s.add, s.mul, s.neg, s.le, s.lt, s.literal, s.ring, s.view, s.linarith)
        if all(p is not None for p in parts):
            result.append(_Ops(s.sort, *parts))  # type: ignore[arg-type]
    return result


# --- reading comparisons -------------------------------------------------------------------


def _sides(ops: _Ops, kind: str, prop: Prop) -> tuple[Term, Term] | None:
    """(a, b) if prop is a < b (kind "lt") or a ≤ b ("le") of the system, else None."""
    from axiomweave.language.proof import _match_prop

    relation = ops.lt if kind == "lt" else ops.le
    a, b = Var("_lin_a", ops.sort), Var("_lin_b", ops.sort)
    solution: dict[Any, Term] = {}
    if not _match_prop(relation(a, b), prop, {a.key, b.key}, {}, solution):
        return None
    if a.key not in solution or b.key not in solution:
        return None
    left, right = solution[a.key], solution[b.key]
    return (left, right) if relation(left, right) == prop else None


def _comparison(ops: _Ops, prop: Prop) -> tuple[str, Term, Term] | None:
    """("lt" | "le" | "eq", a, b) for a comparison of the system's sort."""
    if prop.tag == "eq":
        left, right = prop.sides
        return ("eq", left, right) if left.sort == ops.sort else None
    for kind in ("lt", "le"):
        sides = _sides(ops, kind, prop)
        if sides is not None:
            return kind, sides[0], sides[1]
    return None


# --- linear forms ------------------------------------------------------------------------------

Monomial = tuple[str, ...]
Linear = dict[Monomial, Fraction]  # () is the constant


def _poly(term: Term, view: Callable[[Term], Any], atoms: dict[str, Term]) -> Linear:
    parts = view(term)
    if parts is not None:
        kind, args = parts
        if kind == "const":
            value = Fraction(args[0])
            return {(): value} if value else {}
        if kind == "add":
            return _plus(_poly(args[0], view, atoms), _poly(args[1], view, atoms))
        if kind == "neg":
            return {m: -c for m, c in _poly(args[0], view, atoms).items()}
        if kind == "mul":  # a product of non-constants is an atom, as in linform
            left, right = _poly(args[0], view, atoms), _poly(args[1], view, atoms)
            if set(left) <= {()} or set(right) <= {()}:
                return _times(left, right)
    key = atom_key(term)
    atoms.setdefault(key, term)
    return {(key,): Fraction(1)}


def _plus(p: Linear, q: Linear) -> Linear:
    result = dict(p)
    for m, c in q.items():
        value = result.get(m, Fraction(0)) + c
        if value:
            result[m] = value
        else:
            result.pop(m, None)
    return result


def _times(p: Linear, q: Linear) -> Linear:
    result: Linear = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            result = _plus(result, {tuple(sorted(m1 + m2)): c1 * c2})
    return result


# --- Fourier–Motzkin with certificates -----------------------------------------------------------


@dataclass(frozen=True)
class _Row:
    """Σ coeffs·v + const > 0 (strict) or ≥ 0, as Σ origin[i]·(hypothesis i)."""

    coeffs: tuple[tuple[Monomial, Fraction], ...]
    const: Fraction
    strict: bool
    origin: tuple[tuple[int, Fraction], ...]


def _row(form: Linear, strict: bool, index: int) -> _Row:
    const = form.get((), Fraction(0))
    coeffs = tuple(sorted((m, c) for m, c in form.items() if m))
    return _Row(coeffs, const, strict, ((index, Fraction(1)),))


def _combine(p: _Row, a: Fraction, q: _Row, b: Fraction) -> _Row:
    coeffs: dict[Monomial, Fraction] = {}
    for m, c in p.coeffs:
        coeffs[m] = coeffs.get(m, Fraction(0)) + a * c
    for m, c in q.coeffs:
        coeffs[m] = coeffs.get(m, Fraction(0)) + b * c
    origin: dict[int, Fraction] = {}
    for i, c in p.origin:
        origin[i] = origin.get(i, Fraction(0)) + a * c
    for i, c in q.origin:
        origin[i] = origin.get(i, Fraction(0)) + b * c
    return _Row(
        tuple(sorted((m, c) for m, c in coeffs.items() if c)),
        a * p.const + b * q.const,
        p.strict or q.strict,
        tuple(sorted((i, c) for i, c in origin.items() if c)),
    )


def _contradiction(row: _Row) -> bool:
    return not row.coeffs and (row.const < 0 or (row.const == 0 and row.strict))


def _trivial(row: _Row) -> bool:
    return not row.coeffs and not _contradiction(row)


def _cost(rows: list[_Row], v: Monomial) -> int:
    """How many rows eliminating v adds (Fourier–Motzkin's usual heuristic)."""
    pos = sum(1 for r in rows if dict(r.coeffs).get(v, 0) > 0)
    neg = sum(1 for r in rows if dict(r.coeffs).get(v, 0) < 0)
    return pos * neg - pos - neg


def eliminate(rows: list[_Row]) -> _Row | None:
    """A contradictory row (0 > c, or 0 ≥ 0 strictly) combined from `rows`, or None."""
    current = [r for r in rows if not _trivial(r)]
    while True:
        for row in current:
            if _contradiction(row):
                return row
        variables = sorted({m for r in current for m, _ in r.coeffs})
        if not variables:
            return None
        v = min(variables, key=lambda m: _cost(current, m))
        keep: list[tuple[_Row, Fraction]] = []
        pos: list[tuple[_Row, Fraction]] = []
        neg: list[tuple[_Row, Fraction]] = []
        for r in current:
            c = dict(r.coeffs).get(v, Fraction(0))
            (pos if c > 0 else neg if c < 0 else keep).append((r, c))
        new = [r for r, _ in keep]
        seen = {(r.coeffs, r.const, r.strict) for r in new}
        for p, cp in pos:
            for q, cq in neg:
                row = _combine(p, -cq, q, cp)
                key = (row.coeffs, row.const, row.strict)
                if _trivial(row) or key in seen:
                    continue
                seen.add(key)
                new.append(row)
        if len(new) > MAX_CONSTRAINTS:
            raise TacticError(
                f"linarith: the elimination needs more than {MAX_CONSTRAINTS} constraints"
            )
        current = new


# --- the tactic ----------------------------------------------------------------------------------


@dataclass
class _Hyp:
    kind: str  # "lt" | "le"
    low: Term
    high: Term
    fact: "Fact"  # low < high or low ≤ high


def linarith(ctx: "ProofContext", using: Sequence["Fact"]) -> None:
    from axiomweave.language.proof import Fact, _hyp

    goal = ctx._current()
    target = goal.target
    facts = []
    for fact in using:
        fact = ctx._fact(fact)
        ctx._in_scope(fact, goal)
        facts.append(fact)
    context = [Fact(prop, _hyp(name), goal.names) for name, prop in goal.context]
    systems = _systems()
    if target == Falsehood:
        for ops in systems:
            try:
                proof = _refute(ctx, ops, [*context, *facts], [])
            except TacticError:
                continue
            ctx.exact(proof)
            return
        raise TacticError("linarith: no linear combination of the hypotheses is contradictory")
    for ops in systems:
        parsed = _comparison(ops, target)
        if parsed is not None:
            _prove(ctx, ops, parsed, [*context, *facts])
            return
    raise TacticError(
        "linarith needs a goal a < b, a ≤ b, a = b or ⊥ of a number sort with order laws "
        f"(Int, Rat, Real), got {target}"
    )


def _prove(
    ctx: "ProofContext", ops: _Ops, parsed: tuple[str, Term, Term], facts: list["Fact"]
) -> None:
    laws = ops.laws
    kind, a, b = parsed
    if kind == "eq":
        below = ctx.have(ops.le(a, b))
        with ctx.focus():
            _prove(ctx, ops, ("le", a, b), facts)
        above = ctx.have(ops.le(b, a))
        with ctx.focus():
            _prove(ctx, ops, ("le", b, a), facts)
        ctx.exact(laws.le_antisymm(ctx, (a, b), (below, above)))
        return
    if kind == "lt":  # a < b, or else b ≤ a is refuted
        done, negated = ctx.cases(laws.lt_or_le(ctx, (a, b), ()))
        with ctx.focus():
            ctx.exact(done)
        with ctx.focus():
            ctx.exfalso()
            ctx.exact(_refute(ctx, ops, facts, [negated]))
        return
    negated, done = ctx.cases(laws.lt_or_le(ctx, (b, a), ()))  # b < a is refuted, or a ≤ b
    with ctx.focus():
        ctx.exfalso()
        ctx.exact(_refute(ctx, ops, facts, [negated]))
    with ctx.focus():
        ctx.exact(done)


def _fresh(sort: Sort, *terms: Term) -> Term:
    taken = {n for t in terms for n in (t._names or ())}  # free and bound
    name = "_lin_w"
    while name in taken:
        name += "_"
    return Var(name, sort)


def _hypotheses(ctx: "ProofContext", ops: _Ops, facts: Sequence["Fact"]) -> list[_Hyp]:
    result: list[_Hyp] = []
    for fact in facts:
        parsed = _comparison(ops, fact.prop)
        if parsed is None:
            continue
        kind, a, b = parsed
        if kind == "eq":
            refl = ops.laws.le_refl(ctx, (a,), ())
            w = _fresh(ops.sort, a, b)
            up = ctx.subst(fact, refl, (w, ops.le(a, w)))  # a ≤ b
            down = ctx.subst(fact, refl, (w, ops.le(w, a)))  # b ≤ a
            result.append(_Hyp("le", a, b, up))
            result.append(_Hyp("le", b, a, down))
        else:
            result.append(_Hyp(kind, a, b, fact))
    return result


def _refute(
    ctx: "ProofContext", ops: _Ops, facts: Sequence["Fact"], extra: Sequence["Fact"]
) -> "Fact":
    """A proof of ⊥ from the comparisons among facts and extra."""
    laws = ops.laws
    hyps = _hypotheses(ctx, ops, [*extra, *facts])
    if len(hyps) > MAX_HYPOTHESES:
        raise TacticError(f"linarith: more than {MAX_HYPOTHESES} hypotheses")
    zero, one = ops.literal(0), ops.literal(1)
    atoms: dict[str, Term] = {}
    rows = [_row({(): Fraction(1)}, True, 0)]  # 0 < 1
    gaps: list[Term] = [one]
    for i, h in enumerate(hyps, start=1):
        gap = ops.add(h.high, ops.neg(h.low))
        gaps.append(gap)
        rows.append(_row(_poly(gap, ops.view, atoms), h.kind == "lt", i))
    found = eliminate(rows)
    if found is None:
        raise TacticError("linarith: no linear combination of the hypotheses proves the goal")
    weights = dict(found.origin)
    if found.const < 0:
        weights[0] = weights.get(0, Fraction(0)) - found.const
    scale = lcm(*(w.denominator for w in weights.values()))
    total: tuple[Term, Fact, bool] | None = None
    numerals = _Numerals(ctx, ops, zero, one)
    for i, w in sorted(weights.items()):
        count = int(w * scale)
        if count <= 0:
            continue
        if i == 0:
            part = (one, laws.zero_lt_one(ctx, (), ()), True)
        else:
            h = hyps[i - 1]
            rule_ = laws.sub_pos if h.kind == "lt" else laws.sub_nonneg
            part = (gaps[i], rule_(ctx, (h.low, h.high), (h.fact,)), h.kind == "lt")
        part = _multiple(ctx, ops, numerals, part, count)
        total = part if total is None else _sum(ctx, ops, total, part)
    assert total is not None and total[2]
    term, positive, _ = total
    fractions: dict[Term, Fraction] = {}
    for gap in gaps:
        _fractions(gap, ops.view, fractions)
    if fractions:  # a rational literal such as 1/2: the number system's ring_eq
        vanishes = ops.ring(ctx, term, zero)
    else:
        vanishes = _vanishes(ctx, ops, term, zero, one)
    hole = _fresh(ops.sort, term)
    at_zero = ctx.subst(vanishes, positive, (hole, ops.lt(zero, hole)))
    return ctx.mp(laws.lt_irrefl(ctx, (zero,), ()), at_zero)


def _fractions(term: Term, view: Callable[[Term], Any], found: dict[Term, Fraction]) -> None:
    parts = view(term)
    if parts is None:
        return
    kind, args = parts
    if kind == "const":
        value = Fraction(args[0])
        if value.denominator != 1:
            found[term] = value
        return
    for arg in args:
        _fractions(arg, view, found)


def _vanishes(ctx: "ProofContext", ops: _Ops, term: Term, zero: Term, one: Term) -> "Fact":
    """term = 0 by the binary linear normalizer (integer constants only)."""
    normalizer = LinearNormalizer(
        ctx, ops.sort, ops.add, ops.mul, ops.neg, zero, one, ops.ring, ops.view, ops.laws.identities
    )
    form, fact = normalizer.normalize(term)
    if form != Form((), 0):
        raise TacticError(f"linarith: the combination does not vanish (possible defect): {form}")
    return fact


def _sum(
    ctx: "ProofContext",
    ops: _Ops,
    first: tuple[Term, "Fact", bool],
    second: tuple[Term, "Fact", bool],
) -> tuple[Term, "Fact", bool]:
    """0 < s + t (or ≤) from facts about s and t."""
    laws = ops.laws
    (s, fs, ss), (t, ft, st) = first, second
    if ss and st:
        return ops.add(s, t), laws.add_pos(ctx, (s, t), (fs, ft)), True
    if st:  # 0 ≤ s, 0 < t
        return ops.add(s, t), laws.add_pos_of_nonneg(ctx, (s, t), (fs, ft)), True
    if ss:  # 0 < s, 0 ≤ t
        return ops.add(t, s), laws.add_pos_of_nonneg(ctx, (t, s), (ft, fs)), True
    return ops.add(s, t), laws.add_nonneg(ctx, (s, t), (fs, ft)), False


def _multiple(
    ctx: "ProofContext",
    ops: _Ops,
    numerals: "_Numerals",
    part: tuple[Term, "Fact", bool],
    count: int,
) -> tuple[Term, "Fact", bool]:
    """B(count)·g with its fact 0 < … (or 0 ≤ …): the term grows with the digits of count."""
    if count == 1:
        return part
    g, fact, strict = part
    laws = ops.laws
    coeff = numerals.nat(count)
    positive = numerals.positive(count)
    if strict:
        return ops.mul(coeff, g), laws.mul_pos(ctx, (coeff, g), (positive, fact)), True
    nonneg = laws.le_of_lt(ctx, (numerals.zero, coeff), (positive,))
    return ops.mul(coeff, g), laws.mul_nonneg(ctx, (coeff, g), (nonneg, fact)), False


class _Numerals(_Terms):
    """Binary numerals B(n) with their proofs of 0 < B(n)."""

    def __init__(self, ctx: "ProofContext", ops: _Ops, zero: Term, one: Term) -> None:
        super().__init__(ops.sort, ops.add, ops.mul, ops.neg, zero, one)
        self.ctx, self.ops = ctx, ops
        self._positive: dict[int, Fact] = {}

    def positive(self, n: int) -> "Fact":
        if n not in self._positive:
            self._positive[n] = self._prove_positive(n)
        return self._positive[n]

    def _prove_positive(self, n: int) -> "Fact":
        laws, ctx = self.ops.laws, self.ctx
        unit = laws.zero_lt_one(ctx, (), ())
        if n == 1:
            return unit
        q, r = divmod(n, 2)
        two_pos = laws.add_pos(ctx, (self.one, self.one), (unit, unit))
        doubled = self.mul(self.two, self.nat(q))
        pos = laws.mul_pos(ctx, (self.two, self.nat(q)), (two_pos, self.positive(q)))
        if r == 1:
            return laws.add_pos(ctx, (doubled, self.one), (pos, unit))
        flipped = laws.add_pos_of_nonneg(
            ctx, (self.zero, doubled), (laws.le_refl(ctx, (self.zero,), ()), pos)
        )  # 0 < 0 + 2·B(q)
        swap = ctx.spec(ctx.thm(laws.identities["comm"]), self.zero, doubled)
        hole = _fresh(self.sort, doubled)
        return ctx.subst(swap, flipped, (hole, self.ops.lt(self.zero, hole)))
