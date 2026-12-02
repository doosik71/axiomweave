"""Counterexample search over the number systems (M12f, interop-spec §4.7, ai-spec §8.4).

`Int`, `Rat` and `Real` are type definitions whose laws Z3 does not know, so the generic
encoder refuses them. This module translates their registered notation instead:
comparisons (recognized against the `lt`/`le` abbreviations), equations, `+`, `−`, `·`,
literals and the interpreted constants (`inv` as 1/x with 1/0 = 0, `abs`) become Z3
integer or real arithmetic. The translation is faithful to the standard models:

- `Int` is ℤ and goes to Z3 `Int`;
- `Real` is a Dedekind complete ordered field, isomorphic to ℝ, and goes to Z3 `Real`
  (quantifiers allowed: Z3's real arithmetic is the theory of ℝ);
- `Rat` goes to Z3 `Real` only for quantifier-free props, and a model counts only when its
  `Rat` values are rational (a real model of a quantified prop says nothing about ℚ).

Anything else (other constants, cut membership, Nat terms) makes the search "unknown".
Quantifier-free models are re-checked by evaluating the props with Python fractions.
"""

from collections.abc import Sequence
from fractions import Fraction
from typing import Any

from axiomweave.core.expressions import Prop, Term


class Untranslatable(Exception):
    """The prop uses something the number translation does not cover."""


class NotEvaluable(Exception):
    """The independent evaluator cannot decide the prop (a quantifier)."""


def _system(sort: Any) -> Any:
    from axiomweave.language.notation import system_of

    system = system_of(sort)
    if system is None or system.view is None or system.sort.name == "arith.Nat":
        raise Untranslatable(f"sort {sort} is not a translated number sort")
    return system


def uses_numbers(prop: Prop) -> bool:
    """Whether prop mentions a registered number sort other than Nat."""
    from axiomweave.language.notation import systems

    sorts, _ = prop.symbols()
    numbers = {s.sort.name for s in systems() if s.sort.name != "arith.Nat"}
    return any(s.name in numbers for s in sorts)


def translatable(prop: Prop) -> bool:
    """Whether the translation applies (checked without Z3)."""
    try:
        _Checker().prop(prop, set())
    except Untranslatable:
        return False
    return True


class _Walker:
    """Shared recognition of props and terms; subclasses build values."""

    def prop(self, prop: Prop, bound: Any) -> Any:
        from axiomweave.language.notation import comparison

        tag = prop.tag
        if tag == "false":
            return self.false()
        found = comparison(prop)
        if found is not None and found[0].sort.name != "arith.Nat":
            _, kind, a, b = found
            return self.compare(kind, self.term(a, bound), self.term(b, bound))
        if tag == "eq":
            left, right = prop.sides
            _system(left.sort)
            return self.equal(self.term(left, bound), self.term(right, bound))
        if tag in ("and", "or", "imp"):
            return self.connective(tag, self.prop(prop.left, bound), self.prop(prop.right, bound))
        if tag in ("forall", "exists"):
            var = prop.var
            system = _system(var.sort)
            if system.sort.name == "num.rat.Rat":
                raise Untranslatable("a quantifier over Rat (ℝ-models say nothing about ℚ)")
            return self.quantifier(tag, var, system, prop.body, bound)
        raise Untranslatable(f"{prop} is not an arithmetic comparison")

    def term(self, term: Term, bound: Any) -> Any:
        system = _system(term.sort)
        if term.is_var:
            return self.variable(term, system, bound)
        parts = system.view(term)
        if parts is not None:
            kind, args = parts
            if kind == "const":
                return self.constant(Fraction(args[0]), system)
            values = [self.term(a, bound) for a in args]
            return self.operation(kind, values)
        node = term._node
        if node[0] == "app":
            meaning = system.interpreted.get(node[1].name)
            if meaning is not None and len(node[2]) == 1:
                return self.operation(meaning, [self.term(node[2][0], bound)])
        raise Untranslatable(f"{term} is not translated (only + − · literals, inv and abs)")

    # value builders
    def false(self) -> Any: ...
    def compare(self, kind: str, a: Any, b: Any) -> Any: ...
    def equal(self, a: Any, b: Any) -> Any: ...
    def connective(self, tag: str, a: Any, b: Any) -> Any: ...
    def quantifier(self, tag: str, var: Term, system: Any, body: Prop, bound: Any) -> Any: ...
    def variable(self, term: Term, system: Any, bound: Any) -> Any: ...
    def constant(self, value: Fraction, system: Any) -> Any: ...
    def operation(self, kind: str, values: list[Any]) -> Any: ...


class _Checker(_Walker):
    def false(self) -> Any:
        return None

    def compare(self, kind: str, a: Any, b: Any) -> Any:
        return None

    def equal(self, a: Any, b: Any) -> Any:
        return None

    def connective(self, tag: str, a: Any, b: Any) -> Any:
        return None

    def quantifier(self, tag: str, var: Term, system: Any, body: Prop, bound: Any) -> Any:
        return self.prop(body, bound | {var.key})

    def variable(self, term: Term, system: Any, bound: Any) -> Any:
        return None

    def constant(self, value: Fraction, system: Any) -> Any:
        return None

    def operation(self, kind: str, values: list[Any]) -> Any:
        return None


class Encoder(_Walker):
    """AxiomWeave props over the number sorts as Z3 expressions."""

    def __init__(self, z3: Any) -> None:
        self.z3 = z3
        self.variables: dict[tuple[str, str], tuple[Term, Any]] = {}
        self.quantified = False
        self._count = 0

    def _sort(self, system: Any) -> Any:
        return self.z3.IntSort() if system.sort.name == "num.int.Int" else self.z3.RealSort()

    def false(self) -> Any:
        return self.z3.BoolVal(False)

    def compare(self, kind: str, a: Any, b: Any) -> Any:
        return a < b if kind == "lt" else a <= b

    def equal(self, a: Any, b: Any) -> Any:
        return a == b

    def connective(self, tag: str, a: Any, b: Any) -> Any:
        return {"and": self.z3.And, "or": self.z3.Or, "imp": self.z3.Implies}[tag](a, b)

    def quantifier(self, tag: str, var: Term, system: Any, body: Prop, bound: Any) -> Any:
        self.quantified = True
        self._count += 1
        x = self.z3.Const(f"b{self._count}:{var.name}", self._sort(system))
        inner = self.prop(body, {**bound, var.key: x})
        return (self.z3.ForAll if tag == "forall" else self.z3.Exists)([x], inner)

    def variable(self, term: Term, system: Any, bound: Any) -> Any:
        if term.key in bound:
            return bound[term.key]
        key = (term.name, term.sort.name)
        if key not in self.variables:
            # the name carries the sort: x:Rat and x:Real are both Z3 reals but different
            const = self.z3.Const(f"{term.name}:{term.sort.name}", self._sort(system))
            self.variables[key] = (term, const)
        return self.variables[key][1]

    def constant(self, value: Fraction, system: Any) -> Any:
        if system.sort.name == "num.int.Int":
            return self.z3.IntVal(int(value))
        return self.z3.RealVal(f"{value.numerator}/{value.denominator}")

    def operation(self, kind: str, values: list[Any]) -> Any:
        z3 = self.z3
        if kind == "add":
            return values[0] + values[1]
        if kind == "mul":
            return values[0] * values[1]
        if kind == "neg":
            return -values[0]
        if kind == "inv":
            x = values[0]
            return z3.If(x == 0, z3.RealVal(0), 1 / x)
        if kind == "abs":
            x = values[0]
            return z3.If(x >= 0, x, -x)
        raise Untranslatable(f"operation {kind}")  # pragma: no cover - views give the above


class Evaluator(_Walker):
    """Evaluates quantifier-free props with Python fractions (independent of Z3)."""

    def __init__(self, env: dict[tuple[str, str], Fraction]) -> None:
        self.env = env

    def false(self) -> Any:
        return False

    def compare(self, kind: str, a: Any, b: Any) -> Any:
        return a < b if kind == "lt" else a <= b

    def equal(self, a: Any, b: Any) -> Any:
        return a == b

    def connective(self, tag: str, a: Any, b: Any) -> Any:
        if tag == "and":
            return a and b
        if tag == "or":
            return a or b
        return (not a) or b

    def quantifier(self, tag: str, var: Term, system: Any, body: Prop, bound: Any) -> Any:
        raise NotEvaluable("a quantifier")

    def variable(self, term: Term, system: Any, bound: Any) -> Any:
        return self.env[(term.name, term.sort.name)]

    def constant(self, value: Fraction, system: Any) -> Any:
        return value

    def operation(self, kind: str, values: list[Any]) -> Any:
        if kind == "add":
            return values[0] + values[1]
        if kind == "mul":
            return values[0] * values[1]
        if kind == "neg":
            return -values[0]
        if kind == "inv":
            return Fraction(0) if values[0] == 0 else 1 / values[0]
        return abs(values[0])


def _label(term: Term, encoder: Encoder) -> str:
    """The variable's name, with its sort if another variable has the same name."""
    same = [t for t, _ in encoder.variables.values() if t.name == term.name]
    return term.name if len(same) == 1 else f"{term.name}:{term.sort}"


def search(
    z3: Any, target: Prop, assumptions: Sequence[Prop], timeout_ms: int
) -> tuple[str, list[tuple[str, str]] | None, str, bool]:
    """(status, model values, reason, checked) for the number translation."""
    encoder = Encoder(z3)
    try:
        premises = [encoder.prop(p, {}) for p in assumptions]
        negated = z3.Not(encoder.prop(target, {}))
    except Untranslatable as exc:
        return "unknown", None, str(exc), False
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    solver.set("random_seed", 0)
    for premise in premises:
        solver.add(premise)
    solver.add(negated)
    answer = solver.check()
    if answer == z3.unsat:
        return "none", None, "", False
    if answer != z3.sat:
        return "unknown", None, solver.reason_unknown(), False
    model = solver.model()
    env: dict[tuple[str, str], Fraction] = {}
    shown: list[tuple[str, str]] = []
    exact = True
    for key, (term, const) in encoder.variables.items():
        value = model.eval(const, model_completion=True)
        if z3.is_int_value(value):
            number: Fraction | None = Fraction(value.as_long())
        elif z3.is_rational_value(value):
            number = Fraction(value.numerator_as_long(), value.denominator_as_long())
        else:  # an algebraic number
            number = None
        if number is None:
            if term.sort.name == "num.rat.Rat":
                return "unknown", None, f"the model gives {term.name} an irrational value", False
            exact = False
            shown.append((_label(term, encoder), value.sexpr()))
            continue
        env[key] = number
        shown.append((_label(term, encoder), str(number)))
    checked = False
    if exact and not encoder.quantified:
        evaluator = Evaluator(env)
        holds = all(evaluator.prop(p, {}) for p in assumptions) and not evaluator.prop(target, {})
        if not holds:
            reason = "the independent evaluator does not confirm the Z3 model"
            return "unknown", None, reason, False
        checked = True
    return "found", shown, "", checked
