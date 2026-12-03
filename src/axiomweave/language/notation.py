"""Arithmetic notation for terms (M12f, language-spec §23).

Number libraries register their sort here: the operations behind `+`, `-`, `*`, `**`,
unary `-`, `<`, `<=`, `>`, `>=` on terms, how a Python `int` becomes a literal of the sort,
and optionally a ring prover and a view of terms for the SymPy pre-check of `ctx.ring`.
The notation only builds terms with the library's constants and abbreviations; it adds
nothing to the kernel. `==` stays structural equality (`Eq` is the mathematical one).
"""

from collections.abc import Callable
from dataclasses import dataclass, field, replace
from typing import TYPE_CHECKING, Any

from axiomweave.core.expressions import Sort, Term
from axiomweave.errors import AxwTypeError

if TYPE_CHECKING:
    from axiomweave.language.proof import Fact, ProofContext

#: A view of a term for the SymPy pre-check: ("add", (a, b)), ("mul", (a, b)), ("neg", (a,)),
#: ("const", (Fraction,)) or None for an atom.
View = Callable[[Term], "tuple[str, tuple[Any, ...]] | None"]


@dataclass(frozen=True)
class NumberSystem:
    """The notation of one number sort (fields left None are not available)."""

    sort: Sort
    library: str  # the module that registers it, named in error messages
    add: Callable[[Term, Term], Any] | None = None
    mul: Callable[[Term, Term], Any] | None = None
    neg: Callable[[Term], Any] | None = None
    le: Callable[[Term, Term], Any] | None = None
    lt: Callable[[Term, Term], Any] | None = None
    literal: Callable[[int], Term] | None = None
    ring: "Callable[[ProofContext, Term, Term], Fact] | None" = None
    view: View | None = field(default=None)
    linarith: Any = None  # LinearLaws of axiomweave.language.linarith
    #: constants with a fixed meaning in the standard model, for the counterexample search:
    #: canonical name ↦ "inv" (1/x with 1/0 = 0) or "abs" (interop-spec §4.7)
    interpreted: dict[str, str] = field(default_factory=dict)


_SYSTEMS: dict[Sort, NumberSystem] = {}


def register(sort: Sort, library: str, **operations: Any) -> NumberSystem:
    """Register (or extend) the notation of `sort`; later keywords replace earlier ones."""
    current = _SYSTEMS.get(sort)
    if current is not None and "interpreted" in operations:
        operations["interpreted"] = {**current.interpreted, **operations["interpreted"]}
    system = (
        NumberSystem(sort, library, **operations)
        if current is None
        else replace(current, **operations)
    )
    _SYSTEMS[sort] = system
    return system


def systems() -> list[NumberSystem]:
    return list(_SYSTEMS.values())


def comparison(prop: Any) -> tuple[NumberSystem, str, Term, Term] | None:
    """(system, "lt" | "le", a, b) if prop is a < b or a ≤ b of a registered number sort:
    the abbreviation is matched against the prop (language-spec §23.1)."""
    from axiomweave.core.expressions import Var
    from axiomweave.language.proof import _match_prop

    for system in _SYSTEMS.values():
        for kind in ("lt", "le"):
            relation = system.lt if kind == "lt" else system.le
            if relation is None:
                continue
            a, b = Var("_cmp_a", system.sort), Var("_cmp_b", system.sort)
            solution: dict[Any, Term] = {}
            try:
                matched = _match_prop(relation(a, b), prop, {a.key, b.key}, {}, solution)
            except AxwTypeError:
                matched = False
            if not matched or a.key not in solution or b.key not in solution:
                continue
            left, right = solution[a.key], solution[b.key]
            if relation(left, right) == prop:
                return system, kind, left, right
    return None


def system_of(sort: Sort) -> NumberSystem | None:
    return _SYSTEMS.get(sort)


def _operation(sort: Sort, name: str) -> Callable[..., Any]:
    system = _SYSTEMS.get(sort)
    if system is None:
        raise AxwTypeError(
            f"no arithmetic notation for sort {sort}; import its number library "
            "(axiomweave.lib.arithmetic or axiomweave.lib.numbers)"
        )
    operation = getattr(system, name)
    if operation is None:
        raise AxwTypeError(f"{name} is not available for sort {sort} (library {system.library})")
    return operation  # type: ignore[no-any-return]


def coerce(value: object, sort: Sort) -> Term:
    """A term of `sort`: terms must have that sort, Python ints become literals."""
    if isinstance(value, Term):
        if value.sort != sort:
            raise AxwTypeError(f"cannot combine terms of sorts {sort} and {value.sort}")
        return value
    if type(value) is int:
        return _operation(sort, "literal")(value)  # type: ignore[no-any-return]
    raise AxwTypeError(f"expected a term of sort {sort} or an int, got {value!r}")


def binary(name: str, left: Term, right: object) -> Any:
    return _operation(left.sort, name)(left, coerce(right, left.sort))


def subtract(left: Term, right: object) -> Any:
    sort = left.sort
    add, neg = _operation(sort, "add"), _operation(sort, "neg")
    return add(left, neg(coerce(right, sort)))


def _args(term: Term, const: Any) -> tuple[Term, ...] | None:
    node = term._node
    if node[0] == "app" and node[1].name == const.name:
        return tuple(node[2])
    return None


def view_of(add: Any, mul: Any, neg: Any, constant: Callable[[Term], Any]) -> View:
    """A view for `ctx.ring`'s pre-check: constant(term) gives the value of a numeral (or
    None), and applications of add, mul, neg are taken apart."""

    def view(term: Term) -> tuple[str, tuple[Any, ...]] | None:
        value = constant(term)
        if value is not None:
            return ("const", (value,))
        for kind, op in (("add", add), ("mul", mul), ("neg", neg)):
            args = _args(term, op)
            if args is not None:
                return (kind, args)
        return None

    return view


def binary_literal(
    value: int,
    zero: Term,
    one: Term,
    add: Callable[..., Any],
    mul: Callable[..., Any],
    neg: Callable[..., Any],
) -> Term:
    """The integer `value` built from 0 and 1 in binary (2 = 1 + 1, 2k, 2k + 1), so that the
    proofs of ring and linarith grow with its digits."""
    if type(value) is not int:
        raise AxwTypeError(f"a literal expects an int, got {value!r}")
    if value < 0:
        return neg(binary_literal(-value, zero, one, add, mul, neg))  # type: ignore[no-any-return]
    if value <= 1:
        return zero if value == 0 else one
    two = add(one, one)
    half, rest = divmod(value, 2)
    doubled = two if half == 1 else mul(two, binary_literal(half, zero, one, add, mul, neg))
    return add(doubled, one) if rest else doubled  # type: ignore[no-any-return]


def power(base: Term, exponent: object) -> Any:
    """base ** n for an int n ≥ 0: 1, base, base·base, (base·base)·base, …"""
    if type(exponent) is not int or exponent < 0:
        raise AxwTypeError(f"** expects a non-negative int exponent, got {exponent!r}")
    if exponent == 0:
        return coerce(1, base.sort)
    mul = _operation(base.sort, "mul")
    result: Any = base
    for _ in range(exponent - 1):
        result = mul(result, base)
    return result


# --- LaTeX templates for notebooks (tooling-spec §5.3) ------------------------------------------


@dataclass(frozen=True)
class Abbreviation:
    """A Python function that builds a prop or term, with the pattern it unfolds to."""

    builder: Callable[..., Any]
    template: str
    variables: tuple[Term, ...]
    pattern: Any  # Prop or Term built from `variables`


_SORT_TEMPLATES: dict[str, str] = {}
_CONST_TEMPLATES: dict[str, str] = {}
_ABBREVIATIONS: list[Abbreviation] = []


def typeset(target: object, template: str, args: tuple[Sort, ...] = ()) -> None:
    """Register how a sort, a constant or an abbreviation is shown in LaTeX (tooling-spec
    §5.3). `#k` in the template is the k-th argument. Display only: nothing else changes."""
    from axiomweave.core.expressions import Const, term_var

    if not isinstance(template, str):
        raise AxwTypeError(f"typeset expects a template string, got {template!r}")
    import re

    used = {int(k) for k in re.findall(r"#(\d)", template)}
    arity = 0 if isinstance(target, Sort) else len(args) or len(getattr(target, "args", ()))
    if any(k < 1 or k > arity for k in used):
        raise AxwTypeError(
            f"typeset: the template {template!r} uses #{max(used | {0})} or #0, but the target "
            f"takes {arity} argument(s) (#1 … #{arity})"
        )
    if isinstance(target, Sort):
        _SORT_TEMPLATES[target.name] = template
    elif isinstance(target, Const):
        _CONST_TEMPLATES[target.name] = template
    elif callable(target):
        if not args:
            raise AxwTypeError("typeset of an abbreviation needs the sorts of its arguments")
        variables = tuple(term_var(f"_typeset{i}", sort) for i, sort in enumerate(args))
        pattern = target(*variables)
        entry = Abbreviation(target, template, variables, pattern)
        for i, old in enumerate(_ABBREVIATIONS):
            if old.builder is target:
                _ABBREVIATIONS[i] = entry
                break
        else:
            _ABBREVIATIONS.append(entry)
    else:
        raise AxwTypeError(f"typeset expects a Sort, a constant or a function, got {target!r}")


def sort_template(sort: Sort) -> str | None:
    return _SORT_TEMPLATES.get(sort.name)


def const_template(name: str) -> str | None:
    return _CONST_TEMPLATES.get(name)


def abbreviations() -> tuple[Abbreviation, ...]:
    return tuple(_ABBREVIATIONS)
