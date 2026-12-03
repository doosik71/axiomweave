"""Propositions and terms for the Python DSL (language-spec §4, §12, §13, §18).

A `Prop` is an immutable tree of schematic variables (atoms and predicate
symbols), `Falsehood`, the primitive connectives `and`, `or`, `imp`, in
fragment L1 predicate constants and the quantifiers `forall`/`exists`, and in
fragment L2 equalities between terms of one sort.
Abbreviations (`Not`, `Truth`, `Iff`) are expanded when constructed, so they
never reach the kernel.

Fragment L4 (language-spec §18) adds function types `Fun(...)` and the type
`Prop` (both are `Sort` objects here), λ-abstraction `Lam`, and application of
function-typed variables. A proposition used as a term (an equality side, an
argument) is a `Term` of type Prop wrapping it, and a Prop-typed variable or
application used as a proposition is a `Prop` wrapping the term. Applying a λ
reduces at once, so every `Term` and `Prop` is β-normal.

Variables are named here; the kernel encoding uses de Bruijn indices
(kernel-spec §13). `==` on propositions and terms is α-equivalence.
"""

import re
from collections.abc import Iterable, Iterator, Mapping, Sequence
from typing import Any, NoReturn

from axiomweave.errors import AxwTypeError, ScopeError

RESERVED_WORDS = frozenset({"and", "or", "imp", "false"})
_IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
_BINARY = ("and", "or", "imp")
_QUANTIFIERS = ("forall", "exists")
_SYMBOL = {"and": "∧", "or": "∨", "imp": "→"}
_PRECEDENCE = {"and": 3, "or": 2, "imp": 1}
_CONSTRUCTOR = {"and": "And", "or": "Or", "imp": "Implies"}
_ATOMIC_PRECEDENCE = 4
_QUANTIFIER_PRECEDENCE = 0
PROP_NAME = "prop"  # name of the type Prop (kernel-spec §19.2)

VarKey = tuple[str, str]  # (variable name, sort name)
# Schematic substitution value: (parameter variables, body).
SchemaValue = tuple[tuple["Term", ...], "Prop"]


def is_local_name(name: object) -> bool:
    """True for a valid atom, variable or hypothesis name (kernel-spec §3)."""
    return (
        isinstance(name, str)
        and len(name) <= 255
        and _IDENTIFIER.fullmatch(name) is not None
        and name not in RESERVED_WORDS
    )


class NameSortError(AxwTypeError):
    """One variable name used with two sorts in one proposition (language-spec §12.3)."""


def _merge_sorts(*maps: Mapping[str, "Sort"] | None) -> dict[str, "Sort"] | None:
    """Union of name -> sort maps; the same name may not have two sorts (language-spec §12.3)."""
    result: dict[str, Sort] | None = None
    for m in maps:
        if not m:
            continue
        if result is None:
            result = dict(m)
            continue
        for name, sort in m.items():
            previous = result.setdefault(name, sort)
            if previous != sort:
                raise NameSortError(
                    f"variable name {name!r} is used with sorts {previous} and {sort}"
                )
    return result


# --- sorts, types and constants ------------------------------------------------------


class Sort:
    """A base type declared with `thy.sort` (language-spec §12.2). In fragment L4 the
    function types and the type Prop are `Sort` objects too (language-spec §18.2)."""

    __slots__ = ("name", "short", "theory")

    def __init__(self, name: str, short: str, theory: object) -> None:
        self.name = name  # canonical declaration name
        self.short = short
        self.theory = theory

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Sort) and other.name == self.name

    def __hash__(self) -> int:
        return hash(("sort", self.name))

    def __str__(self) -> str:
        return self.short

    def __repr__(self) -> str:
        return f"<Sort {self.name}>"

    def to_json(self) -> dict[str, Any]:
        return {"kind": "sort", "name": self.name}


class SortParam(Sort):
    """A sort parameter of a theorem or axiom (fragment L2S, language-spec §15).

    Its name is a single identifier, so it never equals a declared sort's
    canonical name. Statements that mention it are schemas over sorts; in
    fragment L4 it may be instantiated with any type."""

    __slots__ = ()

    def __init__(self, name: str) -> None:
        if not is_local_name(name) or name == PROP_NAME:
            raise AxwTypeError(f"invalid sort parameter name {name!r}")
        super().__init__(name, name, None)

    def __repr__(self) -> str:
        return f"<SortParam {self.name}>"


class _PropType(Sort):
    """The type Prop of fragment L4 (written `Prop` in the DSL)."""

    __slots__ = ()

    def __init__(self) -> None:
        super().__init__(PROP_NAME, "Prop", None)

    def __repr__(self) -> str:
        return "Prop"


PROP_TYPE = _PropType()


def as_type(value: object) -> Sort:
    """A type given as a `Sort`, `Fun(...)` or the class `Prop`."""
    if value is Prop:
        return PROP_TYPE
    if isinstance(value, Sort):
        return value
    raise AxwTypeError(f"expected a type (Sort, Fun(...) or Prop), got {value!r}")


class Fun(Sort):
    """The function type τ₁ → … → σ, right-associative (language-spec §18.2)."""

    __slots__ = ("codomain", "domain")

    domain: Sort
    codomain: Sort

    def __init__(self, *types: object) -> None:
        if len(types) < 2:
            raise AxwTypeError("Fun expects at least two types")
        parts = [as_type(t) for t in types]
        domain = parts[0]
        codomain = parts[1] if len(parts) == 2 else Fun(*parts[1:])
        left = f"({domain.short})" if isinstance(domain, Fun) else domain.short
        super().__init__(f"({domain.name}->{codomain.name})", f"{left} → {codomain.short}", None)
        self.domain = domain
        self.codomain = codomain

    def __repr__(self) -> str:
        return f"Fun({self.domain!r}, {self.codomain!r})"


class TypeApp(Sort):
    """A parameterized datatype applied to type arguments: D τ₁ … τₖ (k ≥ 1, L5)."""

    __slots__ = ("args", "datatype")

    datatype: Sort
    args: tuple[Sort, ...]

    def __init__(self, datatype: Sort, args: Sequence[object]) -> None:
        parts = tuple(as_type(a) for a in args)
        if not parts:
            raise AxwTypeError(f"{datatype.short} requires at least one type argument")
        name = f"({datatype.name} {' '.join(a.name for a in parts)})"
        shown = " ".join(f"({a.short})" if isinstance(a, Fun | TypeApp) else a.short for a in parts)
        super().__init__(name, f"{datatype.short} {shown}", datatype.theory)
        self.datatype = datatype
        self.args = parts

    def __repr__(self) -> str:
        args = ", ".join(repr(a) for a in self.args)
        return f"TypeApp({self.datatype!r}, ({args}))"


def type_json(sort: Sort) -> Any:
    """Kernel encoding of a type: a sort name, "prop", ["fun", a, b], or ["ty", D, […]]
    (kernel-spec §19.2, §21.2)."""
    if isinstance(sort, TypeApp):
        return ["ty", sort.datatype.name, [type_json(a) for a in sort.args]]
    if isinstance(sort, Fun):
        return ["fun", type_json(sort.domain), type_json(sort.codomain)]
    return sort.name


def base_sorts(sort: Sort) -> Iterator[Sort]:
    """The declared sorts, datatypes and sort parameters a type is built from."""
    if isinstance(sort, TypeApp):
        yield sort.datatype
        for arg in sort.args:
            yield from base_sorts(arg)
    elif isinstance(sort, Fun):
        yield from base_sorts(sort.domain)
        yield from base_sorts(sort.codomain)
    elif not isinstance(sort, _PropType):
        yield sort


def rename_type(sort: Sort, mapping: Mapping[str, Sort]) -> Sort:
    """Replace sort parameters in a type."""
    if isinstance(sort, TypeApp):
        return TypeApp(sort.datatype, tuple(rename_type(a, mapping) for a in sort.args))
    if isinstance(sort, Fun):
        return Fun(rename_type(sort.domain, mapping), rename_type(sort.codomain, mapping))
    if isinstance(sort, SortParam):
        return mapping.get(sort.name, sort)
    return sort


def is_higher_type(sort: Sort) -> bool:
    return isinstance(sort, Fun | _PropType)


def is_l5_type(sort: Sort) -> bool:
    if isinstance(sort, TypeApp):
        return True
    if isinstance(sort, Fun):
        return is_l5_type(sort.domain) or is_l5_type(sort.codomain)
    return False


class Const:
    """A function or predicate symbol declared with `thy.const` (language-spec §12.2)."""

    __slots__ = ("args", "name", "result", "short", "theory")

    def __init__(
        self, name: str, short: str, args: tuple[Sort, ...], result: "Sort | None", theory: object
    ) -> None:
        self.name = name
        self.short = short
        self.args = args
        self.result = result  # None means Prop
        self.theory = theory

    @property
    def is_predicate(self) -> bool:
        return self.result is None

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Const) and other.name == self.name

    def __hash__(self) -> int:
        return hash(("const", self.name))

    def __repr__(self) -> str:
        return f"<Const {self.name}>"

    def __call__(self, *args: "Term") -> "Term | Prop":
        checked = _check_args(self.short, self.args, args)
        if self.result is None:
            return Prop(("pred", self, checked))
        return Term(("app", self, checked), self.result)

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "const",
            "name": self.name,
            "args": [s.name for s in self.args],
            "result": "prop" if self.result is None else self.result.name,
        }


def _check_args(name: str, sorts: tuple[Sort, ...], args: Sequence[object]) -> tuple["Term", ...]:
    if len(args) != len(sorts):
        raise AxwTypeError(f"{name} takes {len(sorts)} arguments, got {len(args)}")
    for i, (arg, sort) in enumerate(zip(args, sorts, strict=True)):
        if not isinstance(arg, Term):
            raise AxwTypeError(f"argument {i} of {name} must be a Term, got {type(arg).__name__}")
        if arg.sort != sort:
            raise AxwTypeError(f"argument {i} of {name} has sort {arg.sort}, expected {sort}")
    return tuple(args)  # type: ignore[arg-type]


class PredicateSymbol:
    """A schematic predicate variable with argument sorts (language-spec §12.4); in L4 the
    argument types may be any types."""

    __slots__ = ("name", "sorts")

    def __init__(self, name: str, sorts: tuple[Sort, ...]) -> None:
        self.name = name
        self.sorts = sorts

    def __call__(self, *args: "Term | Prop") -> "Prop":
        terms = tuple(to_term(a) if isinstance(a, Prop) else a for a in args)
        return Prop(("pvar", self.name, _check_args(self.name, self.sorts, terms)))

    def __eq__(self, other: object) -> bool:
        return isinstance(other, PredicateSymbol) and (other.name, other.sorts) == (
            self.name,
            self.sorts,
        )

    def __hash__(self) -> int:
        return hash(("pvar", self.name, self.sorts))

    def __repr__(self) -> str:
        sorts = "".join(f", {s.short}" for s in self.sorts)
        return f"Prop.symbol({self.name!r}{sorts})"


# --- terms ---------------------------------------------------------------------------


class Term:
    """A term: a variable, a function symbol applied to terms, and in fragment L4 a
    function-typed variable applied to terms ("call"), a λ-abstraction ("lam") or a
    proposition used as a term of type Prop ("prop")."""

    __slots__ = ("_binds", "_free", "_key", "_names", "_node", "_schemas", "sort")

    _node: tuple[Any, ...]
    sort: Sort
    _free: frozenset[VarKey]
    _names: dict[str, Sort] | None
    _schemas: frozenset[str]
    _binds: bool  # contains a λ, so == needs α-equivalence
    _key: Any

    def __init__(self, node: tuple[Any, ...], sort: Sort) -> None:
        object.__setattr__(self, "_node", node)
        object.__setattr__(self, "sort", sort)
        tag = node[0]
        schemas: frozenset[str] = frozenset()
        binds = False
        if tag == "var":
            free = frozenset({(node[1], sort.name)})
            names: dict[str, Sort] | None = {node[1]: sort}
        elif tag in ("app", "call", "papp"):
            parts: tuple[Term, ...] = node[2] if tag in ("app", "papp") else (node[1], *node[2])
            free = frozenset().union(*(a._free for a in parts))
            names = _merge_sorts(*(a._names for a in parts))
            schemas = frozenset().union(*(a._schemas for a in parts))
            binds = any(a._binds for a in parts)
        elif tag == "lam":
            var, body = node[1], node[2]
            free = body._free - {var.key}
            names = _merge_sorts({var.name: var.sort}, body._names)
            schemas = body._schemas
            binds = True
        else:  # "prop"
            prop: Prop = node[1]
            free, names, schemas = prop._free, prop._names, prop._schemas
        object.__setattr__(self, "_free", free)
        object.__setattr__(self, "_names", names)
        object.__setattr__(self, "_schemas", schemas)
        object.__setattr__(self, "_binds", binds)
        object.__setattr__(self, "_key", None)

    def __setattr__(self, name: str, value: object) -> NoReturn:
        raise AttributeError("Term is immutable")

    @property
    def tag(self) -> str:
        """One of "var", "app", and in fragment L4 "call", "lam", "prop"."""
        tag: str = self._node[0]
        return tag

    @property
    def is_var(self) -> bool:
        return self._node[0] == "var"

    @property
    def is_app(self) -> bool:
        """True for a constant applied to arguments (the only compound term before L4)."""
        return self._node[0] == "app"

    @property
    def type(self) -> Sort:
        """The type of the term (language-spec §18.2); the same as `sort`."""
        return self.sort

    @property
    def name(self) -> str:
        if not self.is_var:
            raise AttributeError("only variables have a name")
        name: str = self._node[1]
        return name

    @property
    def key(self) -> VarKey:
        return (self.name, self.sort.name)

    def free_vars(self) -> frozenset[VarKey]:
        return self._free

    def children(self) -> tuple["Term", ...]:
        """Immediate subterms: arguments, the head of a call, the body of a λ."""
        tag = self._node[0]
        if tag in ("app", "papp"):
            args: tuple[Term, ...] = self._node[2]
            return args
        if tag == "call":
            return (self._node[1], *self._node[2])
        if tag == "lam":
            return (self._node[2],)
        return ()

    def occurs_in(self, other: "Term") -> bool:
        """True if this term is a subterm of `other`."""
        if self == other:
            return True
        return any(self.occurs_in(a) for a in other.children())

    def is_higher_order(self) -> bool:
        """True if the term uses a fragment L4 construct."""
        tag = self._node[0]
        if tag in ("call", "lam", "prop") or is_higher_type(self.sort):
            return True
        return any(a.is_higher_order() for a in self.children())

    def is_l5(self) -> bool:
        """True if the term uses a fragment L5 construct (TypeApp or papp)."""
        tag = self._node[0]
        if tag == "papp" or is_l5_type(self.sort):
            return True
        if tag == "prop":
            return bool(self._node[1].is_l5())
        return any(a.is_l5() for a in self.children())

    def __call__(self, *args: "Term | Prop") -> "Term | Prop":
        """Apply a function-typed term; a λ head reduces at once (language-spec §18.3)."""
        if not args:
            raise AxwTypeError(f"{self} is applied to no arguments")
        terms = tuple(to_term(a) for a in args)
        sort = self.sort
        for i, arg in enumerate(terms):
            if not isinstance(sort, Fun):
                raise AxwTypeError(f"{self} of type {self.sort} takes {i} arguments, got more")
            if arg.sort != sort.domain:
                raise AxwTypeError(
                    f"argument {i} of {self} has type {arg.sort}, expected {sort.domain}"
                )
            sort = sort.codomain
        return to_expr(apply_term(self, terms))

    def _abstract(self, term: "Term", var: "Term") -> "Term":
        """Replace every occurrence of `term` in this term by `var`."""
        if self == term:
            return var
        tag = self._node[0]
        if tag == "var":
            return self
        if tag == "app":
            const, args = self._node[1], self._node[2]
            return Term(("app", const, tuple(a._abstract(term, var) for a in args)), self.sort)
        if tag == "papp":
            const, args, types = self._node[1], self._node[2], self._node[3]
            return Term(
                ("papp", const, tuple(a._abstract(term, var) for a in args), types), self.sort
            )
        if tag == "call":
            head = self._node[1]._abstract(term, var)
            return apply_term(head, tuple(a._abstract(term, var) for a in self._node[2]))
        if tag == "lam":
            bound = self._node[1]
            if bound.key in term._free:
                return self  # the term's variable is rebound here: no free occurrences
            return Term(("lam", bound, self._node[2]._abstract(term, var)), self.sort)
        return to_term(_abstract(self._node[1], term, var))

    def _replace(
        self, terms: Mapping[VarKey, "Term"], schema: Mapping[str, SchemaValue] | None = None
    ) -> "Term":
        """Capture-avoiding substitution of variables (and schematic variables inside
        propositions used as terms); λ-redexes it creates are reduced. Bound variables are
        renamed where a name would otherwise get two sorts (language-spec §12.3)."""
        schema = dict(schema or {})
        try:
            return self._subst(terms, schema)
        except NameSortError:
            target, untangled, schema = _untangle(self, dict(terms), schema)
            assert isinstance(target, Term)
            return target._subst(untangled, schema)

    def _subst(self, terms: Mapping[VarKey, "Term"], schema: Mapping[str, SchemaValue]) -> "Term":
        """The recursion of `_replace` (names already untangled)."""
        touches = (terms and self._free & terms.keys()) or (
            schema and self._schemas & schema.keys()
        )
        if not touches:
            return self
        tag = self._node[0]
        if tag == "var":
            return terms[self.key]
        if tag == "app":
            const, args = self._node[1], self._node[2]
            return Term(("app", const, tuple(a._subst(terms, schema) for a in args)), self.sort)
        if tag == "papp":
            const, args, types = self._node[1], self._node[2], self._node[3]
            return Term(
                ("papp", const, tuple(a._subst(terms, schema) for a in args), types), self.sort
            )
        if tag == "call":
            head = self._node[1]._subst(terms, schema)
            return apply_term(head, tuple(a._subst(terms, schema) for a in self._node[2]))
        if tag == "lam":
            var, body = self._node[1], self._node[2]
            var, inner = _rebind(var, terms, schema, set(body._names or ()) | _names_of(self))
            new_body = body._subst(inner, schema)
            return Term(("lam", var, new_body), Fun(var.sort, new_body.sort))
        return to_term(_replace(self._node[1], dict(terms), dict(schema)))

    def to_json(self, scope: Sequence["Term"] = ()) -> list[Any]:
        """Kernel encoding with de Bruijn indices; `scope` lists the variables in scope,
        innermost last (kernel-spec §13.3, §19.3)."""
        tag = self._node[0]
        if tag == "var":
            return ["var", _index(self, scope)]
        if tag == "app":
            const, args = self._node[1], self._node[2]
            return ["app", const.name, [a.to_json(scope) for a in args]]
        if tag == "papp":
            const, args, types = self._node[1], self._node[2], self._node[3]
            return [
                "papp",
                const.name,
                [type_json(ty) for ty in types],
                [a.to_json(scope) for a in args],
            ]
        if tag == "call":
            return ["call", _index(self._node[1], scope), [a.to_json(scope) for a in self._node[2]]]
        if tag == "lam":
            var, body = self._node[1], self._node[2]
            return ["lam", type_json(var.sort), body.to_json((*scope, var))]
        return self._node[1].to_json(scope)

    def _alpha_key(self) -> Any:
        if self._key is None:
            object.__setattr__(self, "_key", _term_key(self, ()))
        return self._key

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Term):
            return NotImplemented
        if self is other:
            return True
        if self._binds or other._binds:
            return bool(self.sort == other.sort and self._alpha_key() == other._alpha_key())
        return self._node == other._node and self.sort == other.sort

    def __hash__(self) -> int:
        if self._binds:
            return hash(self._alpha_key())
        return hash((self._node, self.sort))

    def __bool__(self) -> bool:
        raise AxwTypeError("a Term has no truth value")

    # Arithmetic notation (language-spec §23): the operations of the term's number sort,
    # registered by its library. `==` stays structural equality.

    def __add__(self, other: object) -> Any:
        from axiomweave.language.notation import binary

        return binary("add", self, other)

    def __radd__(self, other: object) -> Any:
        from axiomweave.language.notation import binary, coerce

        return binary("add", coerce(other, self.sort), self)

    def __sub__(self, other: object) -> Any:
        from axiomweave.language.notation import subtract

        return subtract(self, other)

    def __rsub__(self, other: object) -> Any:
        from axiomweave.language.notation import coerce, subtract

        return subtract(coerce(other, self.sort), self)

    def __mul__(self, other: object) -> Any:
        from axiomweave.language.notation import binary

        return binary("mul", self, other)

    def __rmul__(self, other: object) -> Any:
        from axiomweave.language.notation import binary, coerce

        return binary("mul", coerce(other, self.sort), self)

    def __neg__(self) -> Any:
        from axiomweave.language.notation import _operation

        return _operation(self.sort, "neg")(self)

    def __pow__(self, exponent: object) -> Any:
        from axiomweave.language.notation import power

        return power(self, exponent)

    def __lt__(self, other: object) -> Any:
        from axiomweave.language.notation import binary

        return binary("lt", self, other)

    def __le__(self, other: object) -> Any:
        from axiomweave.language.notation import binary

        return binary("le", self, other)

    def __gt__(self, other: object) -> Any:
        from axiomweave.language.notation import binary, coerce

        return binary("lt", coerce(other, self.sort), self)

    def __ge__(self, other: object) -> Any:
        from axiomweave.language.notation import binary, coerce

        return binary("le", coerce(other, self.sort), self)

    def _repr_latex_(self) -> str | None:
        """Notebook math (tooling-spec §5.2)."""
        from axiomweave.language.latex import term

        try:
            return f"${term(self)}$"
        except Exception:  # noqa: BLE001 - display must not fail; plain text instead
            return None

    def __str__(self) -> str:
        tag = self._node[0]
        if tag == "var":
            return self.name
        if tag == "prop":
            text, prec = self._node[1]._format()
            return text if prec >= _ATOMIC_PRECEDENCE else f"({text})"
        if tag == "lam":
            var, body = self._node[1], self._node[2]
            return f"(λ{var.name}:{var.sort}. {body})"
        if tag == "papp":
            head = self._node[1].short
            types = ", ".join(str(t) for t in self._node[3])
            args = self._node[2]
            if not args:
                return f"{head}[{types}]"
            return f"{head}[{types}]({', '.join(str(a) for a in args)})"
        head = self._node[1].short if tag == "app" else self._node[1].name
        args = self._node[2]
        if not args:
            return str(head)
        return f"{head}({', '.join(str(a) for a in args)})"

    def __repr__(self) -> str:
        if self.is_var:
            return f"Var({self.name!r}, {self.sort.short})"
        if self._node[0] == "lam":
            return f"Lam({self._node[1]!r}, {self._node[2]!r})"
        return f"<Term {self}: {self.sort.short}>"


def _index(var: Term, scope: Sequence[Term]) -> int:
    for depth, bound in enumerate(reversed(scope)):
        if bound.name == var.name:
            if bound.sort != var.sort:
                raise AxwTypeError(
                    f"variable {var.name} has sort {var.sort}, bound with {bound.sort}"
                )
            return depth
    raise ScopeError(f"variable {var.name} is not in scope")


def _names_of(thing: "Term | Prop") -> set[str]:
    return set(thing._names or ())


def term_var(name: str, sort: Sort) -> Term:
    """A variable as a `Term`, whatever its type (internal; `Var` wraps Prop-typed ones)."""
    return Term(("var", name), sort)


def _result_sort(sort: Sort, count: int) -> Sort:
    for _ in range(count):
        if not isinstance(sort, Fun):
            raise AxwTypeError(f"a term of type {sort} is not a function")
        sort = sort.codomain
    return sort


def apply_term(head: Term, args: tuple[Term, ...]) -> Term:
    """Apply a β-normal function term to arguments, reducing λ heads (hereditary
    substitution, logic-spec §18.5)."""
    while args:
        tag = head._node[0]
        if tag == "var":
            return Term(("call", head, args), _result_sort(head.sort, len(args)))
        if tag == "call":
            whole = (*head._node[2], *args)
            return Term(("call", head._node[1], whole), _result_sort(head.sort, len(args)))
        if tag == "app":
            whole = (*head._node[2], *args)
            return Term(("app", head._node[1], whole), _result_sort(head.sort, len(args)))
        if tag == "papp":
            whole = (*head._node[2], *args)
            return Term(
                ("papp", head._node[1], whole, head._node[3]), _result_sort(head.sort, len(args))
            )
        if tag != "lam":
            raise AxwTypeError(f"{head} is not a function")
        var, body = head._node[1], head._node[2]
        head = body._replace({var.key: args[0]})
        args = args[1:]
    return head


def to_term(value: object) -> Term:
    """A term, or a proposition as a term of type Prop (language-spec §18.3)."""
    if isinstance(value, Term):
        return value
    if isinstance(value, Prop):
        if value.tag == "term":
            inner: Term = value._node[1]
            return inner
        return Term(("prop", value), PROP_TYPE)
    raise AxwTypeError(f"expected a Term or a Prop, got {type(value).__name__}")


def to_expr(term: Term) -> "Term | Prop":
    """A term of type Prop as a proposition; other terms unchanged."""
    if term.sort != PROP_TYPE:
        return term
    if term._node[0] == "prop":
        prop: Prop = term._node[1]
        return prop
    return Prop(("term", term))


def _as_prop(term: Term) -> "Prop":
    result = to_expr(term)
    if not isinstance(result, Prop):
        raise AxwTypeError(f"{term} of type {term.sort} is not a proposition")
    return result


def Var(name: str, sort: object) -> Any:
    """The variable `name` of type `sort` (language-spec §12.3, §18.3): a `Term`, or a
    `Prop` when the type is `Prop`."""
    if not is_local_name(name):
        raise AxwTypeError(f"invalid variable name {name!r}")
    if not isinstance(sort, Sort) and sort is not Prop:
        raise AxwTypeError(f"Var expects a Sort, got {type(sort).__name__}")
    return to_expr(term_var(name, as_type(sort)))


def _binder_var(value: object, where: str) -> Term:
    """The variable of a binder: a `Var` term, or a Prop-typed `Var`."""
    if isinstance(value, Prop) and value.tag == "term" and value._node[1].is_var:
        inner: Term = value._node[1]
        return inner
    if isinstance(value, Term) and value.is_var:
        return value
    raise AxwTypeError(f"{where} binds variables made with Var, got {value!r}")


def Lam(variables: object, body: object) -> Term:
    """λx. body; a list of variables nests the abstractions (language-spec §18.3)."""
    items = list(variables) if isinstance(variables, list | tuple) else [variables]
    if not items:
        raise AxwTypeError("Lam needs at least one variable")
    result = to_term(body)
    for item in reversed(items):
        var = _binder_var(item, "Lam")
        result = Term(("lam", var, result), Fun(var.sort, result.sort))
    return result


# --- propositions ----------------------------------------------------------------------


class Prop:
    """A proposition. Build it with `Prop.symbol`, the constructors, or operators."""

    __slots__ = ("_free", "_hash", "_key", "_names", "_node", "_schemas")

    _node: tuple[Any, ...]
    _free: frozenset[VarKey]
    _names: dict[str, Sort] | None
    _schemas: frozenset[str]
    _key: Any
    _hash: int | None

    def __init__(self, node: tuple[Any, ...]) -> None:
        object.__setattr__(self, "_node", node)
        tag = node[0]
        free: frozenset[VarKey] = frozenset()
        names: dict[str, Sort] | None = None
        schemas: frozenset[str] = frozenset()
        if tag == "atom":
            schemas = frozenset({node[1]})
        elif tag in ("pvar", "pred"):
            args: tuple[Term, ...] = node[2]
            free = frozenset().union(*(a._free for a in args))
            names = _merge_sorts(*(a._names for a in args))
            schemas = frozenset().union(*(a._schemas for a in args))
            if tag == "pvar":
                schemas = schemas | {node[1]}
        elif tag in _BINARY or tag == "eq":
            left, right = node[1], node[2]
            free = left._free | right._free
            names = _merge_sorts(left._names, right._names)
            schemas = left._schemas | right._schemas
        elif tag in _QUANTIFIERS:
            var, body = node[1], node[2]
            free = body._free - {var.key}
            names = _merge_sorts({var.name: var.sort}, body._names)
            schemas = body._schemas
        elif tag == "term":
            term: Term = node[1]
            free, names, schemas = term._free, term._names, term._schemas
        object.__setattr__(self, "_free", free)
        object.__setattr__(self, "_names", names)
        object.__setattr__(self, "_schemas", schemas)
        object.__setattr__(self, "_key", None)
        object.__setattr__(self, "_hash", None)

    def __setattr__(self, name: str, value: object) -> NoReturn:
        raise AttributeError("Prop is immutable")

    @staticmethod
    def symbol(name: str, *sorts: object) -> "Any":
        """The atom `name`, or with argument types a schematic predicate symbol."""
        if not is_local_name(name):
            raise AxwTypeError(f"invalid atom name {name!r}")
        if not sorts:
            return Prop(("atom", name))
        types: list[Sort] = []
        for sort in sorts:
            if not isinstance(sort, Sort) and sort is not Prop:
                raise AxwTypeError(f"Prop.symbol expects Sort arguments, got {sort!r}")
            types.append(as_type(sort))
        return PredicateSymbol(name, tuple(types))

    # structure

    @property
    def tag(self) -> str:
        """One of "atom", "false", "and", "or", "imp", "pvar", "pred", "forall", "exists",
        "eq", and in fragment L4 "term" (a Prop-typed variable or application)."""
        tag: str = self._node[0]
        return tag

    @property
    def is_atom(self) -> bool:
        return self.tag == "atom"

    @property
    def name(self) -> str:
        if self.tag not in ("atom", "pvar"):
            raise AttributeError("only schematic variables have a name")
        name: str = self._node[1]
        return name

    @property
    def left(self) -> "Prop":
        return self._child(1)

    @property
    def right(self) -> "Prop":
        return self._child(2)

    def _child(self, index: int) -> "Prop":
        if self.tag not in _BINARY:
            raise AttributeError(f"{self.tag} has no operands")
        child: Prop = self._node[index]
        return child

    @property
    def var(self) -> Term:
        """The bound variable of a quantifier."""
        if self.tag not in _QUANTIFIERS:
            raise AttributeError(f"{self.tag} has no bound variable")
        var: Term = self._node[1]
        return var

    @property
    def body(self) -> "Prop":
        if self.tag not in _QUANTIFIERS:
            raise AttributeError(f"{self.tag} has no body")
        body: Prop = self._node[2]
        return body

    @property
    def args(self) -> tuple[Term, ...]:
        if self.tag not in ("pvar", "pred"):
            raise AttributeError(f"{self.tag} has no arguments")
        args: tuple[Term, ...] = self._node[2]
        return args

    @property
    def sides(self) -> tuple[Term, Term]:
        """The two terms of an equality."""
        if self.tag != "eq":
            raise AttributeError(f"{self.tag} is not an equality")
        return self._node[1], self._node[2]

    @property
    def term(self) -> Term:
        """The Prop-typed variable or application of a "term" proposition."""
        if self.tag != "term":
            raise AttributeError(f"{self.tag} is not a Prop-typed term")
        term: Term = self._node[1]
        return term

    def atoms(self) -> frozenset[str]:
        """Names of the schematic variables (atoms and predicate symbols) in this proposition."""
        return self._schemas

    def free_vars(self) -> frozenset[VarKey]:
        """(name, sort name) of the free individual variables."""
        return self._free

    def var_names(self) -> frozenset[str]:
        """Names of all individual variables, free or bound."""
        return frozenset(self._names or ())

    def var_sorts(self) -> dict[str, Sort]:
        """Sort of every individual variable name, free or bound."""
        return dict(self._names or {})

    def terms(self) -> tuple[Term, ...]:
        """The terms directly inside this proposition (arguments, equality sides)."""
        tag = self.tag
        if tag in ("pvar", "pred"):
            return self.args
        if tag == "eq":
            return self.sides
        if tag == "term":
            return (self.term,)
        return ()

    def subprops(self) -> Iterator["Prop"]:
        """This proposition and every proposition inside it, also inside terms."""
        stack: list[Prop | Term] = [self]
        while stack:
            item = stack.pop()
            if isinstance(item, Term):
                if item.tag == "prop":
                    stack.append(item._node[1])
                else:
                    stack.extend(item.children())
                continue
            yield item
            tag = item.tag
            if tag in _BINARY:
                stack += [item.right, item.left]
            elif tag in _QUANTIFIERS:
                stack.append(item.body)
            stack.extend(item.terms())

    def is_higher_order(self) -> bool:
        """True if the proposition uses a fragment L4 construct (language-spec §18.7)."""
        for p in self.subprops():
            if p.tag == "term":
                return True
            if p.tag in _QUANTIFIERS and is_higher_type(p.var.sort):
                return True
            if any(t.is_higher_order() for t in p.terms()):
                return True
        return False

    def is_l5(self) -> bool:
        """True if the proposition uses a fragment L5 construct (TypeApp or papp)."""
        for p in self.subprops():
            if p.tag in _QUANTIFIERS and is_l5_type(p.var.sort):
                return True
            if any(t.is_l5() for t in p.terms()):
                return True
        return False

    def signature(self) -> dict[str, tuple[Sort, ...]]:
        """Argument sorts of each schematic variable; raises if a name has two."""
        result: dict[str, tuple[Sort, ...]] = {}
        for p in self.subprops():
            if p.tag in ("atom", "pvar"):
                sorts = tuple(a.sort for a in p.args) if p.tag == "pvar" else ()
                previous = result.setdefault(p.name, sorts)
                if previous != sorts:
                    raise AxwTypeError(f"schematic variable {p.name!r} is used with two arities")
        return result

    def symbols(self) -> tuple[set[Sort], set[Const]]:
        """Sorts and constants this proposition mentions."""
        sorts: set[Sort] = set()
        consts: set[Const] = set()

        def term(t: Term) -> None:
            sorts.update(base_sorts(t.sort))
            if t.tag == "app":
                consts.add(t._node[1])
            elif t.tag == "papp":
                consts.add(t._node[1])
                for ty in t._node[3]:
                    sorts.update(base_sorts(ty))
            elif t.tag == "lam":
                sorts.update(base_sorts(t._node[1].sort))
            if t.tag != "prop":
                for a in t.children():
                    term(a)

        for p in self.subprops():
            if p.tag == "pred":
                consts.add(p._node[1])
            elif p.tag in _QUANTIFIERS:
                sorts.update(base_sorts(p.var.sort))
            for t in p.terms():
                term(t)
        return sorts, consts

    # substitution

    def sort_params(self) -> tuple["SortParam", ...]:
        """Sort parameters mentioned by the proposition, in order of first occurrence."""
        found: list[SortParam] = []

        def sort(s: Sort) -> None:
            for b in base_sorts(s):
                if isinstance(b, SortParam) and b not in found:
                    found.append(b)

        def term(t: Term) -> None:
            sort(t.sort)
            tag = t._node[0]
            if tag == "papp":
                for ty in t._node[3]:
                    sort(ty)
                for a in t._node[2]:
                    term(a)
            elif tag in ("app", "call"):
                for a in t.children():
                    term(a)
            elif tag == "lam":
                term(t._node[1])
                term(t._node[2])
            elif tag == "prop":
                go(t._node[1])

        def go(p: Prop) -> None:
            tag = p.tag
            if tag in ("pvar", "pred"):
                for a in p.args:
                    term(a)
            elif tag == "eq":
                for side in p.sides:
                    term(side)
            elif tag == "term":
                term(p.term)
            elif tag in _QUANTIFIERS:
                term(p.var)
                go(p.body)
            elif tag in _BINARY:
                go(p.left)
                go(p.right)

        go(self)
        return tuple(found)

    def rename_sorts(self, mapping: Mapping[str, Sort]) -> "Prop":
        """Replace sort parameters by sorts, in L4 by any types (language-spec §15.3)."""

        def term(t: Term) -> Term:
            node = t._node
            tag = node[0]
            if tag == "var":
                new = rename_type(t.sort, mapping)
                return t if new == t.sort else term_var(node[1], new)
            if tag == "app":
                return Term(
                    ("app", node[1], tuple(term(a) for a in node[2])), rename_type(t.sort, mapping)
                )
            if tag == "papp":
                types = tuple(rename_type(ty, mapping) for ty in node[3])
                return Term(
                    ("papp", node[1], tuple(term(a) for a in node[2]), types),
                    rename_type(t.sort, mapping),
                )
            if tag == "call":
                head = term(node[1])
                return Term(
                    ("call", head, tuple(term(a) for a in node[2])), rename_type(t.sort, mapping)
                )
            if tag == "lam":
                var, body = term(node[1]), term(node[2])
                return Term(("lam", var, body), Fun(var.sort, body.sort))
            return to_term(go(node[1]))

        def go(p: Prop) -> Prop:
            tag = p.tag
            node = p._node
            if tag in ("pvar", "pred"):
                return Prop((tag, node[1], tuple(term(a) for a in node[2])))
            if tag == "eq":
                return Prop(("eq", term(node[1]), term(node[2])))
            if tag == "term":
                return _as_prop(term(node[1]))
            if tag in _QUANTIFIERS:
                return Prop((tag, term(node[1]), go(node[2])))
            if tag in _BINARY:
                return Prop((tag, go(node[1]), go(node[2])))
            return p

        return go(self) if mapping else self

    def substitute(self, mapping: Mapping[str, "Prop"]) -> "Prop":
        """Simultaneously replace atoms by propositions (logic-spec §6.1)."""
        return self.instantiate({name: ((), prop) for name, prop in mapping.items()})

    def instantiate(self, schema: Mapping[str, SchemaValue]) -> "Prop":
        """Simultaneous schematic substitution with capture avoidance (logic-spec §12.6)."""
        return _substitute(self, {}, dict(schema))

    def subst_var(self, var: Term, term: Term) -> "Prop":
        """Capture-avoiding substitution of `term` for the free variable `var`."""
        return _substitute(self, {var.key: term}, {})

    def subst_vars(self, pairs: Iterable[tuple[Term, Term]]) -> "Prop":
        """Simultaneous capture-avoiding substitution of terms for free variables:
        (a, b), (b, a) swaps a and b (repeated `subst_var` would not)."""
        return _substitute(self, {var.key: term for var, term in pairs}, {})

    def abstract(self, term: Term, var: Term) -> "Prop":
        """Replace every free occurrence of `term` by the variable `var`
        (language-spec §13.3). `var` must not occur free in this proposition; bound
        variables named like `var` are renamed first, so that `var` is not captured."""
        names = self._names or {}
        if var.name in names and var.key not in self._free:
            avoid = set(names) | _names_of(term) | {var.name}
            renamed = _rename_bound(self, {var.name}, avoid)
            assert isinstance(renamed, Prop)
            return _abstract(renamed, term, var)
        return _abstract(self, term, var)

    def contains(self, term: Term) -> bool:
        """True if `term` has a free occurrence in this proposition."""
        avoid = self.var_names() | {n for n, _ in term._free}
        probe = term_var(_fresh_name("occ", avoid), term.sort)
        return probe.key in self.abstract(term, probe)._free

    def open(self, var: Term) -> "Prop":
        """The body of a quantifier with its bound variable replaced by `var`."""
        return self.body.subst_var(self.var, var)

    # kernel encoding

    def to_json(self, scope: Sequence[Term] = ()) -> list[Any]:
        """Kernel encoding (kernel-spec §4, §13.3, §19.3); `scope` lists the variables in
        scope, innermost last."""
        tag = self.tag
        if tag == "atom":
            return ["atom", self.name]
        if tag == "false":
            return ["false"]
        if tag in ("pvar", "pred"):
            name = self.name if tag == "pvar" else self._node[1].name
            return [tag, name, [a.to_json(scope) for a in self.args]]
        if tag == "eq":
            left, right = self.sides
            return ["eq", left.to_json(scope), right.to_json(scope)]
        if tag == "term":
            return self.term.to_json(scope)
        if tag in _QUANTIFIERS:
            return [tag, type_json(self.var.sort), self.body.to_json((*scope, self.var))]
        return [tag, self.left.to_json(scope), self.right.to_json(scope)]

    # Python protocol

    def _alpha_key(self, bound: tuple[VarKey, ...] = ()) -> Any:
        """A key equal for α-equivalent propositions; bound variables become indices."""
        if not bound or not (self._free & set(bound)):
            if self._key is None:
                object.__setattr__(self, "_key", self._compute_key(()))
            return self._key
        return self._compute_key(bound)

    def _compute_key(self, bound: tuple[VarKey, ...]) -> Any:
        tag = self.tag
        if tag in ("atom", "false"):
            return self._node
        if tag in ("pvar", "pred"):
            head = self.name if tag == "pvar" else self._node[1].name
            return (tag, head, tuple(_term_key(a, bound) for a in self.args))
        if tag == "eq":
            return ("eq", *(_term_key(a, bound) for a in self.sides))
        if tag == "term":
            return ("term", _term_key(self.term, bound))
        if tag in _QUANTIFIERS:
            return (tag, self.var.sort.name, self.body._alpha_key((*bound, self.var.key)))
        return (tag, self.left._alpha_key(bound), self.right._alpha_key(bound))

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Prop):
            return NotImplemented
        if self is other:
            return True
        return bool(self._alpha_key() == other._alpha_key())

    def __hash__(self) -> int:
        if self._hash is None:
            object.__setattr__(self, "_hash", hash(self._alpha_key()))
        assert self._hash is not None
        return self._hash

    def __bool__(self) -> bool:
        raise AxwTypeError(
            "a Prop has no truth value; use &, |, >>, ~ or And/Or/Implies/Not, "
            "not Python's and/or/not/if"
        )

    def __and__(self, other: object) -> "Prop":
        return Prop(("and", self, other)) if isinstance(other, Prop) else NotImplemented

    def __or__(self, other: object) -> "Prop":
        return Prop(("or", self, other)) if isinstance(other, Prop) else NotImplemented

    def __rshift__(self, other: object) -> "Prop":
        return Prop(("imp", self, other)) if isinstance(other, Prop) else NotImplemented

    def __invert__(self) -> "Prop":
        return Not(self)

    def __call__(self, *args: "Term | Prop") -> "Term | Prop":
        """A Prop-typed variable is not a function; this gives a clear error."""
        raise AxwTypeError(f"{self} is a proposition, not a function")

    def _repr_latex_(self) -> str | None:
        """Notebook math (tooling-spec §5.2)."""
        from axiomweave.language.latex import prop

        try:
            return f"${prop(self)}$"
        except Exception:  # noqa: BLE001 - display must not fail; plain text instead
            return None

    def __str__(self) -> str:
        return self._format()[0]

    def _format(self) -> tuple[str, int]:
        tag = self.tag
        if tag == "atom":
            return self.name, _ATOMIC_PRECEDENCE
        if tag == "false":
            return "⊥", _ATOMIC_PRECEDENCE
        if tag == "term":
            return str(self.term), _ATOMIC_PRECEDENCE
        if tag in ("pvar", "pred"):
            head = self.name if tag == "pvar" else self._node[1].short
            if not self.args:
                return head, _ATOMIC_PRECEDENCE
            return f"{head}({', '.join(str(a) for a in self.args)})", _ATOMIC_PRECEDENCE
        if tag == "eq":
            lhs, rhs = self.sides
            return f"{lhs} = {rhs}", _ATOMIC_PRECEDENCE
        if tag in _QUANTIFIERS:
            symbol = "∀" if tag == "forall" else "∃"
            body = self.body._format()[0]
            return f"{symbol}{self.var.name}:{self.var.sort}. {body}", _QUANTIFIER_PRECEDENCE
        prec = _PRECEDENCE[tag]
        left, left_prec = self.left._format()
        right, right_prec = self.right._format()
        if left_prec <= prec:
            left = f"({left})"
        # `→` is right-associative; `∧`/`∨` chains are always parenthesized.
        if right_prec < prec or (right_prec == prec and tag != "imp"):
            right = f"({right})"
        return f"{left} {_SYMBOL[tag]} {right}", prec

    def __repr__(self) -> str:
        tag = self.tag
        if tag == "atom":
            return f"Prop.symbol({self.name!r})"
        if tag == "false":
            return "Falsehood"
        if tag in _BINARY:
            return f"{_CONSTRUCTOR[tag]}({self.left!r}, {self.right!r})"
        if tag in _QUANTIFIERS:
            constructor = "ForAll" if tag == "forall" else "Exists"
            return f"{constructor}({self.var!r}, {self.body!r})"
        if tag == "eq":
            left, right = self.sides
            return f"Eq({left!r}, {right!r})"
        if tag == "term" and self.term.is_var:
            return f"Var({self.term.name!r}, Prop)"
        return f"<Prop {self}>"


def _term_key(term: Term, bound: tuple[VarKey, ...]) -> Any:
    tag = term._node[0]
    if tag == "var":
        key = term.key
        for depth in range(len(bound) - 1, -1, -1):
            if bound[depth] == key:
                return ("b", len(bound) - 1 - depth)
        return ("f", *key)
    if tag == "app":
        return ("app", term._node[1].name, tuple(_term_key(a, bound) for a in term._node[2]))
    if tag == "papp":
        types = tuple(ty.name for ty in term._node[3])
        return (
            "papp",
            term._node[1].name,
            types,
            tuple(_term_key(a, bound) for a in term._node[2]),
        )
    if tag == "call":
        head = _term_key(term._node[1], bound)
        return ("call", head, tuple(_term_key(a, bound) for a in term._node[2]))
    if tag == "lam":
        var, body = term._node[1], term._node[2]
        return ("lam", var.sort.name, _term_key(body, (*bound, var.key)))
    return ("prop", term._node[1]._alpha_key(bound))


def _fresh_name(base: str, avoid: Iterable[str]) -> str:
    taken = set(avoid)
    stem = base.rstrip("0123456789") or base
    n = 1
    while f"{stem}{n}" in taken:
        n += 1
    return f"{stem}{n}"


def _rebind(
    var: Term,
    terms: Mapping[VarKey, Term],
    schema: Mapping[str, SchemaValue],
    avoid: set[str],
) -> tuple[Term, dict[VarKey, Term]]:
    """The bound variable of a binder under a substitution, renamed if it would capture
    a free variable of an incoming term, and the substitution to use inside."""
    inner = {k: t for k, t in terms.items() if k != var.key}
    incoming: set[str] = set()
    for t in inner.values():
        incoming |= {name for name, _ in t._free}
    for params, value in schema.values():
        param_keys = {p.key for p in params}
        incoming |= {name for name, s in value._free if (name, s) not in param_keys}
    if var.name in incoming:
        renamed = term_var(_fresh_name(var.name, incoming | avoid), var.sort)
        inner[var.key] = renamed
        var = renamed
    return var, inner


def _replace(prop: Prop, terms: dict[VarKey, Term], schema: dict[str, SchemaValue]) -> Prop:
    """Simultaneous capture-avoiding substitution of free variables and schematic variables."""
    touches_terms = bool(terms) and bool(prop._free & terms.keys())
    touches_schema = bool(schema) and bool(prop._schemas & schema.keys())
    if not (touches_terms or touches_schema):
        return prop
    tag = prop.tag
    if tag == "atom":
        return schema[prop.name][1]
    if tag in ("pvar", "pred"):
        args = tuple(a._subst(terms, schema) for a in prop.args)
        if tag == "pvar" and prop.name in schema:
            params, body = schema[prop.name]
            return _substitute(body, {p.key: a for p, a in zip(params, args, strict=True)}, {})
        return Prop((tag, prop._node[1], args))
    if tag in _BINARY:
        return Prop((tag, _replace(prop.left, terms, schema), _replace(prop.right, terms, schema)))
    if tag == "eq":
        left, right = prop.sides
        return Prop(("eq", left._subst(terms, schema), right._subst(terms, schema)))
    if tag == "term":
        return _as_prop(prop.term._subst(terms, schema))
    # quantifier
    avoid = prop.body.var_names() | {name for name, _ in prop._free}
    var, inner = _rebind(prop.var, terms, schema, set(avoid))
    return Prop((tag, var, _replace(prop.body, inner, schema)))


def _substitute(prop: Prop, terms: dict[VarKey, Term], schema: dict[str, SchemaValue]) -> Prop:
    """`_replace`; if a variable name would get two sorts, bound variables are renamed
    first and the substitution is repeated (successful substitutions are unchanged)."""
    try:
        return _replace(prop, terms, schema)
    except NameSortError:
        target, terms, schema = _untangle(prop, terms, schema)
        assert isinstance(target, Prop)
        return _replace(target, terms, schema)


def _untangle(
    target: "Prop | Term", terms: dict[VarKey, Term], schema: dict[str, SchemaValue]
) -> tuple["Prop | Term", dict[VarKey, Term], dict[str, SchemaValue]]:
    """Rename bound variables so that no variable name has two sorts after substituting
    `terms` and `schema` into `target` (a name has one sort in a whole proposition,
    language-spec §12.3). The target's binders are renamed first; a clash with a free
    variable of the target is resolved by renaming the binders of the incoming values."""
    values: list[Prop | Term] = [*terms.values(), *(body for _, body in schema.values())]
    names = target._names or {}
    clash = {
        name
        for value in values
        for name, sort in (value._names or {}).items()
        if name in names and names[name] != sort
    }
    if not clash:
        return target, terms, schema
    avoid = set(names) | {name for value in values for name in (value._names or {})}
    target = _rename_bound(target, clash, avoid)
    free = {name for name, _ in target._free} & clash
    if free:
        terms = {key: _rename_bound(t, free, avoid) for key, t in terms.items()}  # type: ignore[misc]
        schema = {
            key: (params, _rename_bound(body, free - {p.name for p in params}, avoid))  # type: ignore[misc]
            for key, (params, body) in schema.items()
        }
    return target, terms, schema


def _rename_bound(expr: "Prop | Term", names: set[str], avoid: set[str]) -> "Prop | Term":
    """`expr` with every bound variable named in `names` renamed to a fresh name (added to
    `avoid`). Free variables are left alone."""
    if not set(expr._names or ()) & names:
        return expr
    if isinstance(expr, Term):
        tag = expr._node[0]
        if tag == "var":
            return expr
        if tag == "app":
            args = tuple(_rename_bound(a, names, avoid) for a in expr._node[2])
            return Term(("app", expr._node[1], args), expr.sort)
        if tag == "papp":
            args = tuple(_rename_bound(a, names, avoid) for a in expr._node[2])
            return Term(("papp", expr._node[1], args, expr._node[3]), expr.sort)
        if tag == "call":
            head = _rename_bound(expr._node[1], names, avoid)
            args = tuple(_rename_bound(a, names, avoid) for a in expr._node[2])
            return apply_term(head, args)  # type: ignore[arg-type]
        if tag == "lam":
            var, body = _rename_binder(expr._node[1], expr._node[2], names, avoid)
            return Term(("lam", var, body), expr.sort)
        return to_term(_rename_bound(expr._node[1], names, avoid))
    tag = expr.tag
    if tag in ("atom", "false"):
        return expr
    if tag in ("pvar", "pred"):
        args = tuple(_rename_bound(a, names, avoid) for a in expr.args)
        return Prop((tag, expr._node[1], args))
    if tag == "eq":
        left, right = expr.sides
        return Prop(("eq", _rename_bound(left, names, avoid), _rename_bound(right, names, avoid)))
    if tag == "term":
        return _as_prop(_rename_bound(expr.term, names, avoid))  # type: ignore[arg-type]
    if tag in _BINARY:
        first = _rename_bound(expr.left, names, avoid)
        return Prop((tag, first, _rename_bound(expr.right, names, avoid)))
    var, body = _rename_binder(expr.var, expr.body, names, avoid)
    return Prop((tag, var, body))


def _rename_binder(var: Term, body: Any, names: set[str], avoid: set[str]) -> tuple[Term, Any]:
    if var.name in names:
        fresh = term_var(_fresh_name(var.name, avoid), var.sort)
        avoid.add(fresh.name)
        if isinstance(body, Term):
            body = body._subst({var.key: fresh}, {})
        else:
            body = _replace(body, {var.key: fresh}, {})
        var = fresh
    return var, _rename_bound(body, names, avoid)


def _abstract(prop: Prop, term: Term, var: Term) -> Prop:
    """Replace the free occurrences of `term` in `prop` by `var` (no capture: occurrences
    under a binder of one of `term`'s variables are not free)."""
    tag = prop.tag
    if tag in ("atom", "false"):
        return prop
    if tag in ("pvar", "pred"):
        return Prop((tag, prop._node[1], tuple(a._abstract(term, var) for a in prop.args)))
    if tag == "eq":
        left, right = prop.sides
        return Prop(("eq", left._abstract(term, var), right._abstract(term, var)))
    if tag == "term":
        return _as_prop(prop.term._abstract(term, var))
    if tag in _BINARY:
        return Prop((tag, _abstract(prop.left, term, var), _abstract(prop.right, term, var)))
    if prop.var.key in term._free:
        return prop  # the term's variable is rebound below: no free occurrences
    return Prop((tag, prop.var, _abstract(prop.body, term, var)))


def _require(value: object, where: str) -> Prop:
    if isinstance(value, Term) and value.sort == PROP_TYPE:
        return _as_prop(value)
    if not isinstance(value, Prop):
        raise AxwTypeError(f"{where} expects Prop arguments, got {type(value).__name__}")
    return value


Falsehood = Prop(("false",))


def And(a: Prop, b: Prop) -> Prop:
    return Prop(("and", _require(a, "And"), _require(b, "And")))


def Or(a: Prop, b: Prop) -> Prop:
    return Prop(("or", _require(a, "Or"), _require(b, "Or")))


def Implies(*parts: Prop) -> Prop:
    """Right-associative implication: Implies(A, B, C) is A → (B → C)."""
    if len(parts) < 2:
        raise AxwTypeError("Implies expects at least two arguments")
    result = _require(parts[-1], "Implies")
    for part in reversed(parts[:-1]):
        result = Prop(("imp", _require(part, "Implies"), result))
    return result


def Not(a: Prop) -> Prop:
    """¬A, expanded to A → ⊥."""
    return Prop(("imp", _require(a, "Not"), Falsehood))


def Iff(a: Prop, b: Prop) -> Prop:
    """A ↔ B, expanded to (A → B) ∧ (B → A)."""
    a, b = _require(a, "Iff"), _require(b, "Iff")
    return Prop(("and", Prop(("imp", a, b)), Prop(("imp", b, a))))


Truth = Prop(("imp", Falsehood, Falsehood))
"""⊤, expanded to ⊥ → ⊥."""


def Eq(left: "Term | Prop", right: "Term | Prop") -> Prop:
    """The equality left = right between terms of one sort (language-spec §13.2); in L4
    between terms of any one type, propositions included (language-spec §18.4)."""
    sides = []
    for side in (left, right):
        if not isinstance(side, Term | Prop):
            raise AxwTypeError(f"Eq expects Term arguments, got {type(side).__name__}")
        sides.append(to_term(side))
    if sides[0].sort != sides[1].sort:
        raise AxwTypeError(f"Eq needs terms of one sort, got {sides[0].sort} and {sides[1].sort}")
    return Prop(("eq", sides[0], sides[1]))


def Ne(left: Term, right: Term) -> Prop:
    """¬(left = right), expanded to (left = right) → ⊥."""
    return Not(Eq(left, right))


def _quantify(tag: str, variables: object, body: object, where: str) -> Prop:
    items = list(variables) if isinstance(variables, list | tuple) else [variables]
    if not items:
        raise AxwTypeError(f"{where} needs at least one variable")
    result = _require(body, where)
    for item in reversed(items):
        result = Prop((tag, _binder_var(item, where), result))
    return result


def ForAll(variables: object, body: Prop) -> Prop:
    """∀x:S. body; a list of variables nests the quantifiers (language-spec §12.3)."""
    return _quantify("forall", variables, body, "ForAll")


def Exists(variables: object, body: Prop) -> Prop:
    """∃x:S. body; a list of variables nests the quantifiers (language-spec §12.3)."""
    return _quantify("exists", variables, body, "Exists")
