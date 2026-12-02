"""Type definitions and constant specifications of fragment L4T (language-spec §19,
logic-spec §19).

A `TypeDef` is a sort with a representation constant `rep` and the laws T1 (`pred_law`),
T2 (`inj_law`) and T4 (`ctx.lift`). A `Specification` is a constant introduced by a
closed existence theorem; `ctx.thm(handle)` gives its law. The kernel recomputes every
law, so these statements only have to agree with it for a proof to be accepted.
"""

from collections.abc import Callable, Sequence
from typing import Any

from axiomweave.core.expressions import (
    PROP_TYPE,
    Const,
    Eq,
    Exists,
    ForAll,
    Fun,
    Implies,
    Lam,
    Prop,
    Sort,
    SortParam,
    Term,
    Var,
    _fresh_name,
    to_term,
    type_json,
)
from axiomweave.errors import DeclarationError

LAW_AXIOMS = frozenset({"hol.funext", "hol.propext"})  # what the typedef laws depend on


def split_type(sort: Sort) -> tuple[tuple[Sort, ...], Sort]:
    """S1 → … → Sn → ρ as ((S1, …, Sn), ρ)."""
    domain: list[Sort] = []
    while isinstance(sort, Fun):
        domain.append(sort.domain)
        sort = sort.codomain
    return tuple(domain), sort


def check_shape(sort: Sort, where: str) -> tuple[tuple[Sort, ...], Sort]:
    """A type S1 → … → Sn → ρ of declared sorts, ρ a sort or Prop (logic-spec §19.3)."""
    domain, rho = split_type(sort)
    for part in domain:
        if isinstance(part, Fun | SortParam) or part == PROP_TYPE:
            raise DeclarationError(f"{where}: {sort} is not of the form S1 → … → Sn → ρ")
    if isinstance(rho, SortParam):
        raise DeclarationError(f"{where}: sort parameters are not allowed, got {sort}")
    return domain, rho


def _app(head: Any, args: Sequence[Any]) -> Any:
    return head(*args) if args else head


def _closure(variables: Sequence[Any], body: Prop) -> Prop:
    return ForAll(list(variables), body) if variables else body


def _pick(name: str, avoid: set[str]) -> str:
    """`name`, or a fresh variant of it if it is in `avoid`; the result is added to `avoid`."""
    chosen = name if name not in avoid else _fresh_name(name, avoid)
    avoid.add(chosen)
    return chosen


def _curried(args: Sequence[Sort], result: Sort) -> Sort:
    return Fun(*args, result) if args else result


class TypeDef(Sort):
    """A sort defined by `thy.typedef(name, over, pred)` (language-spec §19.1)."""

    __slots__ = ("inj_law", "literal", "over", "pred", "pred_law", "rep_const")

    def __init__(self, name: str, short: str, theory: object, over: Sort, pred: Term) -> None:
        super().__init__(name, short, theory)
        self.over = over
        self.pred = pred
        domain, rho = split_type(over)
        result = None if rho == PROP_TYPE else rho
        self.rep_const = Const(f"{name}.rep", f"{short}.rep", (self, *domain), result, theory)
        t, u = Var("t", self), Var("u", self)  # pred's binders are renamed by substitution
        self.pred_law = TypedefLaw(self, "typedef_pred", ForAll(t, self.holds(self.rep(t))))
        injective = ForAll([t, u], Implies(Eq(self.rep(t), self.rep(u)), Eq(t, u)))
        self.inj_law = TypedefLaw(self, "typedef_inj", injective)
        self.literal: Callable[..., Term] | None = None

    def __call__(self, *args: Any) -> Term:
        """A literal of the type, if its library set `literal` (e.g. `Int(3)`)."""
        if self.literal is None:
            raise DeclarationError(f"{self.short} has no literals")
        return self.literal(*args)

    def __repr__(self) -> str:
        return f"<TypeDef {self.name}>"

    def holds(self, value: Any) -> Prop:
        """P(value), β-reduced."""
        result = self.pred(to_term(value))
        assert isinstance(result, Prop)
        return result

    def rep(self, t: Term) -> Any:
        """rep(t) as a term of the underlying type: λx1 … xn. rep(t, x1, …, xn)."""
        if not isinstance(t, Term) or t.sort != self:
            raise DeclarationError(
                f"{self.short}.rep expects a term of sort {self.short}, got {t!r}"
            )
        domain, _ = split_type(self.over)
        if not domain:
            return self.rep_const(t)
        avoid = {name for name, _ in t.free_vars()} | set(t._names or ())
        xs = []
        for sort in domain:
            name = _fresh_name("x", avoid)
            avoid.add(name)
            xs.append(Var(name, sort))
        return Lam(xs, self.rep_const(t, *xs))

    def lift_law(self, sigmas: Sequence[Sort]) -> Prop:
        """T4 for the types σ1, …, σk: ∀F. (∀s̄. P (F s̄)) → ∃g. ∀s̄. rep (g s̄) = F s̄."""
        # the hypothesis keeps pred's bound names next to g and s̄ of the conclusion
        avoid = set(self.pred._names or ())
        s = [Var(_pick(f"s{i + 1}", avoid), sigma) for i, sigma in enumerate(sigmas)]
        f = Var(_pick("F", avoid), _curried(sigmas, self.over))
        g = Var(_pick("g", avoid), _curried(sigmas, self))
        hypothesis = _closure(s, self.holds(_app(f, s)))
        conclusion = Exists(g, _closure(s, Eq(self.rep(_app(g, s)), _app(f, s))))
        return ForAll(f, Implies(hypothesis, conclusion))

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "typedef",
            "name": self.name,
            "over": type_json(self.over),
            "pred": self.pred.to_json(),
        }


class TypedefLaw:
    """T1 or T2 of a typedef, for `ctx.thm` (language-spec §19.1)."""

    __slots__ = ("rule", "statement", "typedef")

    def __init__(self, typedef: TypeDef, rule: str, statement: Prop) -> None:
        self.typedef = typedef
        self.rule = rule
        self.statement = statement

    @property
    def name(self) -> str:
        return self.typedef.name

    def __repr__(self) -> str:
        return f"<TypedefLaw {self.rule} {self.typedef.name}: {self.statement}>"


class Specification(Const):
    """A constant introduced by `thy.specify(name, theorem)` (language-spec §19.2). It
    builds terms like a constant; `ctx.thm(handle)` gives its law."""

    __slots__ = ("law", "theorem")

    def __init__(
        self,
        name: str,
        short: str,
        args: tuple[Sort, ...],
        result: Sort | None,
        theory: object,
        theorem: Any,
    ) -> None:
        super().__init__(name, short, args, result, theory)
        self.theorem = theorem
        statement: Prop = theorem.statement
        xs = [Var(f"x{i + 1}", sort) for i, sort in enumerate(args)]
        value = Lam(xs, self(*xs)) if xs else to_term(self())
        self.law = statement.body.subst_var(statement.var, value)

    @property
    def statement(self) -> Prop:
        return self.law

    def __repr__(self) -> str:
        return f"<Specification {self.name}: {self.law}>"

    def to_json(self, exists_hash: str = "") -> dict[str, Any]:
        return {
            "kind": "spec",
            "name": self.name,
            "args": [s.name for s in self.args],
            "result": "prop" if self.result is None else self.result.name,
            "exists": self.theorem.name,
            "exists_hash": exists_hash,
        }
