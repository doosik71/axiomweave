"""Inductive datatypes, polymorphic constants and recursors of fragment L5
(logic-spec §20, kernel-spec §21).

A `DataType` declared with `thy.inductive` introduces its constructors and recursor
`D.rec`, together with law handles for I1 (`inj_law`), I2 (`distinct_law`), I3
(`induct_law`) and I4 (`rec_law`). `nat_rec` and its laws `nat_rec_zero_law`,
`nat_rec_succ_law` provide the built-in recursor N of `arith.Nat`.
"""

from collections.abc import Callable, Mapping, Sequence
from typing import Any

from axiomweave.core.expressions import (
    PROP_TYPE,
    And,
    Const,
    Eq,
    Falsehood,
    ForAll,
    Fun,
    Implies,
    Prop,
    Sort,
    SortParam,
    Term,
    TypeApp,
    Var,
    _fresh_name,
    as_type,
    base_sorts,
    rename_type,
    to_expr,
    to_term,
    type_json,
)
from axiomweave.errors import AxwTypeError, DeclarationError

IND_AXIOMS = frozenset({"hol.funext", "hol.propext"})
REC_AXIOMS = IND_AXIOMS | {"hol.choice.unique_choice"}
NAT_REC_AXIOMS = REC_AXIOMS | {"arith.succ_ne_zero", "arith.succ_inj", "arith.induction"}
NAT_REC_NAME = "arith.Nat.rec"


def _curried(args: Sequence[Sort], result: Sort) -> Sort:
    return Fun(*args, result) if args else result


def _closure(variables: Sequence[Term], body: Prop) -> Prop:
    return ForAll(list(variables), body) if variables else body


def _unify_type(
    pattern: Sort, actual: Sort, params: frozenset[str], mapping: dict[str, Sort]
) -> bool:
    if isinstance(pattern, SortParam) and pattern.name in params:
        return mapping.setdefault(pattern.name, actual) == actual
    if isinstance(pattern, Fun) and isinstance(actual, Fun):
        return _unify_type(pattern.domain, actual.domain, params, mapping) and _unify_type(
            pattern.codomain, actual.codomain, params, mapping
        )
    if isinstance(pattern, TypeApp) and isinstance(actual, TypeApp):
        return (
            pattern.datatype == actual.datatype
            and len(pattern.args) == len(actual.args)
            and all(
                _unify_type(a, b, params, mapping)
                for a, b in zip(pattern.args, actual.args, strict=True)
            )
        )
    return pattern == actual


def _apply_poly(
    const: "PolyConst", type_args: tuple[Sort, ...], raw_args: Sequence[object]
) -> "Term | Prop":
    if len(type_args) != len(const.type_params):
        raise AxwTypeError(
            f"{const.short} takes {len(const.type_params)} type arguments, got {len(type_args)}"
        )
    mapping = {p.name: ty for p, ty in zip(const.type_params, type_args, strict=True)}
    expected = tuple(rename_type(a, mapping) for a in const.args)
    if len(raw_args) < len(expected):
        raise AxwTypeError(f"{const.short} takes {len(expected)} arguments, got {len(raw_args)}")
    terms = tuple(to_term(a) for a in raw_args)
    for i, (arg, want) in enumerate(zip(terms[: len(expected)], expected, strict=True)):
        if arg.sort != want:
            raise AxwTypeError(
                f"argument {i} of {const.short} has type {arg.sort}, expected {want}"
            )
    assert const.result is not None
    result = rename_type(const.result, mapping)
    for i, arg in enumerate(terms[len(expected) :], start=len(expected)):
        if not isinstance(result, Fun):
            raise AxwTypeError(f"{const.short} takes {len(expected)} arguments, got {len(terms)}")
        if arg.sort != result.domain:
            raise AxwTypeError(
                f"argument {i} of {const.short} has type {arg.sort}, expected {result.domain}"
            )
        result = result.codomain
    return to_expr(Term(("papp", const, terms, type_args), result))


class PolyConst(Const):
    """A rank-1 polymorphic constant: a constructor of a parameterized datatype, a
    recursor, `arith.Nat.rec` or a polymorphic explicit definition (logic-spec §20).

    Explicit type arguments are given by indexing: `List.nil[Nat]()`,
    `List.cons[Nat](x, xs)`. When all type parameters are determined by the argument
    types, calling directly infers them: `List.cons(x, xs)`, `Prod.pair(a, b)`.
    """

    __slots__ = ("datatype", "type_params")

    def __init__(
        self,
        name: str,
        short: str,
        type_params: tuple[SortParam, ...],
        args: tuple[Sort, ...],
        result: Sort,
        theory: object,
        datatype: "DataType | None" = None,
    ) -> None:
        super().__init__(name, short, args, result, theory)
        self.type_params = type_params
        self.datatype = datatype

    def __getitem__(self, item: object) -> Callable[..., "Term | Prop"]:
        raw = item if isinstance(item, tuple) else (item,)
        type_args = tuple(as_type(t) for t in raw)
        if len(type_args) != len(self.type_params):
            raise AxwTypeError(
                f"{self.short} takes {len(self.type_params)} type arguments, got {len(type_args)}"
            )

        def call(*args: object) -> "Term | Prop":
            return _apply_poly(self, type_args, args)

        return call

    def __call__(self, *args: Any) -> "Term | Prop":
        terms = tuple(to_term(a) for a in args)
        if len(terms) < len(self.args):
            raise AxwTypeError(f"{self.short} takes {len(self.args)} arguments, got {len(terms)}")
        params = frozenset(p.name for p in self.type_params)
        mapping: dict[str, Sort] = {}
        for expected, arg in zip(self.args, terms[: len(self.args)], strict=True):
            if not _unify_type(expected, arg.sort, params, mapping):
                raise AxwTypeError(
                    f"cannot infer type arguments of {self.short} from argument {arg} : {arg.sort}"
                )
        missing = [p.name for p in self.type_params if p.name not in mapping]
        if missing:
            raise AxwTypeError(
                f"cannot infer type parameter(s) {', '.join(missing)} of {self.short}; "
                f"pass them explicitly as {self.short}[...]"
            )
        type_args = tuple(mapping[p.name] for p in self.type_params)
        return _apply_poly(self, type_args, terms)

    def __repr__(self) -> str:
        params = ", ".join(p.name for p in self.type_params)
        return f"<PolyConst {self.name}[{params}]>"


def _result_param(params: Sequence[SortParam]) -> SortParam:
    taken = {p.name for p in params}
    for candidate in ("R", "G", "C"):
        if candidate not in taken:
            return SortParam(candidate)
    return SortParam(_fresh_name("R", taken))


class InductiveLaw:
    """Handle for a law I1 (`ind_inj`), I2 (`ind_distinct`), I3 (`ind_induct`) or I4
    (`ind_rec`) of a `DataType`, for use with `ctx.thm`."""

    __slots__ = ("ctors", "datatype", "param_order", "rule", "statement")

    def __init__(
        self,
        datatype: "DataType",
        rule: str,
        ctors: tuple[int, ...],
        statement: Prop,
        param_order: tuple[str, ...],
    ) -> None:
        self.datatype = datatype
        self.rule = rule
        self.ctors = ctors
        self.statement = statement
        self.param_order = param_order

    @property
    def name(self) -> str:
        return self.datatype.name

    def __repr__(self) -> str:
        return f"<InductiveLaw {self.rule} {self.datatype.name}: {self.statement}>"


class NatRecLaw:
    """Handle for N (`nat_rec`, case 0 or 1) of `arith.Nat`, for use with `ctx.thm`."""

    __slots__ = ("ctor", "param_order", "statement")

    def __init__(self, ctor: int, statement: Prop, param_order: tuple[str, ...]) -> None:
        self.ctor = ctor
        self.statement = statement
        self.param_order = param_order

    @property
    def name(self) -> str:
        return NAT_REC_NAME

    def __repr__(self) -> str:
        return f"<NatRecLaw {self.ctor}: {self.statement}>"


def recursor_arg_types(
    own: Sort, constructors: Sequence[tuple[str, tuple[Sort, ...]]], gamma: Sort
) -> tuple[Sort, ...]:
    """F₁, …, Fₘ of the recursor of a datatype (logic-spec §20.4 I4), for result γ."""
    result: list[Sort] = []
    for _, args in constructors:
        ty: Sort = gamma
        recursive = sum(1 for a in args if a == own)
        for _ in range(recursive):
            ty = Fun(gamma, ty)
        result.append(_curried(args, ty))
    return tuple(result)


class DataType(Sort):
    """An inductive datatype declared with `thy.inductive` (logic-spec §20.3).

    A 0-parameter datatype is a `Sort` directly. A parameterized datatype is applied
    to type arguments by calling it: `List(Nat)`, `Prod(A, B)`.
    """

    __slots__ = (
        "_ctor_map",
        "_ctor_specs",
        "constructors",
        "induct_law",
        "params",
        "rec",
    )

    def __init__(
        self,
        name: str,
        short: str,
        theory: object,
        params: tuple[SortParam, ...],
        ctor_specs: tuple[tuple[str, str, tuple[Sort, ...]], ...],
    ) -> None:
        super().__init__(name, short, theory)
        self.params = params
        self._ctor_specs = ctor_specs  # (full_name, short_name, arg_types)
        own: Sort = TypeApp(self, params) if params else self

        ctors: list[Const] = []
        ctor_map: dict[str, int] = {}
        for i, (full, cshort, args) in enumerate(ctor_specs):
            handle: Const
            if params:
                handle = PolyConst(full, f"{short}.{cshort}", params, args, own, theory, self)
            else:
                handle = Const(full, f"{short}.{cshort}", args, own, theory)
            ctors.append(handle)
            ctor_map[cshort] = i
        self.constructors: tuple[Const, ...] = tuple(ctors)
        self._ctor_map = ctor_map

        gamma = _result_param(params)
        rec_args = (
            *recursor_arg_types(own, [(f, a) for f, _, a in ctor_specs], gamma),
            own,
        )
        self.rec = PolyConst(
            f"{name}.rec",
            f"{short}.rec",
            (*params, gamma),
            rec_args,
            gamma,
            theory,
            self,
        )
        self.induct_law = self._build_induct_law()

    def __getattr__(self, attr: str) -> Any:
        ctor_map = object.__getattribute__(self, "_ctor_map")
        if attr in ctor_map:
            return self.constructors[ctor_map[attr]]
        raise AttributeError(f"{self.short!r} has no constructor {attr!r}")

    def __call__(self, *type_args: object) -> TypeApp:
        if not self.params:
            raise AxwTypeError(f"datatype {self.short} takes no type arguments")
        if len(type_args) != len(self.params):
            raise AxwTypeError(
                f"datatype {self.short} takes {len(self.params)} type arguments, "
                f"got {len(type_args)}"
            )
        return TypeApp(self, type_args)

    def __repr__(self) -> str:
        if self.params:
            p = " ".join(x.name for x in self.params)
            return f"<DataType {self.name} {p}>"
        return f"<DataType {self.name}>"

    def own_type(self) -> Sort:
        return TypeApp(self, self.params) if self.params else self

    def ctor_index(self, ctor: int | str) -> int:
        if isinstance(ctor, str):
            if ctor not in self._ctor_map:
                raise DeclarationError(f"{self.short} has no constructor {ctor!r}")
            return self._ctor_map[ctor]
        if not (0 <= ctor < len(self.constructors)):
            raise DeclarationError(
                f"{self.short} has {len(self.constructors)} constructors, got index {ctor}"
            )
        return ctor

    def _apply_ctor(self, index: int, args: Sequence[Term], type_args: Sequence[Sort]) -> Term:
        handle = self.constructors[index]
        if isinstance(handle, PolyConst):
            res = _apply_poly(handle, tuple(type_args), args)
        else:
            res = handle(*args)
        assert isinstance(res, Term)
        return res

    def _param_names(self) -> tuple[str, ...]:
        return tuple(p.name for p in self.params)

    def inj_law(self, ctor: int | str) -> InductiveLaw:
        """I1: injectivity of constructor `ctor` (must take at least one argument)."""
        idx = self.ctor_index(ctor)
        _, cshort, sigmas = self._ctor_specs[idx]
        if not sigmas:
            raise DeclarationError(f"{self.short}.{cshort} has no arguments, so no injectivity")
        n = len(sigmas)
        a = [Var(f"a{k + 1}", s) for k, s in enumerate(sigmas)]
        b = [Var(f"b{k + 1}", s) for k, s in enumerate(sigmas)]
        eqs = Eq(a[0], b[0])
        for k in range(1, n):
            eqs = And(eqs, Eq(a[k], b[k]))
        lhs = self._apply_ctor(idx, a, self.params)
        rhs = self._apply_ctor(idx, b, self.params)
        stmt = _closure([*a, *b], Implies(Eq(lhs, rhs), eqs))
        return InductiveLaw(self, "ind_inj", (idx,), stmt, self._param_names())

    def distinct_law(self, first: int | str, second: int | str) -> InductiveLaw:
        """I2: constructors `first` and `second` produce distinct values (first < second)."""
        i, j = self.ctor_index(first), self.ctor_index(second)
        if i >= j:
            raise DeclarationError(
                f"distinct_law requires constructor indices in ascending order, got ({i}, {j})"
            )
        a = [Var(f"a{k + 1}", s) for k, s in enumerate(self._ctor_specs[i][2])]
        b = [Var(f"b{k + 1}", s) for k, s in enumerate(self._ctor_specs[j][2])]
        lhs = self._apply_ctor(i, a, self.params)
        rhs = self._apply_ctor(j, b, self.params)
        stmt = _closure([*a, *b], Implies(Eq(lhs, rhs), Falsehood))
        return InductiveLaw(self, "ind_distinct", (i, j), stmt, self._param_names())

    def _build_induct_law(self) -> InductiveLaw:
        own = self.own_type()
        P = Var("P", Fun(own, PROP_TYPE))
        x = Var("x", own)
        hyps: list[Prop] = []
        for idx, (_, _, sigmas) in enumerate(self._ctor_specs):
            a = [Var(f"a{idx}_{k + 1}", s) for k, s in enumerate(sigmas)]
            body: Prop = P(self._apply_ctor(idx, a, self.params))  # type: ignore[assignment]
            for r in reversed([k for k, s in enumerate(sigmas) if s == own]):
                body = Implies(P(a[r]), body)  # type: ignore[arg-type]
            hyps.append(_closure(a, body))
        result: Prop = ForAll(x, P(x))  # type: ignore[arg-type]
        for hyp in reversed(hyps):
            result = Implies(hyp, result)
        return InductiveLaw(self, "ind_induct", (), ForAll(P, result), self._param_names())

    def rec_law(self, ctor: int | str) -> InductiveLaw:
        """I4: recursor equation for constructor `ctor`."""
        idx = self.ctor_index(ctor)
        own = self.own_type()
        gamma = self.rec.type_params[-1]
        rec_types = (*self.params, gamma)
        f_types = recursor_arg_types(own, [(f, a) for f, _, a in self._ctor_specs], gamma)
        fs = [Var(f"f{k + 1}", ty) for k, ty in enumerate(f_types)]
        sigmas = self._ctor_specs[idx][2]
        a = [Var(f"a{k + 1}", s) for k, s in enumerate(sigmas)]

        def rec_of(u: Term) -> Term:
            res = _apply_poly(self.rec, rec_types, (*fs, u))
            assert isinstance(res, Term)
            return res

        rec_calls = [rec_of(a[k]) for k, s in enumerate(sigmas) if s == own]
        call_args = [*a, *rec_calls]
        rhs: Term | Prop = fs[idx](*call_args) if call_args else fs[idx]
        lhs = rec_of(self._apply_ctor(idx, a, self.params))
        stmt = _closure([*fs, *a], Eq(lhs, rhs))
        param_order = (*self._param_names(), gamma.name)
        return InductiveLaw(self, "ind_rec", (idx,), stmt, param_order)

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "inductive",
            "name": self.name,
            "params": [p.name for p in self.params],
            "constructors": [
                {"name": full, "args": [type_json(a) for a in args]}
                for full, _, args in self._ctor_specs
            ],
        }


def make_nat_rec(
    nat: Sort, zero_term: Term, succ_const: Const
) -> tuple[PolyConst, NatRecLaw, NatRecLaw]:
    """Build the built-in `arith.Nat.rec` handle and its two laws (zero, succ)."""
    gamma = SortParam("R")
    step_ty = Fun(nat, gamma, gamma)
    handle = PolyConst(NAT_REC_NAME, "Nat.rec", (gamma,), (gamma, step_ty, nat), gamma, nat.theory)
    z = Var("z", gamma)
    s = Var("s", step_ty)
    n = Var("n", nat)
    rec_z = handle[gamma](z, s, zero_term)
    rec_n = handle[gamma](z, s, n)
    rec_sn = handle[gamma](z, s, succ_const(n))
    zero_law = NatRecLaw(0, ForAll([z, s], Eq(rec_z, z)), (gamma.name,))
    succ_law = NatRecLaw(1, ForAll([z, s, n], Eq(rec_sn, s(n, rec_n))), (gamma.name,))
    return handle, zero_law, succ_law


def mentions_datatype(sort: Sort, datatype: DataType) -> bool:
    return any(b == datatype for b in base_sorts(sort))


def instantiated_induct_law(datatype: DataType, type_args: Sequence[Sort]) -> Prop:
    """I3 of `datatype` instantiated at `type_args`."""
    mapping = {p.name: ty for p, ty in zip(datatype.params, type_args, strict=True)}
    return datatype.induct_law.statement.rename_sorts(mapping)


def apply_type_args(
    statement: Prop, param_order: Sequence[str], sorts: Mapping[str, Sort]
) -> tuple[Prop, list[Any]]:
    return statement.rename_sorts(sorts), [type_json(sorts[p]) for p in param_order]
