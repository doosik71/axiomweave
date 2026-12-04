"""Theories, declarations, checking and export (language-spec §5, §8, §12, §17–19).

`Theory.check()` elaborates every proof in declaration order, packs the
results into a certificate bundle and passes its bytes to the kernel. Only the
kernel's verdict can make a theorem VERIFIED.
"""

import inspect
import json
import re
import traceback
from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass, replace
from enum import StrEnum
from importlib import metadata
from pathlib import Path
from typing import Any

from axiomweave.core.expressions import (
    PROP_TYPE,
    And,
    Const,
    Eq,
    ForAll,
    Fun,
    Lam,
    Prop,
    Sort,
    SortParam,
    Term,
    TypeApp,
    Var,
    _fresh_name,
    as_type,
    base_sorts,
    is_local_name,
    rename_type,
    to_expr,
    to_term,
    type_json,
)
from axiomweave.errors import AxwError, AxwTypeError, DeclarationError
from axiomweave.kernel import (
    EXTENSIONAL_AXIOMS,
    REJECTED,
    STANDARD_AXIOMS,
    VERIFIED,
    bundle_hash,
    canonical_json,
    check_bundle,
    check_bundle_isolated,
    declaration_hash,
)
from axiomweave.kernel.axioms import ARITH_STATEMENTS
from axiomweave.kernel.errors import E_AXIOM_NOT_ALLOWED
from axiomweave.language.attestation import Attestation, load_attestation, statement_hash
from axiomweave.language.inductive import (
    IND_AXIOMS,
    NAT_REC_AXIOMS,
    NAT_REC_NAME,
    REC_AXIOMS,
    DataType,
    InductiveLaw,
    NatRecLaw,
    PolyConst,
    _apply_poly,
    make_nat_rec,
)
from axiomweave.language.proof import DeclRef, ProofContext
from axiomweave.language.trace import ProofTrace, Recorder
from axiomweave.language.typedef import (
    LAW_AXIOMS,
    Specification,
    TypeDef,
    TypedefLaw,
    check_shape,
)

ProofFunction = Callable[[ProofContext], object]

_THEORY_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*")


class Status(StrEnum):
    UNPROVEN = "UNPROVEN"
    VERIFIED = "VERIFIED"
    EXTERNAL_VERIFIED = "EXTERNAL_VERIFIED"
    REJECTED = "REJECTED"


@dataclass(frozen=True)
class Diagnostic:
    stage: str  # "elaboration", "kernel" or "environment"
    message: str
    location: str | None = None  # "file:line" of the proof code
    goals: str | None = None  # goal state when elaboration stopped
    code: str | None = None  # kernel error code

    def __str__(self) -> str:
        parts = [f"[{self.stage}]"]
        if self.code:
            parts.append(self.code)
        if self.location:
            parts.append(self.location)
        text = " ".join(parts) + f": {self.message}"
        if self.goals:
            text += "\n" + self.goals
        return text


@dataclass(frozen=True)
class TheoremResult:
    name: str
    status: Status
    diagnostics: tuple[Diagnostic, ...]
    axioms: frozenset[str] | None
    trace: ProofTrace | None = None  # with check(trace=True) (tooling-spec §5.5)
    external: frozenset[str] = frozenset()  # EXTERNAL_VERIFIED dependencies (M15a)


@dataclass(frozen=True)
class DeclarationIssue:
    """A declaration other than a theorem that the kernel rejected, or the rejected bundle
    itself (kind "bundle", named after the theory) (language-spec §5.6)."""

    name: str
    kind: str  # the declaration kind ("const", "definition", "typedef", …) or "bundle"
    diagnostic: Diagnostic


@dataclass(frozen=True)
class CheckReport:
    theory: str
    results: tuple[TheoremResult, ...]
    rejected: tuple[DeclarationIssue, ...] = ()

    @property
    def ok(self) -> bool:
        return not self.rejected and all(r.status is Status.VERIFIED for r in self.results)

    def trace(self, theorem: object) -> ProofTrace:
        """The recorded proof of a theorem (handle or canonical name) after
        check(trace=True); KeyError if it was not recorded (tooling-spec §5.2)."""
        name = theorem if isinstance(theorem, str) else getattr(theorem, "name", None)
        for r in self.results:
            if r.name == name and r.trace is not None:
                return r.trace
        raise KeyError(f"no recorded proof trace for {name}; use check(trace=True)")

    def __str__(self) -> str:
        lines = [f"theory {self.theory}: {'ok' if self.ok else 'FAILED'}"]
        for r in self.results:
            line = f"  {r.status.value:<9} {r.name}"
            if r.axioms:
                line += f"  [axioms: {', '.join(sorted(r.axioms))}]"
            if r.external:
                line += f"  [external: {', '.join(sorted(r.external))}]"
            lines.append(line)
            lines.extend("    " + str(d).replace("\n", "\n    ") for d in r.diagnostics)
        for issue in self.rejected:
            lines.append(f"  {'REJECTED':<9} {issue.name} ({issue.kind})")
            lines.append("    " + str(issue.diagnostic).replace("\n", "\n    "))
        return "\n".join(lines)

    def _repr_html_(self) -> str:
        from axiomweave.display import report_html

        return report_html(self)


class Axiom:
    """Handle of an axiom schema declared with `@thy.axiom`."""

    def __init__(self, theory: "Theory", name: str, statement: Prop) -> None:
        self.theory = theory
        self.name = name
        self.statement = statement

    def to_json(self) -> dict[str, Any]:
        decl: dict[str, Any] = {
            "kind": "axiom",
            "name": self.name,
            "statement": self.statement.to_json(),
        }
        _add_sort_params(decl, self.statement)
        decl["hash"] = declaration_hash(decl)
        return decl

    def __repr__(self) -> str:
        return f"<Axiom {self.name}: {self.statement}>"


class Theorem:
    """Handle of a theorem declared with `@thy.theorem`."""

    def __init__(self, theory: "Theory", name: str, statement: Prop) -> None:
        self.theory = theory
        self.name = name
        self.statement = statement
        self.status = Status.UNPROVEN
        self.axioms: frozenset[str] | None = None
        self.external: frozenset[str] = frozenset()
        self.attestation: Attestation | None = None
        self._proof: ProofFunction | None = None
        self.source: tuple[str, int] | None = None  # (file, line) of the statement function

    @property
    def sort_params(self) -> tuple[SortParam, ...]:
        return self.statement.sort_params()

    def __repr__(self) -> str:
        return f"<Theorem {self.name}: {self.statement} ({self.status.value})>"


class Definition(Const):
    """Handle of a function (or in L5, polymorphic/higher-order function or predicate)
    defined with `thy.define`, `thy.define_rec` or `thy.define_ind` (language-spec §17,
    logic-spec §20.5). It builds terms like a constant; `ctx.thm(handle)` gives the
    defining statement."""

    __slots__ = ("recursive", "result_type", "statement", "type_params")

    def __init__(
        self,
        name: str,
        short: str,
        args: tuple[Sort, ...],
        result: Sort,
        theory: object,
        type_params: tuple[SortParam, ...] = (),
    ) -> None:
        const_result: Sort | None = None if (result == PROP_TYPE and not type_params) else result
        super().__init__(name, short, args, const_result, theory)
        self.result_type = result
        self.type_params = type_params
        self.statement: Prop | None = None
        self.recursive = False

    @property
    def axioms(self) -> frozenset[str]:
        """The axioms a use of the definition depends on (logic-spec §17.2)."""
        return frozenset(ARITH_STATEMENTS) if self.recursive else frozenset()

    def __repr__(self) -> str:
        return f"<Definition {self.name}: {self.statement}>"

    def __getitem__(self, item: object) -> Callable[..., Any]:
        if not self.type_params:
            raise AxwTypeError(f"{self.short} is not polymorphic and takes no type arguments")
        raw = item if isinstance(item, tuple) else (item,)
        type_args = tuple(as_type(t) for t in raw)
        if len(type_args) != len(self.type_params):
            raise AxwTypeError(
                f"{self.short} takes {len(self.type_params)} type arguments, got {len(type_args)}"
            )

        def call(*args: object) -> Any:
            return _apply_poly(self, type_args, args)  # type: ignore[arg-type]

        return call

    def __call__(self, *args: Any) -> Any:
        if self.type_params:
            return PolyConst.__call__(self, *args)  # type: ignore[arg-type]
        terms = tuple(to_term(a) for a in args)
        if len(terms) < len(self.args):
            raise AxwTypeError(f"{self.short} takes {len(self.args)} arguments, got {len(terms)}")
        for i, (arg, sort) in enumerate(zip(terms[: len(self.args)], self.args, strict=True)):
            if arg.sort != sort:
                raise AxwTypeError(
                    f"argument {i} of {self.short} has sort {arg.sort}, expected {sort}"
                )
        if self.result is None:
            if len(terms) != len(self.args):
                raise AxwTypeError(
                    f"{self.short} takes {len(self.args)} arguments, got {len(terms)}"
                )
            return Prop(("pred", self, terms))
        res: Sort = self.result
        for i, arg in enumerate(terms[len(self.args) :], start=len(self.args)):
            if not isinstance(res, Fun):
                raise AxwTypeError(
                    f"{self.short} takes {len(self.args)} arguments, got {len(terms)}"
                )
            if arg.sort != res.domain:
                raise AxwTypeError(
                    f"argument {i} of {self.short} has type {arg.sort}, expected {res.domain}"
                )
            res = res.codomain
        return to_expr(Term(("app", self, terms), res))

    def to_json(self) -> dict[str, Any]:
        assert self.statement is not None
        res = "prop" if self.result is None else type_json(self.result)
        decl: dict[str, Any] = {
            "kind": "definition",
            "name": self.name,
            "args": [type_json(s) for s in self.args],
            "result": res,
        }
        if self.type_params:
            decl["type_params"] = [p.name for p in self.type_params]
        decl["statement"] = self.statement.to_json()
        return decl


Declaration = Axiom | Theorem | Sort | Const
# What `ctx.thm` (and `ctx.lift`, for a TypeDef) may refer to.
_REFERABLE = (
    Axiom,
    Theorem,
    Definition,
    TypeDef,
    TypedefLaw,
    Specification,
    DataType,
    InductiveLaw,
    NatRecLaw,
)


class Theory:
    """An ordered collection of axioms and theorems (language-spec §5)."""

    def __init__(self, name: str, imports: Sequence["Theory"] = ()) -> None:
        if not isinstance(name, str) or _THEORY_NAME.fullmatch(name) is None:
            raise DeclarationError(f"invalid theory name {name!r}")
        for imported in imports:
            if not isinstance(imported, Theory):
                raise AxwTypeError(f"imports must be Theory objects, got {imported!r}")
        self.name = name
        self.imports = tuple(imports)
        self._declarations: list[Declaration] = []
        self._export: dict[str, Any] | None = None
        self._fragment = "L0"

    def __repr__(self) -> str:
        return f"<Theory {self.name}>"

    # --- declarations -----------------------------------------------------------

    def _new_name(self, short: str) -> str:
        name = f"{self.name}.{short}"
        if not _THEORY_NAME.fullmatch(name):
            raise DeclarationError(f"invalid declaration name {name!r}")
        if any(d.name == name for d in self._declarations):
            raise DeclarationError(f"{name} is already declared")
        return name

    def _statement(self, function: Callable[[], Prop]) -> tuple[str, Prop]:
        if not callable(function):
            raise DeclarationError("a declaration decorator expects a function")
        if inspect.signature(function).parameters:
            raise DeclarationError(f"{function.__name__} must not take parameters in v0.1")
        name = self._new_name(function.__name__)
        statement = function()
        if not isinstance(statement, Prop):
            raise DeclarationError(f"{name} must return a Prop, got {type(statement).__name__}")
        self._check_statement(name, statement)
        return name, statement

    def _visible(self) -> list["Theory"]:
        """This theory and everything it imports, transitively."""
        order: list[Theory] = []
        seen: set[int] = set()

        def visit(theory: Theory) -> None:
            if id(theory) in seen:
                return
            seen.add(id(theory))
            for imported in theory.imports:
                visit(imported)
            order.append(theory)

        visit(self)
        return order

    def _require_visible(self, handle: Sort | Const, where: str) -> None:
        if not any(handle.theory is t for t in self._visible()):
            raise DeclarationError(
                f"{where} uses {handle.name}, which is not in the environment of {self.name}; "
                "import its theory"
            )

    def _check_statement(self, name: str, statement: Prop) -> None:
        """Statements are closed, use visible sorts and constants, and give each
        schematic variable one arity (language-spec §12.3–12.4)."""
        free = statement.free_vars()
        if free:
            names = ", ".join(sorted(n for n, _ in free))
            raise DeclarationError(f"{name} has free variables: {names}")
        try:
            statement.signature()
        except AxwTypeError as exc:
            raise DeclarationError(f"{name}: {exc}") from None
        sorts, consts = statement.symbols()
        for sort in sorted(sorts, key=lambda h: h.name):
            if not isinstance(sort, SortParam):  # parameters need no declaration (§15)
                self._require_visible(sort, name)
        for const in sorted(consts, key=lambda h: h.name):
            if const.name == NAT_REC_NAME:
                if not any(d.name == "arith.Nat" for d in self.environment()):
                    raise DeclarationError(
                        f"{name} uses {NAT_REC_NAME}, which needs arith.Nat; import arith"
                    )
                continue
            self._require_visible(const, name)

    def sort(self, name: str) -> Sort:
        """Declare a base type (language-spec §12.2)."""
        if not is_local_name(name):
            raise DeclarationError(f"invalid sort name {name!r}")
        handle = Sort(self._new_name(name), name, self)
        self._declarations.append(handle)
        return handle

    def const(self, name: str, args: Sequence[Sort], result: object) -> Any:
        """Declare a function symbol (result is a Sort) or predicate symbol (result is
        `Prop`). Without arguments the constant itself is returned as a Term or Prop."""
        if not is_local_name(name):
            raise DeclarationError(f"invalid constant name {name!r}")
        arg_sorts = tuple(args)
        for sort in arg_sorts:
            if not isinstance(sort, Sort):
                raise AxwTypeError(f"const argument sorts must be Sort objects, got {sort!r}")
        if result is Prop:
            result_sort = None
        elif isinstance(result, Sort):
            result_sort = result
        else:
            raise AxwTypeError(f"const result must be a Sort or Prop, got {result!r}")
        full = self._new_name(name)
        for sort in (*arg_sorts, *([result_sort] if result_sort else [])):
            self._require_visible(sort, full)
        handle = Const(full, name, arg_sorts, result_sort, self)
        self._declarations.append(handle)
        return handle() if not arg_sorts else handle

    # --- definitions (language-spec §17, logic-spec §20.5) ----------------------------

    def define(
        self,
        name: str,
        args: Sequence[object],
        result: object,
        body: Callable[..., Any],
        *,
        params: Sequence[SortParam] = (),
    ) -> Definition:
        """Define f(x1, …, xk) = body(x1, …, xk) explicitly (monomorphic or polymorphic)."""
        handle = self._new_definition(name, args, result, params=params)
        xs = self._parameters(body, handle.args, handle.name, "body")
        raw = body(*xs)
        value = to_term(raw) if handle.result_type == PROP_TYPE and isinstance(raw, Prop) else raw
        checked = self._value(handle, value, xs, None, "body")
        lhs: Any = (
            _apply_poly(handle, handle.type_params, xs)  # type: ignore[arg-type]
            if handle.type_params
            else handle(*xs)
        )
        statement = _closure(xs, Eq(lhs, checked))
        allowed_params = {p.name for p in handle.type_params}
        extra_params = [p.name for p in statement.sort_params() if p.name not in allowed_params]
        if extra_params:
            raise DeclarationError(
                f"{handle.name}: body uses undeclared type parameter(s) {', '.join(extra_params)}"
            )
        return self._add_definition(handle, statement)

    def define_ind(
        self,
        name: str,
        args: Sequence[object],
        result: object,
        cases: dict[str, Callable[..., Any]],
        *,
        on: int = -1,
        params: Sequence[SortParam] = (),
    ) -> Definition:
        """Define a function by structural recursion on argument `on` (a `DataType`,
        `TypeApp`, or `arith.Nat`), elaborated as an explicit L5 definition using the
        recursor (`D.rec` or `arith.Nat.rec`)."""
        arg_types = tuple(as_type(a) for a in args)
        if not arg_types:
            raise DeclarationError(f"define_ind {name}: needs at least one argument")
        idx = on if on >= 0 else len(arg_types) + on
        if not (0 <= idx < len(arg_types)):
            raise DeclarationError(f"define_ind {name}: argument index {on} out of range")
        res_type = as_type(result)
        found = {d.name: d for d in self.environment()}
        if not isinstance(found.get("hol.choice.unique_choice"), Axiom):
            raise DeclarationError(
                f"define_ind {name}: recursors need hol.choice.unique_choice; "
                "import axiomweave.lib.hol.choice"
            )
        target_ty = arg_types[idx]
        extra_indices = [i for i in range(len(arg_types)) if i != idx]
        extra_count = len(extra_indices)

        if target_ty.name == "arith.Nat":
            nat, zero_const, succ_const = self._arithmetic(name)
            if set(cases) != {"zero", "succ"}:
                raise DeclarationError(f"define_ind {name}: Nat cases must be 'zero' and 'succ'")
            nat_rec_h, _, _ = make_nat_rec(nat, _apply(zero_const), succ_const)

            def nat_body(*xs: Any) -> Any:
                target = xs[idx]
                extra = [xs[i] for i in extra_indices]
                avoid = {to_term(x).name for x in xs}
                k_name = _fresh_name("k", avoid)
                avoid.add(k_name)
                ih_name = _fresh_name("ih", avoid)
                k_var = Var(k_name, nat)
                ih_var = Var(ih_name, res_type)
                z_val = cases["zero"](*extra)
                s_val = Lam([k_var, ih_var], cases["succ"](*extra, k_var, ih_var))
                return nat_rec_h[res_type](z_val, s_val, target)

            nat_body.__signature__ = inspect.Signature(  # type: ignore[attr-defined]
                [
                    inspect.Parameter(f"x{i}", inspect.Parameter.POSITIONAL_OR_KEYWORD)
                    for i in range(len(arg_types))
                ]
            )
            return self.define(name, arg_types, res_type, nat_body, params=params)

        if isinstance(target_ty, TypeApp) and isinstance(target_ty.datatype, DataType):
            dt = target_ty.datatype
            dt_type_args = target_ty.args
        elif isinstance(target_ty, DataType) and not target_ty.params:
            dt = target_ty
            dt_type_args = ()
        else:
            raise DeclarationError(
                f"define_ind {name}: argument {on} has type {target_ty}, expected a DataType or Nat"
            )

        expected_keys = {cshort for _, cshort, _ in dt._ctor_specs}
        if set(cases) != expected_keys:
            raise DeclarationError(
                f"define_ind {name}: cases must match constructors {sorted(expected_keys)}, "
                f"got {sorted(cases)}"
            )
        own = dt.own_type()
        mapping = {p.name: ty for p, ty in zip(dt.params, dt_type_args, strict=True)}

        def ind_body(*xs: Any) -> Any:
            target = xs[idx]
            extra = [xs[i] for i in extra_indices]
            base_avoid = {to_term(x).name for x in xs}
            f_cases: list[Any] = []
            for _, cshort, raw_args in dt._ctor_specs:
                avoid = set(base_avoid)
                fn = cases[cshort]
                sigmas = tuple(rename_type(a, mapping) for a in raw_args)
                rec_count = sum(1 for a in raw_args if a == own)
                c_params = list(inspect.signature(fn).parameters)
                want = extra_count + len(sigmas) + rec_count
                if len(c_params) != want:
                    raise DeclarationError(
                        f"define_ind {name}: case {cshort!r} must take {want} parameters, "
                        f"got {len(c_params)}"
                    )
                c_vars = []
                for p_name, s in zip(
                    c_params[extra_count : extra_count + len(sigmas)], sigmas, strict=True
                ):
                    vn = p_name if p_name not in avoid else _fresh_name(p_name, avoid)
                    avoid.add(vn)
                    c_vars.append(Var(vn, s))
                ih_vars = []
                for p_name in c_params[extra_count + len(sigmas) :]:
                    vn = p_name if p_name not in avoid else _fresh_name(p_name, avoid)
                    avoid.add(vn)
                    ih_vars.append(Var(vn, res_type))
                val = fn(*extra, *c_vars, *ih_vars)
                bound = [*c_vars, *ih_vars]
                f_cases.append(Lam(bound, val) if bound else val)
            rec_types = (*dt_type_args, res_type)
            return dt.rec[rec_types](*f_cases, target)

        ind_body.__signature__ = inspect.Signature(  # type: ignore[attr-defined]
            [
                inspect.Parameter(f"x{i}", inspect.Parameter.POSITIONAL_OR_KEYWORD)
                for i in range(len(arg_types))
            ]
        )
        return self.define(name, arg_types, res_type, ind_body, params=params)

    def define_rec(
        self,
        name: str,
        args: Sequence[Sort],
        result: Sort,
        zero: Callable[..., Term],
        succ: Callable[..., Term],
    ) -> Definition:
        """Define f(x̄, 0) = zero(x̄) and f(x̄, S(n)) = succ(x̄, n, f(x̄, n)) by primitive
        recursion on a last argument of sort Nat."""
        nat, zero_const, succ_const = self._arithmetic(name)
        handle = self._new_definition(name, (*args, nat), result)
        k = len(handle.args) - 1
        names = self._parameter_names(succ, k + 2, handle.name, "succ")
        self._parameter_names(zero, k, handle.name, "zero")
        xs = [Var(n, s) for n, s in zip(names[:k], handle.args[:k], strict=True)]
        n = Var(names[k], nat)
        rec = handle(*xs, n)
        base = self._value(handle, zero(*xs), xs, None, "zero")
        step = self._value(handle, succ(*xs, n, rec), [*xs, n], rec, "succ")
        statement = And(
            _closure(xs, Eq(handle(*xs, _apply(zero_const)), base)),
            ForAll([*xs, n], Eq(handle(*xs, _apply(succ_const, n)), step)),
        )
        handle.recursive = True
        return self._add_definition(handle, statement)

    def define_sum(self, name: str, args: Sequence[Sort], body: Callable[..., Term]) -> Definition:
        """Define s(x̄, n) = Σ_{i<n} body(x̄, i) as the primitive recursion s(x̄, 0) = 0,
        s(x̄, S(n)) = s(x̄, n) + body(x̄, n) (language-spec §17.1)."""
        nat, zero_const, _ = self._arithmetic(name)
        add_const = next(
            (d for d in self.environment() if isinstance(d, Const) and d.name == "arith.add"),
            None,
        )
        if add_const is None:  # pragma: no cover - _arithmetic found the arith theory
            raise DeclarationError(f"define_sum {name}: needs arith.add")
        k = len(tuple(args))
        names = self._parameter_names(body, k + 1, f"{self.name}.{name}", "body")
        rec_name = next(f"rec{i or ''}" for i in range(k + 2) if f"rec{i or ''}" not in names)
        positional = inspect.Parameter.POSITIONAL_OR_KEYWORD

        def zero(*xs: Term) -> Term:
            return _apply(zero_const)

        def succ(*params: Term) -> Term:
            *xs, n, rec = params
            return _apply(add_const, rec, body(*xs, n))

        zero.__signature__ = inspect.Signature(  # type: ignore[attr-defined]
            [inspect.Parameter(p, positional) for p in names[:k]]
        )
        succ.__signature__ = inspect.Signature(  # type: ignore[attr-defined]
            [inspect.Parameter(p, positional) for p in (*names, rec_name)]
        )
        return self.define_rec(name, args, nat, zero, succ)

    def _new_definition(
        self,
        name: str,
        args: Sequence[object],
        result: object,
        *,
        params: Sequence[SortParam] = (),
    ) -> Definition:
        if not is_local_name(name):
            raise DeclarationError(f"invalid definition name {name!r}")
        arg_sorts = tuple(as_type(s) for s in args)
        res_sort = as_type(result)
        type_params: list[SortParam] = []
        if params:
            for p in params:
                if not isinstance(p, SortParam):
                    raise AxwTypeError(f"params must be SortParam objects, got {p!r}")
                if p in type_params:
                    raise DeclarationError(f"duplicate type parameter {p.name!r}")
                type_params.append(p)
        else:
            for s in (*arg_sorts, res_sort):
                for b in base_sorts(s):
                    if isinstance(b, SortParam) and b not in type_params:
                        type_params.append(b)
        param_names = {p.name for p in type_params}
        full = self._new_name(name)
        for sort in (*arg_sorts, res_sort):
            for base in base_sorts(sort):
                if isinstance(base, SortParam):
                    if base.name not in param_names:
                        raise DeclarationError(
                            f"{full}: type parameter {base.name!r} is not in params"
                        )
                else:
                    self._require_visible(base, full)
        return Definition(full, name, arg_sorts, res_sort, self, tuple(type_params))

    def _arithmetic(self, name: str) -> tuple[Sort, Const, Const]:
        """arith.Nat, arith.zero and arith.succ, with the standard axioms in the environment."""
        found = {d.name: d for d in self.environment()}
        nat, zero, succ = (found.get(n) for n in ("arith.Nat", "arith.zero", "arith.succ"))
        missing = [n for n in ARITH_STATEMENTS if not isinstance(found.get(n), Axiom)]
        if not isinstance(nat, Sort) or not isinstance(zero, Const) or not isinstance(succ, Const):
            missing.insert(0, "arith.Nat, arith.zero, arith.succ")
        if missing:
            raise DeclarationError(
                f"define_rec {name}: recursion needs the arith theory ({', '.join(missing)})"
            )
        assert isinstance(nat, Sort) and isinstance(zero, Const) and isinstance(succ, Const)
        return nat, zero, succ

    @staticmethod
    def _parameter_names(
        function: Callable[..., Term], count: int, name: str, what: str
    ) -> list[str]:
        if not callable(function):
            raise DeclarationError(f"{name}: {what} must be a function")
        params = list(inspect.signature(function).parameters)
        if len(params) != count:
            raise DeclarationError(
                f"{name}: {what} must take {count} parameters, got {len(params)}"
            )
        return params

    def _parameters(
        self, function: Callable[..., Term], sorts: tuple[Sort, ...], name: str, what: str
    ) -> list[Term]:
        names = self._parameter_names(function, len(sorts), name, what)
        return [Var(n, s) for n, s in zip(names, sorts, strict=True)]

    @staticmethod
    def _value(
        handle: Definition, value: object, xs: Sequence[Term], allowed: Term | None, what: str
    ) -> Term:
        """Check a defining term: its sort, free variables and uses of the handle."""
        if not isinstance(value, Term):
            raise DeclarationError(f"{handle.name}: {what} must return a Term, got {value!r}")
        if value.sort != handle.result_type:
            raise DeclarationError(
                f"{handle.name}: {what} has sort {value.sort}, expected {handle.result_type}"
            )
        extra = value.free_vars() - {to_term(x).key for x in xs}
        if extra:
            names = ", ".join(sorted(n for n, _ in extra))
            raise DeclarationError(f"{handle.name}: {what} uses other variables: {names}")
        if _mentions(value, handle, allowed):
            raise DeclarationError(
                f"{handle.name}: {what} may use {handle.short} only as the recursive call"
                if allowed is not None
                else f"{handle.name}: {what} may not use {handle.short}"
            )
        return value

    def _add_definition(self, handle: Definition, statement: Prop) -> Definition:
        handle.statement = statement
        self._check_statement(handle.name, statement)
        self._declarations.append(handle)
        return handle

    # --- type definitions and constant specifications (language-spec §19) ---------------

    def typedef(self, name: str, over: object, pred: object) -> TypeDef:
        """Define the sort `name` as the values of type `over` satisfying `pred`, with
        `T.rep`, `T.pred_law`, `T.inj_law` and `ctx.lift(T, F)` (logic-spec §19.3)."""
        if not is_local_name(name):
            raise DeclarationError(f"invalid typedef name {name!r}")
        full = self._new_name(name)
        underlying = as_type(over)
        check_shape(underlying, full)
        for sort in base_sorts(underlying):
            self._require_visible(sort, full)
        if not isinstance(pred, Term) or pred.sort != Fun(underlying, PROP_TYPE):
            raise DeclarationError(f"{full}: pred must be a Lam of type ({underlying}) → Prop")
        probe = Eq(pred, pred)  # to reuse the statement checks on a term
        if pred.free_vars() or probe.atoms() or probe.sort_params():
            raise DeclarationError(
                f"{full}: pred must be closed, without schematic variables or sort parameters"
            )
        self._check_statement(full, probe)
        found = {d.name: d for d in self.environment()}
        for axiom in ("hol.funext", "hol.propext"):
            if not isinstance(found.get(axiom), Axiom):
                raise DeclarationError(
                    f"{full}: a typedef needs {axiom}; import axiomweave.lib.hol (logic-spec §19.3)"
                )
        handle = TypeDef(full, name, self, underlying, pred)
        self._declarations.append(handle)
        return handle

    def specify(self, name: str, theorem: "Theorem") -> Specification:
        """Introduce the constant `name` from a closed theorem ∃y. Q(y); `ctx.thm(handle)`
        gives Q(name) (logic-spec §19.4)."""
        if not is_local_name(name):
            raise DeclarationError(f"invalid constant name {name!r}")
        full = self._new_name(name)
        if not isinstance(theorem, Theorem) or not any(theorem is d for d in self.environment()):
            raise DeclarationError(f"{full}: specify needs a theorem of the environment")
        statement = theorem.statement
        if statement.tag != "exists":
            raise DeclarationError(f"{full}: {theorem.name} must state ∃y. Q(y)")
        if statement.atoms() or statement.sort_params():
            raise DeclarationError(
                f"{full}: {theorem.name} must be closed, without schematic variables or "
                "sort parameters"
            )
        args, result = check_shape(statement.var.sort, full)
        handle = Specification(
            full, name, args, None if result == PROP_TYPE else result, self, theorem
        )
        self._declarations.append(handle)
        return handle

    # --- inductive datatypes (fragment L5, logic-spec §20) ----------------------------

    def inductive(
        self,
        name: str,
        params: Sequence[SortParam] = (),
        constructors: Sequence[tuple[str, Sequence[object]]]
        | Callable[[Sort], Sequence[tuple[str, Sequence[object]]]] = (),
    ) -> DataType:
        """Declare an inductive datatype `name` with type parameters `params` and
        constructors `[(ctor_name, (arg_type, …)), …]` (or a callable receiving `Self`
        for recursive datatypes). Introduces `D.ctor`, `D.rec`, and law handles
        `D.inj_law`, `D.distinct_law`, `D.induct_law`, `D.rec_law` (logic-spec §20.3)."""
        if not is_local_name(name):
            raise DeclarationError(f"invalid datatype name {name!r}")
        full = self._new_name(name)
        type_params: list[SortParam] = []
        for p in params:
            if not isinstance(p, SortParam):
                raise AxwTypeError(f"inductive params must be SortParam objects, got {p!r}")
            if p in type_params:
                raise DeclarationError(f"{full}: duplicate type parameter {p.name!r}")
            type_params.append(p)
        param_tuple = tuple(type_params)
        param_names = {p.name for p in param_tuple}

        self._arithmetic(name)
        found = {d.name: d for d in self.environment()}
        for axiom in ("hol.funext", "hol.propext"):
            if not isinstance(found.get(axiom), Axiom):
                raise DeclarationError(
                    f"{full}: an inductive datatype needs {axiom}; "
                    "import axiomweave.lib.hol (logic-spec §20.7 E4)"
                )

        placeholder = Sort(full, name, self)
        self_ty: Sort = TypeApp(placeholder, param_tuple) if param_tuple else placeholder
        raw_ctors = constructors(self_ty) if callable(constructors) else constructors
        seen_ctors: set[str] = set()
        raw_specs: list[tuple[str, str, tuple[Sort, ...]]] = []
        for cshort, raw_args in raw_ctors:
            if not is_local_name(cshort) or cshort == "rec":
                raise DeclarationError(f"{full}: invalid constructor name {cshort!r}")
            if cshort in seen_ctors:
                raise DeclarationError(f"{full}: duplicate constructor {cshort!r}")
            seen_ctors.add(cshort)
            cfull = f"{full}.{cshort}"
            arg_types: list[Sort] = []
            for raw in raw_args:
                ty = as_type(raw)
                if ty == self_ty:
                    arg_types.append(ty)
                    continue
                if any(b == placeholder for b in base_sorts(ty)):
                    raise DeclarationError(
                        f"{full}.{cshort}: {name} may occur in a constructor argument only as "
                        f"{self_ty} itself (logic-spec §20.3 P1)"
                    )
                for base in base_sorts(ty):
                    if isinstance(base, SortParam):
                        if base.name not in param_names:
                            raise DeclarationError(
                                f"{full}.{cshort}: undeclared type parameter {base.name!r}"
                            )
                    else:
                        self._require_visible(base, cfull)
                arg_types.append(ty)
            raw_specs.append((cfull, cshort, tuple(arg_types)))

        # Replace placeholder occurrences with the real DataType own_type
        handle = DataType.__new__(DataType)
        Sort.__init__(handle, full, name, self)
        real_own: Sort = TypeApp(handle, param_tuple) if param_tuple else handle
        final_specs = tuple(
            (cfull, cshort, tuple(real_own if a == self_ty else a for a in args))
            for cfull, cshort, args in raw_specs
        )
        DataType.__init__(handle, full, name, self, param_tuple, final_specs)
        self._declarations.append(handle)
        return handle

    # --- axioms and theorems ------------------------------------------------------------

    def axiom(self, function: Callable[[], Prop]) -> Axiom:
        """Declare an axiom schema; its atoms are schematic variables."""
        handle = Axiom(self, *self._statement(function))
        self._declarations.append(handle)
        return handle

    def theorem(self, function: Callable[[], Prop]) -> Theorem:
        """Declare a theorem; prove it with `@thy.proof` and verify it with `check()`."""
        handle = Theorem(self, *self._statement(function))
        code = getattr(function, "__code__", None)
        if code is not None:
            handle.source = (code.co_filename, code.co_firstlineno)
        self._declarations.append(handle)
        return handle

    def proof(self, theorem: Theorem) -> Callable[[ProofFunction], ProofFunction]:
        """Register a proof function for `theorem` without running it."""
        if not isinstance(theorem, Theorem) or theorem.theory is not self:
            raise DeclarationError("@proof needs a theorem declared in this theory")
        if theorem._proof is not None:
            raise DeclarationError(f"{theorem.name} already has a proof")

        def register(function: ProofFunction) -> ProofFunction:
            if theorem._proof is not None:
                raise DeclarationError(f"{theorem.name} already has a proof")
            theorem._proof = function
            return function

        return register

    def environment(self) -> list[Declaration]:
        """Imported declarations (transitively, each theory once) followed by our own."""
        declarations = [d for theory in self._visible() for d in theory._declarations]
        names: set[str] = set()
        for d in declarations:
            if isinstance(d, TypeDef):
                decl_names: tuple[str, ...] = (d.name, d.rep_const.name)
            elif isinstance(d, DataType):
                decl_names = (d.name, *(c.name for c in d.constructors), d.rec.name)
            else:
                decl_names = (d.name,)
            for name in decl_names:
                if name in names:
                    raise DeclarationError(f"{name} is declared twice in the environment")
                names.add(name)
        return declarations

    # --- checking ---------------------------------------------------------------

    def attest(self, theorem: Theorem, attestation: Attestation | str | Path) -> Attestation:
        """Attach an out-of-band external verification attestation (`.axwa`) to `theorem`.

        Never alters any `.axwp` declaration hash and never promotes a theorem to `VERIFIED`
        (README §7, M15a).
        """
        if not isinstance(theorem, Theorem) or theorem.theory is not self:
            raise DeclarationError(f"{theorem!r} is not a theorem declared in {self.name}")
        att = (
            attestation
            if isinstance(attestation, Attestation)
            else load_attestation(Path(attestation))
        )
        if att.theorem != theorem.name:
            raise DeclarationError(f"attestation is for {att.theorem!r}, expected {theorem.name!r}")
        expected = statement_hash(theorem)
        if att.statement_hash != expected:
            raise DeclarationError(
                f"attestation statement_hash mismatch for {theorem.name}: "
                f"got {att.statement_hash}, expected {expected}"
            )
        theorem.attestation = att
        return att

    def check(
        self,
        allowed_axioms: Iterable[str] | None = None,
        *,
        trace: bool = False,
        isolated: bool = False,
    ) -> CheckReport:
        """Elaborate all proofs and verify them with the kernel (language-spec §5.6). With
        trace=True the proofs of this theory's theorems are recorded step by step for
        display (tooling-spec §5.5); this changes no result. With isolated=True the
        certificate bytes are verified in a fresh kernel subprocess (README §7, M15a)."""
        declarations = self.environment()
        recorders: dict[str, Recorder] = {}
        position = {id(d): i for i, d in enumerate(declarations)}
        axiom_json = {d.name: d.to_json() for d in declarations if isinstance(d, Axiom)}
        policy = self._policy(allowed_axioms, axiom_json)
        check_policy = dict(policy)

        bundle_declarations: list[dict[str, Any]] = []
        hashes: dict[str, str] = {}
        claimed_axioms: dict[str, frozenset[str]] = {}
        external_theorems: set[str] = set()
        outcome: dict[str, TheoremResult] = {}

        for d in declarations:
            if isinstance(d, Sort | Const):
                if not isinstance(d, Specification):
                    signature_decl = d.to_json()
                elif d.theorem.name in hashes:
                    signature_decl = d.to_json(hashes[d.theorem.name])
                else:  # its theorem has no elaborated proof
                    continue
                signature_decl["hash"] = declaration_hash(signature_decl)
                bundle_declarations.append(signature_decl)
                if isinstance(d, Definition | TypeDef | Specification | DataType):
                    hashes[d.name] = signature_decl["hash"]
                if isinstance(d, Definition):
                    claimed_axioms[d.name] = d.axioms
                elif isinstance(d, TypeDef):
                    claimed_axioms[d.name] = LAW_AXIOMS
                elif isinstance(d, DataType):
                    claimed_axioms[d.name] = IND_AXIOMS
                elif isinstance(d, Specification):
                    claimed_axioms[d.name] = claimed_axioms[d.theorem.name]
                continue
            if isinstance(d, Axiom):
                bundle_declarations.append(axiom_json[d.name])
                hashes[d.name] = axiom_json[d.name]["hash"]
                continue
            d.status, d.axioms, d.external = Status.UNPROVEN, None, frozenset()
            if d._proof is None and d.attestation is not None:
                att = d.attestation
                expected_hash = statement_hash(d)
                if att.theorem != d.name or att.statement_hash != expected_hash:
                    diag = Diagnostic(
                        "environment",
                        f"attestation for {d.name} does not match its statement",
                    )
                    outcome[d.name] = TheoremResult(d.name, Status.REJECTED, (diag,), None)
                    continue
                ext_decl: dict[str, Any] = {
                    "kind": "axiom",
                    "name": d.name,
                    "statement": d.statement.to_json(),
                }
                _add_sort_params(ext_decl, d.statement)
                ext_decl["hash"] = declaration_hash(ext_decl)
                bundle_declarations.append(ext_decl)
                hashes[d.name] = ext_decl["hash"]
                claimed_axioms[d.name] = frozenset({d.name})
                external_theorems.add(d.name)
                check_policy[d.name] = ext_decl["hash"]
                continue
            recorder = None
            if trace and d.theory is self and d._proof is not None:
                recorder = recorders[d.name] = Recorder()
            result, decl = self._elaborate(
                d, declarations, position, hashes, claimed_axioms, recorder, external_theorems
            )
            if decl is None:
                outcome[d.name] = result
                continue
            bundle_declarations.append(decl)
            hashes[d.name] = decl["hash"]
            claimed_axioms[d.name] = frozenset(decl["axioms"])

        if _uses_l5(bundle_declarations):
            self._fragment = "L5"
        elif any(isinstance(d, TypeDef | Specification) for d in declarations):
            if any(
                d.get("kind") == "axiom" and d.get("name") == "hol.choice.unique_choice"
                for d in bundle_declarations
            ):
                self._fragment = "L5"
            else:
                self._fragment = "L4T"
        elif _uses_higher_order(bundle_declarations):
            self._fragment = "L4"
        elif any(isinstance(d, Definition) for d in declarations):
            self._fragment = "L2D"
        elif _uses_sort_params(bundle_declarations):
            self._fragment = "L2S"
        elif _uses_equality(bundle_declarations):
            self._fragment = "L2"
        elif any(isinstance(d, Sort | Const) for d in declarations):
            self._fragment = "L1"  # a constant needs L1 even without a sort (e.g. p : Prop)
        else:
            self._fragment = "L0"
        bundle = self._bundle(bundle_declarations)
        verifier = check_bundle_isolated if isolated else check_bundle
        report = verifier(canonical_json(bundle), check_policy)
        verified: list[dict[str, Any]] = []
        rejected: list[DeclarationIssue] = []
        if not report.bundle_ok:
            assert report.bundle_error is not None
            error = report.bundle_error
            stage = "environment" if error.code == E_AXIOM_NOT_ALLOWED else "kernel"
            message = f"{error.message} ({error.path})"
            if error.code == E_AXIOM_NOT_ALLOWED and "'hol." in error.message:
                message += "; check with allowed_axioms=EXTENSIONAL_AXIOMS (language-spec §18.5)"
            diagnostic = Diagnostic(stage, message, code=error.code)
            rejected.append(DeclarationIssue(self.name, "bundle", diagnostic))
            for decl in bundle_declarations:
                if decl["kind"] == "theorem" or decl["name"] in external_theorems:
                    outcome[decl["name"]] = TheoremResult(
                        decl["name"], Status.REJECTED, (diagnostic,), None
                    )
        else:
            by_name = {decl["name"]: decl for decl in bundle_declarations}
            for r in report.results:
                if r.name in external_theorems:
                    if r.status != REJECTED:
                        outcome[r.name] = TheoremResult(
                            r.name,
                            Status.EXTERNAL_VERIFIED,
                            (),
                            frozenset(),
                            external=frozenset({r.name}),
                        )
                    else:
                        assert r.error is not None
                        diagnostic = Diagnostic(
                            "kernel", f"{r.error.message} ({r.error.path})", code=r.error.code
                        )
                        outcome[r.name] = TheoremResult(
                            r.name, Status.REJECTED, (diagnostic,), None
                        )
                    continue
                if r.kind != "theorem":
                    if r.status != REJECTED:
                        verified.append(by_name[r.name])
                        continue
                    assert r.error is not None
                    diagnostic = Diagnostic(
                        "kernel", f"{r.error.message} ({r.error.path})", code=r.error.code
                    )
                    rejected.append(DeclarationIssue(r.name, r.kind, diagnostic))
                elif r.status == VERIFIED:
                    all_axioms = frozenset(r.axioms or ())
                    ext_deps = all_axioms & external_theorems
                    real_axioms = all_axioms - external_theorems
                    if ext_deps:
                        outcome[r.name] = TheoremResult(
                            r.name,
                            Status.EXTERNAL_VERIFIED,
                            (),
                            real_axioms,
                            external=ext_deps,
                        )
                    else:
                        outcome[r.name] = TheoremResult(r.name, Status.VERIFIED, (), real_axioms)
                        verified.append(by_name[r.name])
                else:
                    assert r.error is not None
                    diagnostic = Diagnostic(
                        "kernel", f"{r.error.message} ({r.error.path})", code=r.error.code
                    )
                    outcome[r.name] = TheoremResult(r.name, Status.REJECTED, (diagnostic,), None)

        results: list[TheoremResult] = []
        for d in declarations:
            if isinstance(d, Theorem):
                result = outcome[d.name]
                d.status, d.axioms, d.external = result.status, result.axioms, result.external
                if d.name in recorders:
                    steps = recorders[d.name].trace(d.name, d.statement, result.status)
                    result = replace(result, trace=steps)
                results.append(result)
        self._export = self._bundle(verified)  # without rejected declarations
        return CheckReport(self.name, tuple(results), tuple(rejected))

    def export(
        self, path: str | Path, format_version: int = 2, compress: bool | None = None
    ) -> Path:
        """Write the self-contained certificate bundle of the last `check()` (kernel-spec §6)
        as compact JSON: by default in format 2, which writes repeated subtrees once
        (§22), or in format 1 when `format_version=1`. With `compress` (default: when the
        path ends in `.gz`) the file is gzip. Hashes are the same in every form."""
        from axiomweave.language.sharing import compress as gzip_bytes
        from axiomweave.language.sharing import share

        if self._export is None:
            raise AxwError("call check() before export()")
        if format_version not in (1, 2):
            raise AxwTypeError(f"format_version must be 1 or 2, got {format_version!r}")
        target = Path(path)
        bundle = self._export if format_version == 1 else share(self._export)
        data = (json.dumps(bundle, separators=(",", ":")) + "\n").encode("utf-8")
        if compress if compress is not None else target.suffix == ".gz":
            data = gzip_bytes(data)
        target.write_bytes(data)
        return target

    # --- internals --------------------------------------------------------------

    @staticmethod
    def _policy(
        allowed: Iterable[str] | None, axiom_json: dict[str, dict[str, Any]]
    ) -> dict[str, str]:
        names = list(STANDARD_AXIOMS) if allowed is None else allowed
        if isinstance(names, str):
            raise AxwTypeError("allowed_axioms must be a collection of names, not a string")
        policy: dict[str, str] = {}
        for name in names:
            if name in EXTENSIONAL_AXIOMS:  # the standard and extensional policies (§18.5)
                policy[name] = EXTENSIONAL_AXIOMS[name]
            elif name in axiom_json:
                policy[name] = axiom_json[name]["hash"]
            else:
                raise DeclarationError(f"allowed axiom {name!r} is not declared")
        return policy

    def _elaborate(
        self,
        theorem: Theorem,
        declarations: list[Declaration],
        position: dict[int, int],
        hashes: dict[str, str],
        claimed_axioms: dict[str, frozenset[str]],
        recorder: Recorder | None = None,
        external_theorems: set[str] | None = None,
    ) -> tuple[TheoremResult, dict[str, Any] | None]:
        """Run the proof function; return the result so far and the bundle declaration."""

        def unproven(*diagnostics: Diagnostic) -> tuple[TheoremResult, None]:
            return TheoremResult(theorem.name, Status.UNPROVEN, diagnostics, None), None

        if theorem._proof is None:
            return unproven()

        def resolve(target: object) -> DeclRef:
            if isinstance(target, str):  # internal lookup by canonical name (ctx.induction)
                found = next((d for d in declarations if d.name == target), None)
                if found is None:
                    raise DeclarationError(
                        f"{target} is not in the environment of {self.name}; import its theory"
                    )
                target = found
            if not isinstance(target, _REFERABLE):  # sorts, constants
                raise AxwTypeError(f"thm expects a Theorem, Axiom or Definition, got {target!r}")
            if isinstance(target, NatRecLaw):
                return DeclRef(
                    "nat_rec",
                    NAT_REC_NAME,
                    "",
                    target.statement,
                    target.param_order,
                    ctors=(target.ctor,),
                )
            ind_law = target if isinstance(target, InductiveLaw) else None
            if ind_law is not None:
                target = ind_law.datatype
            law = target if isinstance(target, TypedefLaw) else None
            if law is not None:
                target = law.typedef
            index = position.get(id(target))
            if index is None:
                raise DeclarationError(
                    f"{target.name} is not in the environment of {self.name}; import its theory"
                )
            if index >= position[id(theorem)]:
                raise DeclarationError(f"{target.name} is not declared before {theorem.name}")
            if target.name not in hashes:
                raise DeclarationError(f"{target.name} has no elaborated proof")
            if ind_law is not None:
                return DeclRef(
                    ind_law.rule,
                    target.name,
                    hashes[target.name],
                    ind_law.statement,
                    ind_law.param_order,
                    ctors=ind_law.ctors,
                )
            if isinstance(target, DataType):  # for ctx.induction / ctx.cases
                return DeclRef(
                    "inductive",
                    target.name,
                    hashes[target.name],
                    target.induct_law.statement,
                    tuple(p.name for p in target.params),
                )
            if law is not None:
                return DeclRef(law.rule, target.name, hashes[target.name], law.statement)
            if isinstance(target, TypeDef):  # for ctx.lift
                return DeclRef(
                    "typedef", target.name, hashes[target.name], target.pred_law.statement
                )
            if isinstance(target, Specification):
                return DeclRef("spec", target.name, hashes[target.name], target.law)
            if isinstance(target, Definition):
                assert target.statement is not None
                params = tuple(p.name for p in target.type_params)
                return DeclRef(
                    "definition", target.name, hashes[target.name], target.statement, params
                )
            is_ext = external_theorems is not None and target.name in external_theorems
            kind = "axiom" if (isinstance(target, Axiom) or is_ext) else "theorem"
            params = tuple(p.name for p in target.statement.sort_params())
            return DeclRef(kind, target.name, hashes[target.name], target.statement, params)

        def candidates() -> list[tuple[object, frozenset[str]]]:
            before = declarations[: position[id(theorem)]]
            return [
                (d, frozenset({d.name}) if isinstance(d, Axiom) else claimed_axioms[d.name])
                for d in before
                if isinstance(d, Axiom | Theorem) and d.name in hashes
            ]

        ctx = ProofContext(theorem.statement, resolve, candidates)
        ctx._recorder = recorder
        try:
            theorem._proof(ctx)
        except Exception as exc:  # noqa: BLE001 - any failure of the proof script rejects it
            diagnostic = Diagnostic(
                "elaboration",
                f"{type(exc).__name__}: {exc}",
                location=_location(exc, theorem._proof),
                goals=str(ctx),
            )
            return TheoremResult(theorem.name, Status.REJECTED, (diagnostic,), None), None

        try:
            derivation = ctx.finish()
        except AxwError as exc:  # e.g. a term whose variable is not in scope
            diagnostic = Diagnostic("elaboration", f"{type(exc).__name__}: {exc}")
            return TheoremResult(theorem.name, Status.REJECTED, (diagnostic,), None), None
        if derivation is None:
            return unproven(
                Diagnostic("elaboration", "proof ended with open goals", goals=str(ctx))
            )

        decl: dict[str, Any] = {
            "kind": "theorem",
            "name": theorem.name,
            "statement": theorem.statement.to_json(),
            "proof": derivation,
        }
        _add_sort_params(decl, theorem.statement)
        decl["hash"] = declaration_hash(decl)
        decl["axioms"] = sorted(_axioms_of(derivation, claimed_axioms))
        pending = TheoremResult(theorem.name, Status.UNPROVEN, (), None)
        return pending, decl

    def _bundle(self, declarations: list[dict[str, Any]]) -> dict[str, Any]:
        bundle: dict[str, Any] = {
            "format": "axwp",
            "format_version": 1,
            "spec_version": "0.1",
            "fragment": self._fragment,
            "kernel_version": _package_version(),
            "theory": self.name,
            "declarations": declarations,
        }
        bundle["bundle_hash"] = bundle_hash(bundle)
        return bundle


def _apply(const: Const, *args: Term) -> Term:
    result = const(*args)
    assert isinstance(result, Term)
    return result


def _closure(variables: Sequence[Term], body: Prop) -> Prop:
    return ForAll(list(variables), body) if variables else body


def _mentions(term: Term, handle: Const, allowed: Term | None) -> bool:
    """True if handle occurs in term other than as the term `allowed`."""
    if allowed is not None and term == allowed:
        return False
    node = term._node
    tag = node[0]
    if tag in ("app", "papp"):
        return node[1] == handle or any(_mentions(a, handle, allowed) for a in node[2])
    if tag == "call":
        return _mentions(node[1], handle, allowed) or any(
            _mentions(a, handle, allowed) for a in node[2]
        )
    if tag == "lam":
        return _mentions(node[2], handle, allowed)
    if tag == "prop":
        prop: Prop = node[1]
        for sub in prop.subprops():
            if sub.tag == "pred" and sub._node[1] == handle:
                return True
            if any(_mentions(t, handle, allowed) for t in sub.terms()):
                return True
    return False


_L5_RULES = frozenset({"ind_inj", "ind_distinct", "ind_induct", "ind_rec", "nat_rec"})


def _uses_l5(value: Any) -> bool:
    """True if a bundle uses a fragment L5 construct (kernel-spec §21)."""
    if isinstance(value, list):
        if value and value[0] in ("ty", "papp"):
            return True
        return any(_uses_l5(v) for v in value)
    if isinstance(value, dict):
        if value.get("kind") == "inductive":
            return True
        if value.get("kind") == "definition":
            if "type_params" in value:
                return True
            if value.get("result") == "prop" or isinstance(value.get("result"), list):
                return True
            if any(isinstance(a, list) or a == "prop" for a in value.get("args", ())):
                return True
            if _uses_higher_order(value.get("statement")):
                return True
        rule = value.get("rule")
        if rule in _L5_RULES or (rule == "def" and "types" in value):
            return True
        return any(_uses_l5(v) for v in value.values())
    return False


def _add_sort_params(decl: dict[str, Any], statement: Prop) -> None:
    """Record the sort parameters of an L2S statement (kernel-spec §16.2)."""
    params = statement.sort_params()
    if params:
        decl["sort_params"] = [p.name for p in params]


def _uses_sort_params(value: Any) -> bool:
    """True if a declaration JSON uses an L2S construct (language-spec §15.4)."""
    if isinstance(value, list):
        return any(_uses_sort_params(v) for v in value)
    if isinstance(value, dict):
        if "sort_params" in value or "sorts" in value:
            return True
        return any(_uses_sort_params(v) for v in value.values())
    return False


_L4_TAGS = frozenset({"lam", "call", "fun"})


def _higher_type(value: Any) -> bool:
    return value == "prop" or isinstance(value, list)


def _not_first_order_term(value: Any) -> bool:
    """A term position holding something other than a variable or constant application:
    in fragment L4 a proposition used as a term."""
    return isinstance(value, list) and bool(value) and value[0] not in ("var", "app")


def _uses_higher_order(value: Any) -> bool:
    """True if a declaration JSON uses an L4 construct (language-spec §18.7): a "lam" or
    "call" term, a function type, the type Prop at a binder, parameter or sort argument,
    or a proposition where earlier fragments allow only terms."""
    if isinstance(value, list):
        if value and isinstance(value[0], str) and value[0] in _L4_TAGS:
            return True
        if len(value) == 3 and value[0] in ("forall", "exists") and _higher_type(value[1]):
            return True
        if len(value) == 3 and value[0] == "eq" and any(map(_not_first_order_term, value[1:])):
            return True
        applied = len(value) == 3 and value[0] in ("pvar", "pred", "app")
        if applied and isinstance(value[2], list) and any(map(_not_first_order_term, value[2])):
            return True
        return any(_uses_higher_order(v) for v in value)
    if isinstance(value, dict):
        if value.get("rule") == "all_i" and _higher_type(value.get("sort")):
            return True
        for key in ("term", "witness"):
            if value.get("rule") in ("all_e", "ex_i", "eq_refl") and _not_first_order_term(
                value.get(key)
            ):
                return True
        if any(_higher_type(p) for p in value.get("params", ())):
            return True
        sorts = value.get("sorts")
        if isinstance(sorts, dict) and any(_higher_type(s) for s in sorts.values()):
            return True
        return any(_uses_higher_order(v) for v in value.values())
    return False


def _uses_equality(value: Any) -> bool:
    """True if a declaration JSON uses an L2 construct (language-spec §13.4)."""
    if isinstance(value, list):
        if value and value[0] == "eq":
            return True
        return any(_uses_equality(v) for v in value)
    if isinstance(value, dict):
        if value.get("rule") in ("eq_refl", "eq_e"):
            return True
        return any(_uses_equality(v) for v in value.values())
    return False


def _axioms_of(node: dict[str, Any], claimed: dict[str, frozenset[str]]) -> set[str]:
    """Axiom dependencies of a derivation (logic-spec §8.4); the kernel re-checks them."""
    rule = node["rule"]
    if rule == "ax":
        return {node["name"]}
    if rule in ("ind_inj", "ind_distinct", "ind_induct"):
        return set(IND_AXIOMS)
    if rule == "ind_rec":
        return set(REC_AXIOMS)
    if rule == "nat_rec":
        return set(NAT_REC_AXIOMS)
    if rule in ("thm", "def", "spec", "typedef_pred", "typedef_inj", "typedef_lift"):
        return set(claimed.get(node["name"], ()))
    result: set[str] = set()
    for value in node.values():
        if isinstance(value, dict) and isinstance(value.get("rule"), str):
            result |= _axioms_of(value, claimed)
    return result


def _location(exc: BaseException, function: Callable[..., object]) -> str | None:
    filename = function.__code__.co_filename
    frames = [f for f in traceback.extract_tb(exc.__traceback__) if f.filename == filename]
    return f"{frames[-1].filename}:{frames[-1].lineno}" if frames else None


def _package_version() -> str:
    try:
        return metadata.version("axiomweave")
    except metadata.PackageNotFoundError:
        return "unknown"
