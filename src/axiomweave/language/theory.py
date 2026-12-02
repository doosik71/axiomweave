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
    Prop,
    Sort,
    SortParam,
    Term,
    Var,
    as_type,
    base_sorts,
    is_local_name,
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
    declaration_hash,
)
from axiomweave.kernel.axioms import ARITH_STATEMENTS
from axiomweave.kernel.errors import E_AXIOM_NOT_ALLOWED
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
        self._proof: ProofFunction | None = None
        self.source: tuple[str, int] | None = None  # (file, line) of the statement function

    def __repr__(self) -> str:
        return f"<Theorem {self.name}: {self.statement} ({self.status.value})>"


class Definition(Const):
    """Handle of a function defined with `thy.define` or `thy.define_rec`
    (language-spec §17). It builds terms like a constant; `ctx.thm(handle)` gives
    the defining statement."""

    __slots__ = ("recursive", "statement")

    def __init__(
        self, name: str, short: str, args: tuple[Sort, ...], result: Sort, theory: object
    ) -> None:
        super().__init__(name, short, args, result, theory)
        self.statement: Prop | None = None
        self.recursive = False

    @property
    def axioms(self) -> frozenset[str]:
        """The axioms a use of the definition depends on (logic-spec §17.2)."""
        return frozenset(ARITH_STATEMENTS) if self.recursive else frozenset()

    def __repr__(self) -> str:
        return f"<Definition {self.name}: {self.statement}>"

    def __call__(self, *args: Term) -> Term:
        result = super().__call__(*args)
        assert isinstance(result, Term)  # a definition defines a function
        return result

    def to_json(self) -> dict[str, Any]:
        assert self.statement is not None and self.result is not None
        return {
            "kind": "definition",
            "name": self.name,
            "args": [s.name for s in self.args],
            "result": self.result.name,
            "statement": self.statement.to_json(),
        }


Declaration = Axiom | Theorem | Sort | Const
# What `ctx.thm` (and `ctx.lift`, for a TypeDef) may refer to.
_REFERABLE = (Axiom, Theorem, Definition, TypeDef, TypedefLaw, Specification)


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

    # --- definitions (language-spec §17) ----------------------------------------------

    def define(
        self, name: str, args: Sequence[Sort], result: Sort, body: Callable[..., Term]
    ) -> Definition:
        """Define f(x1, …, xk) = body(x1, …, xk) explicitly."""
        handle = self._new_definition(name, args, result)
        xs = self._parameters(body, handle.args, handle.name, "body")
        value = self._value(handle, body(*xs), xs, None, "body")
        statement = _closure(xs, Eq(handle(*xs), value))
        return self._add_definition(handle, statement)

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

    def _new_definition(self, name: str, args: Sequence[Sort], result: object) -> Definition:
        if not is_local_name(name):
            raise DeclarationError(f"invalid definition name {name!r}")
        arg_sorts = tuple(args)
        for sort in arg_sorts:
            if not isinstance(sort, Sort):
                raise AxwTypeError(f"definition argument sorts must be Sort objects, got {sort!r}")
        if not isinstance(result, Sort):
            raise AxwTypeError(
                f"a definition defines a function: result must be a Sort, got {result!r}"
            )
        full = self._new_name(name)
        for sort in (*arg_sorts, result):
            self._require_visible(sort, full)
        return Definition(full, name, arg_sorts, result, self)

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
        if value.sort != handle.result:
            raise DeclarationError(
                f"{handle.name}: {what} has sort {value.sort}, expected {handle.result}"
            )
        extra = value.free_vars() - {x.key for x in xs}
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
            for name in (d.name, d.rep_const.name) if isinstance(d, TypeDef) else (d.name,):
                if name in names:
                    raise DeclarationError(f"{name} is declared twice in the environment")
                names.add(name)
        return declarations

    # --- checking ---------------------------------------------------------------

    def check(
        self, allowed_axioms: Iterable[str] | None = None, *, trace: bool = False
    ) -> CheckReport:
        """Elaborate all proofs and verify them with the kernel (language-spec §5.6). With
        trace=True the proofs of this theory's theorems are recorded step by step for
        display (tooling-spec §5.5); this changes no result."""
        declarations = self.environment()
        recorders: dict[str, Recorder] = {}
        position = {id(d): i for i, d in enumerate(declarations)}
        axiom_json = {d.name: d.to_json() for d in declarations if isinstance(d, Axiom)}
        policy = self._policy(allowed_axioms, axiom_json)

        bundle_declarations: list[dict[str, Any]] = []
        hashes: dict[str, str] = {}
        claimed_axioms: dict[str, frozenset[str]] = {}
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
                if isinstance(d, Definition | TypeDef | Specification):
                    hashes[d.name] = signature_decl["hash"]
                if isinstance(d, Definition):
                    claimed_axioms[d.name] = d.axioms
                elif isinstance(d, TypeDef):
                    claimed_axioms[d.name] = LAW_AXIOMS
                elif isinstance(d, Specification):
                    claimed_axioms[d.name] = claimed_axioms[d.theorem.name]
                continue
            if isinstance(d, Axiom):
                bundle_declarations.append(axiom_json[d.name])
                hashes[d.name] = axiom_json[d.name]["hash"]
                continue
            d.status, d.axioms = Status.UNPROVEN, None
            recorder = None
            if trace and d.theory is self and d._proof is not None:
                recorder = recorders[d.name] = Recorder()
            result, decl = self._elaborate(
                d, declarations, position, hashes, claimed_axioms, recorder
            )
            if decl is None:
                outcome[d.name] = result
                continue
            bundle_declarations.append(decl)
            hashes[d.name] = decl["hash"]
            claimed_axioms[d.name] = frozenset(decl["axioms"])

        if any(isinstance(d, TypeDef | Specification) for d in declarations):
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
        report = check_bundle(canonical_json(bundle), policy)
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
                if decl["kind"] == "theorem":
                    outcome[decl["name"]] = TheoremResult(
                        decl["name"], Status.REJECTED, (diagnostic,), None
                    )
        else:
            by_name = {decl["name"]: decl for decl in bundle_declarations}
            for r in report.results:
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
                    axioms = frozenset(r.axioms or ())
                    outcome[r.name] = TheoremResult(r.name, Status.VERIFIED, (), axioms)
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
                d.status, d.axioms = result.status, result.axioms
                if d.name in recorders:
                    steps = recorders[d.name].trace(d.name, d.statement, result.status)
                    result = replace(result, trace=steps)
                results.append(result)
        self._export = self._bundle(verified)  # without rejected declarations
        return CheckReport(self.name, tuple(results), tuple(rejected))

    def export(self, path: str | Path) -> Path:
        """Write the self-contained certificate bundle of the last `check()` (kernel-spec §6)
        as compact JSON: deep proofs would be many times larger when indented."""
        if self._export is None:
            raise AxwError("call check() before export()")
        target = Path(path)
        text = json.dumps(self._export, separators=(",", ":"))
        target.write_text(text + "\n", encoding="utf-8")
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
                return DeclRef("definition", target.name, hashes[target.name], target.statement)
            kind = "axiom" if isinstance(target, Axiom) else "theorem"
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
    if node[0] != "app":
        return False
    return node[1] == handle or any(_mentions(a, handle, allowed) for a in node[2])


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
    if node["rule"] == "ax":
        return {node["name"]}
    if node["rule"] in ("thm", "def", "spec", "typedef_pred", "typedef_inj", "typedef_lift"):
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
