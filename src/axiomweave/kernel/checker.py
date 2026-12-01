"""Kernel entry point: bundle checking stages and the report (kernel-spec §8, §10, §18,
§19, §20)."""

from collections.abc import Mapping
from dataclasses import dataclass, replace

from axiomweave.kernel.axioms import EXTENSIONAL_AXIOMS
from axiomweave.kernel.certificate import (
    DEFAULT_LIMITS,
    FIRST_ORDER,
    HIGHER_ORDER,
    PROP_RESULT,
    PROP_TYPE,
    Declaration,
    Limits,
    PropTable,
    bundle_hash,
    check_bundle_header,
    decode_declaration,
    parse_json,
)
from axiomweave.kernel.errors import (
    E_AXIOM_NOT_ALLOWED,
    E_AXIOMS_MISMATCH,
    E_CONCLUSION_MISMATCH,
    E_DEFINITION,
    E_DUPLICATE_DECL,
    E_HASH_MISMATCH,
    E_INTERNAL,
    E_LIMIT,
    E_TYPE,
    E_UNKNOWN_DECL,
    Diagnostic,
    KernelError,
)
from axiomweave.kernel.rules import (
    SORT_KINDS,
    Accepted,
    Checker,
    Environment,
    check_definition,
    check_statement,
    curried,
    first_order_definition,
    mentions_extension,
    split_over,
    type_of,
)

VERIFIED = "VERIFIED"
ACCEPTED = "ACCEPTED"
REJECTED = "REJECTED"


@dataclass(frozen=True)
class DeclarationResult:
    name: str
    kind: str
    status: str
    error: Diagnostic | None
    axioms: tuple[str, ...] | None  # computed dependencies of a verified theorem


@dataclass(frozen=True)
class KernelReport:
    bundle_ok: bool
    bundle_error: Diagnostic | None
    results: tuple[DeclarationResult, ...]

    @property
    def ok(self) -> bool:
        return self.bundle_ok and all(r.status != REJECTED for r in self.results)


def check_bundle(
    data: bytes,
    allowed_axioms: Mapping[str, str],
    limits: Limits = DEFAULT_LIMITS,
) -> KernelReport:
    """Check a certificate bundle. Never raises; every failure is a rejection."""
    try:
        declarations = _check_bundle_level(data, allowed_axioms, limits)
    except KernelError as exc:
        return KernelReport(False, exc.diagnostic, ())
    except Exception as exc:  # noqa: BLE001 - internal errors must become rejections
        return KernelReport(False, Diagnostic(E_INTERNAL, "$", repr(exc)), ())

    table, decls, fragment = declarations
    env: Environment = {}
    results = tuple(_check_declaration(env, table, d, limits, fragment) for d in decls)
    return KernelReport(True, None, results)


def _check_bundle_level(
    data: bytes, allowed_axioms: Mapping[str, str], limits: Limits
) -> tuple[PropTable, list[Declaration], str]:
    """Stages 1-5 (kernel-spec §8.2). Any failure rejects the whole bundle."""
    value = parse_json(data, limits)  # stage 1
    bundle = check_bundle_header(value, limits)  # stage 2
    if bundle_hash(bundle) != bundle["bundle_hash"]:
        raise KernelError(E_HASH_MISMATCH, "$.bundle_hash", "bundle hash does not match")

    table = PropTable()
    fragment = bundle["fragment"]
    decls = [
        decode_declaration(v, i, table, fragment) for i, v in enumerate(bundle["declarations"])
    ]

    seen: set[str] = set()  # stage 4; a typedef also declares its rep (kernel-spec §20.2)
    for d in decls:
        for name in (d.name, d.name + ".rep") if d.kind == "typedef" else (d.name,):
            if name in seen:
                raise KernelError(E_DUPLICATE_DECL, f"{d.path}.name", f"duplicate name {name!r}")
            seen.add(name)

    for d in decls:  # stage 5
        if d.kind == "axiom" and allowed_axioms.get(d.name) != d.computed_hash:
            raise KernelError(
                E_AXIOM_NOT_ALLOWED, d.path, f"axiom {d.name!r} is not in the allow list"
            )

    # (D8) With a typedef, the only axiom with sort parameters is the standard hol.funext,
    # whatever the allow list says (kernel-spec §20.2, logic-spec §19.6).
    if any(d.kind == "typedef" for d in decls):
        for d in decls:
            standard = d.computed_hash == EXTENSIONAL_AXIOMS["hol.funext"]
            if d.kind == "axiom" and d.sort_params and not standard:
                raise KernelError(
                    E_DEFINITION,
                    d.path,
                    f"axiom {d.name!r} has sort parameters; with a typedef only the "
                    "standard hol.funext may",
                )
    return table, decls, fragment


def _check_declaration(
    env: Environment, table: PropTable, d: Declaration, limits: Limits, fragment: str
) -> DeclarationResult:
    """Stage 6 for one declaration (kernel-spec §8.3, §13.8)."""
    try:
        if d.recorded_hash != d.computed_hash:
            raise KernelError(E_HASH_MISMATCH, f"{d.path}.hash", "declaration hash does not match")
        if d.kind == "sort":
            env[d.name] = Accepted("sort", d.computed_hash, rank=d.index)
            return DeclarationResult(d.name, d.kind, ACCEPTED, None, None)
        if d.kind == "const":
            for i, sort in enumerate(d.args):
                _require_sort(env, sort, f"{d.path}.args[{i}]")
            if d.result != PROP_RESULT:
                _require_sort(env, d.result, f"{d.path}.result")
            for sort in (*d.args, d.result):  # (D9) kernel-spec §20.2
                if env.get(sort, _NONE).kind == "typedef":
                    raise KernelError(
                        E_DEFINITION,
                        d.path,
                        f"a constant over the typedef {sort!r} must be introduced by a spec",
                    )
            env[d.name] = Accepted("const", d.computed_hash, args=d.args, result=d.result)
            return DeclarationResult(d.name, d.kind, ACCEPTED, None, None)
        if d.kind == "definition":
            if fragment in HIGHER_ORDER:
                assert d.statement is not None
                first_order_definition(table, d.statement, f"{d.path}.statement")
            _check_definition(env, table, d)
            return DeclarationResult(d.name, d.kind, ACCEPTED, None, None)
        if d.kind == "typedef":
            _check_typedef(env, table, d)
            return DeclarationResult(d.name, d.kind, ACCEPTED, None, None)
        if d.kind == "spec":
            _check_spec(env, table, d, limits)
            return DeclarationResult(d.name, d.kind, ACCEPTED, None, None)

        assert d.statement is not None
        typed = fragment in FIRST_ORDER
        higher_order = fragment in HIGHER_ORDER
        params = frozenset(d.sort_params)
        signature = (
            check_statement(env, table, d.statement, f"{d.path}.statement", params, higher_order)
            if typed
            else {}
        )
        if d.kind == "axiom":
            env[d.name] = Accepted(
                "axiom",
                d.computed_hash,
                d.statement,
                signature=signature,
                sort_params=d.sort_params,
            )
            return DeclarationResult(d.name, d.kind, ACCEPTED, None, None)

        assert d.proof is not None
        table.set_budget(limits.max_nodes)
        if higher_order:  # normalization limits (kernel-spec §19.7)
            table.set_normalization(limits.max_depth, limits.max_beta, limits.max_nesting)
        try:
            checker = Checker(env, table, typed, params, higher_order)
            conclusion, axioms = checker.infer((), {}, d.proof)
        except RecursionError:
            raise KernelError(
                E_LIMIT, f"{d.path}.proof", "normalization exceeds the recursion limit"
            ) from None
        finally:
            table.set_budget(None)
            table.set_normalization(None, None, None)
        if conclusion != d.statement:
            raise KernelError(
                E_CONCLUSION_MISMATCH,
                f"{d.path}.proof",
                f"proof concludes {table.show(conclusion)}, statement is {table.show(d.statement)}",
            )
        computed = tuple(sorted(axioms))
        if computed != d.recorded_axioms:
            raise KernelError(
                E_AXIOMS_MISMATCH,
                f"{d.path}.axioms",
                f"recorded {list(d.recorded_axioms)}, computed {list(computed)}",
            )
        env[d.name] = Accepted(
            "theorem", d.computed_hash, d.statement, axioms, signature, sort_params=d.sort_params
        )
        return DeclarationResult(d.name, d.kind, VERIFIED, None, computed)
    except KernelError as exc:
        return DeclarationResult(d.name, d.kind, REJECTED, exc.diagnostic, None)
    except Exception as exc:  # noqa: BLE001 - internal errors must become rejections
        error = Diagnostic(E_INTERNAL, d.path, repr(exc))
        return DeclarationResult(d.name, d.kind, REJECTED, error, None)


def _check_definition(env: Environment, table: PropTable, d: Declaration) -> None:
    """A definition declaration (kernel-spec §18.3); on success f joins the environment."""
    for i, sort in enumerate(d.args):
        _require_sort(env, sort, f"{d.path}.args[{i}]")
    if d.result == PROP_RESULT:
        raise KernelError(E_DEFINITION, f"{d.path}.result", "a definition must define a function")
    _require_sort(env, d.result, f"{d.path}.result")
    assert d.statement is not None
    accepted = Accepted("definition", d.computed_hash, d.statement, args=d.args, result=d.result)
    env[d.name] = accepted  # the statement mentions f; removed again if a check fails
    try:
        signature = check_statement(env, table, d.statement, f"{d.path}.statement")
        if signature:
            raise KernelError(
                E_DEFINITION,
                f"{d.path}.statement",
                f"a definition may not use schematic variables {sorted(signature)}",
            )
        axioms = check_definition(env, table, d.name, d.args, d.statement, f"{d.path}.statement")
        extension = mentions_extension(env, table, (*d.args, d.result), d.statement)
        if extension and axioms:  # (D10) a primitive recursion; kernel-spec §20.2
            raise KernelError(
                E_DEFINITION,
                f"{d.path}.statement",
                "a recursive definition may not depend on a typedef or spec",
            )
    except BaseException:
        del env[d.name]
        raise
    env[d.name] = replace(accepted, axioms=axioms, extension=extension)


def _check_typedef(env: Environment, table: PropTable, d: Declaration) -> None:
    """A typedef (kernel-spec §20.2); on success its sort and rep join the environment."""
    domain, rho = split_over(d.over)
    path = f"{d.path}.over"
    for i, sort in enumerate((*domain, rho)):
        if isinstance(sort, tuple) or (sort == PROP_TYPE and i < len(domain)):
            raise KernelError(E_DEFINITION, path, "the underlying type must be S1 → … → Sn → ρ")
        if sort == PROP_TYPE:
            continue
        if "." not in sort:  # declared sorts have dotted names (kernel-spec §19.2)
            raise KernelError(E_DEFINITION, path, f"sort parameter {sort!r} in a typedef")
        _require_sort(env, sort, path)
    for axiom in ("hol.funext", "hol.propext"):
        decl = env.get(axiom)
        if decl is None or decl.kind != "axiom" or decl.hash != EXTENSIONAL_AXIOMS[axiom]:
            raise KernelError(
                E_DEFINITION, d.path, f"a typedef needs the standard extensionality axiom {axiom!r}"
            )
    assert d.pred is not None
    if table.atoms(d.pred) or table.loose(d.pred):
        raise KernelError(
            E_DEFINITION,
            f"{d.path}.pred",
            "the predicate must be closed and without schematic variables",
        )
    actual = type_of(env, table, d.pred, (), f"{d.path}.pred")
    if actual != ("fun", d.over, PROP_TYPE):
        raise KernelError(E_TYPE, f"{d.path}.pred", "the predicate must have type over → Prop")
    env[d.name] = Accepted(
        "typedef", d.computed_hash, extension=True, rank=d.index, over=d.over, pred=d.pred
    )
    result = PROP_RESULT if rho == PROP_TYPE else rho
    env[d.name + ".rep"] = Accepted(
        "const", d.computed_hash, args=(d.name, *domain), result=result, extension=True
    )


def _check_spec(env: Environment, table: PropTable, d: Declaration, limits: Limits) -> None:
    """A constant specification (kernel-spec §20.2): the constant and its law join the
    environment."""
    for i, sort in enumerate(d.args):
        _require_sort(env, sort, f"{d.path}.args[{i}]")
    if d.result != PROP_RESULT:
        _require_sort(env, d.result, f"{d.path}.result")
    theorem = env.get(d.exists)
    if theorem is None or theorem.kind != "theorem":
        raise KernelError(
            E_UNKNOWN_DECL, f"{d.path}.exists", f"no verified theorem named {d.exists!r}"
        )
    if d.exists_hash != theorem.hash:
        raise KernelError(
            E_HASH_MISMATCH, f"{d.path}.exists_hash", f"hash does not match {d.exists!r}"
        )
    assert theorem.statement is not None
    if theorem.sort_params or table.atoms(theorem.statement):
        raise KernelError(E_DEFINITION, f"{d.path}.exists", "the existence theorem must be closed")
    node = table.nodes[theorem.statement]
    result = PROP_TYPE if d.result == PROP_RESULT else d.result
    if node[0] != "exists" or node[1] != curried(d.args, result):
        raise KernelError(
            E_DEFINITION,
            f"{d.path}.exists",
            f"{d.exists!r} must state the existence of a value of the constant's type",
        )
    n = len(d.args)
    variables = tuple(table.make(("var", i)) for i in reversed(range(n)))
    constant = table.make(("pred" if d.result == PROP_RESULT else "app", d.name, variables))
    for sort in reversed(d.args):
        constant = table.make(("lam", sort, constant))
    table.set_budget(limits.max_nodes)  # the law is β-normalized (kernel-spec §19.7)
    table.set_normalization(limits.max_depth, limits.max_beta, limits.max_nesting)
    try:
        law = table.instantiate(node[2], (constant,))
    except RecursionError:
        raise KernelError(E_LIMIT, d.path, "normalization exceeds the recursion limit") from None
    finally:
        table.set_budget(None)
        table.set_normalization(None, None, None)
    env[d.name] = Accepted(
        "spec", d.computed_hash, law, theorem.axioms, args=d.args, result=d.result, extension=True
    )


_NONE = Accepted("", "")  # stands for a missing declaration


def _require_sort(env: Environment, name: str, path: str) -> None:
    decl = env.get(name)
    if decl is None or decl.kind not in SORT_KINDS:
        raise KernelError(
            E_UNKNOWN_DECL, path, f"no accepted sort named {name!r} before this point"
        )
