"""Fragment L2D: definitions (kernel-spec §18, logic-spec §17).

Each check of §18.3 was confirmed by mutation: disabling it makes a test here
fail. Three checks are also implied by type checking or by the shape check (the
binder sorts, a last argument of sort Nat, no schematic variables), so disabling
one of them alone changes only the error code."""

import copy
from typing import Any

import pytest

from axiomweave.kernel import ACCEPTED, REJECTED, STANDARD_AXIOMS, VERIFIED, check_bundle
from axiomweave.kernel.axioms import ARITH_STATEMENTS
from axiomweave.kernel.certificate import declaration_hash
from axiomweave.kernel.errors import (
    E_CONCLUSION_MISMATCH,
    E_DEFINITION,
    E_FRAGMENT,
    E_HASH_MISMATCH,
    E_UNKNOWN_DECL,
)
from tests.helpers import (
    app,
    axiom,
    bundle,
    const,
    encode,
    eq,
    forall,
    rehash,
    sort,
    theorem,
    var,
)

JSON = dict[str, Any]
N = "arith.Nat"
Z: JSON = app("arith.zero")
FACT = "demo.def.fact"
DOUBLE = "demo.def.double"
ARITH_NAMES = sorted(ARITH_STATEMENTS)


def S(t: JSON) -> JSON:
    return app("arith.succ", t)


def add(a: JSON, b: JSON) -> JSON:
    return app("arith.add", a, b)


def mul(a: JSON, b: JSON) -> JSON:
    return app("arith.mul", a, b)


def arith_decls(skip: str | None = None) -> list[JSON]:
    decls = [
        sort(N),
        const("arith.zero", [], N),
        const("arith.succ", [N], N),
        const("arith.add", [N, N], N),
        const("arith.mul", [N, N], N),
    ]
    decls += [axiom(n, ARITH_STATEMENTS[n]) for n in ARITH_STATEMENTS if n != skip]
    return decls


def definition(name: str, args: list[str], result: str, statement: Any) -> JSON:
    decl = {"kind": "definition", "name": name, "args": args, "result": result}
    decl["statement"] = statement
    decl["hash"] = declaration_hash(decl)
    return decl


def fact_statement(f: str = FACT) -> Any:
    """fact(0) = 1 ∧ ∀n. fact(S n) = S n · fact(n)."""
    return [
        "and",
        eq(app(f, Z), S(Z)),
        forall(N, eq(app(f, S(var(0))), mul(S(var(0)), app(f, var(0))))),
    ]


def double_statement() -> Any:
    """∀x. double(x) = x + x."""
    return forall(N, eq(app(DOUBLE, var(0)), add(var(0), var(0))))


def pow_statement() -> Any:
    """(∀m. pow(m, 0) = 1) ∧ ∀m n. pow(m, S n) = pow(m, n) · m."""
    return [
        "and",
        forall(N, eq(app("demo.def.pow", var(0), Z), S(Z))),
        forall(
            N,
            forall(
                N,
                eq(
                    app("demo.def.pow", var(1), S(var(0))),
                    mul(app("demo.def.pow", var(1), var(0)), var(1)),
                ),
            ),
        ),
    ]


def def_ref(decl: JSON) -> JSON:
    return {"rule": "def", "name": decl["name"], "hash": decl["hash"]}


def check(*decls: JSON, fragment: str = "L2D") -> Any:
    return check_bundle(
        encode(bundle(*decls, theory="demo.def", fragment=fragment)), STANDARD_AXIOMS
    )


def result_of(report: Any, name: str) -> Any:
    return next(r for r in report.results if r.name == name)


def use(decl: JSON, axioms: list[str]) -> JSON:
    """A theorem restating the definition, proved by the def node."""
    return theorem("demo.def.restated", decl["statement"], def_ref(decl), tuple(axioms))


# --- accepted -------------------------------------------------------------------


def test_recursive_definition_and_reference() -> None:
    fact = definition(FACT, [N], N, fact_statement())
    report = check(*arith_decls(), fact, use(fact, ARITH_NAMES))
    assert result_of(report, FACT).status == ACCEPTED
    restated = result_of(report, "demo.def.restated")
    assert restated.status == VERIFIED, restated.error
    assert list(restated.axioms) == ARITH_NAMES


def test_recursive_definition_with_a_parameter() -> None:
    power = definition("demo.def.pow", [N, N], N, pow_statement())
    report = check(*arith_decls(), power, use(power, ARITH_NAMES))
    assert result_of(report, "demo.def.restated").status == VERIFIED


def test_explicit_definition_needs_no_axioms() -> None:
    double = definition(DOUBLE, [N], N, double_statement())
    decls = [sort(N), const("arith.add", [N, N], N), double, use(double, [])]
    report = check(*decls)
    restated = result_of(report, "demo.def.restated")
    assert restated.status == VERIFIED, restated.error
    assert restated.axioms == ()


def test_defined_symbols_are_constants_of_later_declarations() -> None:
    fact = definition(FACT, [N], N, fact_statement())
    later = definition(DOUBLE, [N], N, forall(N, eq(app(DOUBLE, var(0)), app(FACT, var(0)))))
    report = check(*arith_decls(), fact, later)
    assert result_of(report, DOUBLE).status == ACCEPTED


def test_constant_definition_without_arguments() -> None:
    one = definition("demo.def.one", [], N, eq(app("demo.def.one"), S(Z)))
    report = check(sort(N), const("arith.zero", [], N), const("arith.succ", [N], N), one)
    assert result_of(report, "demo.def.one").status == ACCEPTED


# --- rejected ----------------------------------------------------------------------


def test_definitions_only_in_l2d() -> None:
    fact = definition(FACT, [N], N, fact_statement())
    report = check(*arith_decls(), fact, fragment="L2S")
    assert not report.bundle_ok
    assert report.bundle_error.code == E_FRAGMENT


def test_def_node_only_in_l2d() -> None:
    double = definition(DOUBLE, [N], N, double_statement())
    restated = use(double, [])
    report = check(sort(N), const("arith.add", [N, N], N), restated, fragment="L2S")
    assert not report.bundle_ok
    assert report.bundle_error.code == E_FRAGMENT


def bad_statements() -> list[tuple[str, list[str], Any]]:
    f = FACT
    return [
        # base case mentions f (circular)
        ("circular base", [N], ["and", eq(app(f, Z), app(f, Z)), fact_statement()[2]]),
        # recursive call on S(n) instead of n
        (
            "call on S(n)",
            [N],
            ["and", eq(app(f, Z), S(Z)), forall(N, eq(app(f, S(var(0))), app(f, S(var(0)))))],
        ),
        # step equation on n, not S(n)
        ("step on n", [N], ["and", eq(app(f, Z), S(Z)), forall(N, eq(app(f, var(0)), Z))]),
        # base equation not at zero
        ("base at one", [N], ["and", eq(app(f, S(Z)), S(Z)), fact_statement()[2]]),
        # recursion argument is not Nat
        ("recursion on U", ["demo.def.U"], ["and", eq(app(f, Z), S(Z)), fact_statement()[2]]),
        # explicit definition mentions itself
        ("explicit circular", [N], forall(N, eq(app(f, var(0)), app(f, var(0))))),
        # explicit definition with arguments swapped
        (
            "swapped",
            [N, N],
            forall(N, forall(N, eq(app(f, var(0), var(1)), add(var(1), var(0))))),
        ),
        # explicit definition with a missing binder
        ("missing binder", [N, N], forall(N, eq(app(f, var(0), var(0)), var(0)))),
        # not an equation
        ("not an equation", [N], forall(N, ["false"])),
        # a schematic variable
        ("schematic", [N], forall(N, ["imp", ["atom", "P"], eq(app(f, var(0)), var(0))])),
        # recursive call with parameters in another order
        (
            "parameter order",
            [N, N],
            [
                "and",
                forall(N, eq(app(f, var(0), Z), Z)),
                forall(N, forall(N, eq(app(f, var(1), S(var(0))), app(f, var(0), var(1))))),
            ],
        ),
    ]


@pytest.mark.parametrize(("label", "args", "statement"), bad_statements())
def test_malformed_definitions_are_rejected(label: str, args: list[str], statement: Any) -> None:
    fact = definition(FACT, args, N, statement)
    report = check(*arith_decls(), sort("demo.def.U"), fact)
    result = result_of(report, FACT)
    assert result.status == REJECTED, label
    assert result.error.code in (E_DEFINITION, "E_TYPE"), (label, result.error)


def test_predicate_definitions_are_rejected() -> None:
    decl = definition("demo.def.p", [N], "prop", forall(N, eq(var(0), var(0))))
    result = result_of(check(*arith_decls(), decl), "demo.def.p")
    assert result.status == REJECTED
    assert result.error.code == E_DEFINITION


@pytest.mark.parametrize("missing", ARITH_NAMES)
def test_recursion_needs_every_standard_axiom(missing: str) -> None:
    fact = definition(FACT, [N], N, fact_statement())
    result = result_of(check(*arith_decls(skip=missing), fact), FACT)
    assert result.status == REJECTED
    assert result.error.code == E_DEFINITION


def test_recursion_needs_the_standard_hash() -> None:
    decls = arith_decls(skip="arith.induction")
    forged = axiom("arith.induction", ["imp", ["atom", "P"], ["atom", "P"]])
    policy = {**STANDARD_AXIOMS, "arith.induction": forged["hash"]}
    fact = definition(FACT, [N], N, fact_statement())
    data = encode(bundle(*decls, forged, fact, theory="demo.def", fragment="L2D"))
    result = result_of(check_bundle(data, policy), FACT)
    assert result.status == REJECTED
    assert result.error.code == E_DEFINITION


def test_recursion_needs_standard_zero_and_succ() -> None:
    decls = arith_decls()
    decls[2] = const("arith.succ", [N, N], N)  # wrong signature
    fact = definition(FACT, [N], N, fact_statement())
    result = result_of(check(*decls, fact), FACT)
    assert result.status == REJECTED


def test_recursion_needs_zero_as_a_plain_constant() -> None:
    # arith.zero itself defined from another constant: well typed, but not standard
    decls = arith_decls()
    decls[1:2] = [
        const("demo.def.c", [], N),
        definition("arith.zero", [], N, eq(app("arith.zero"), app("demo.def.c"))),
    ]
    fact = definition(FACT, [N], N, fact_statement())
    report = check(*decls, fact)
    assert result_of(report, "arith.zero").status == ACCEPTED
    result = result_of(report, FACT)
    assert result.status == REJECTED
    assert result.error.code == E_DEFINITION


def test_a_rejected_definition_leaves_no_constant() -> None:
    bad = definition(FACT, [N], N, forall(N, eq(app(FACT, var(0)), app(FACT, var(0)))))
    later = definition(DOUBLE, [N], N, forall(N, eq(app(DOUBLE, var(0)), app(FACT, var(0)))))
    report = check(*arith_decls(), bad, later)
    assert result_of(report, FACT).status == REJECTED
    assert result_of(report, DOUBLE).error.code == E_UNKNOWN_DECL


def test_reference_hash_and_conclusion_are_checked() -> None:
    fact = definition(FACT, [N], N, fact_statement())
    wrong_hash = use(fact, ARITH_NAMES)
    wrong_hash["proof"] = {**def_ref(fact), "hash": "sha256:" + "0" * 64}
    rehash(wrong_hash)
    report = check(*arith_decls(), fact, wrong_hash)
    assert result_of(report, "demo.def.restated").error.code == E_HASH_MISMATCH

    claims = copy.deepcopy(use(fact, ARITH_NAMES))
    claims["statement"] = eq(Z, Z)
    rehash(claims)
    report = check(*arith_decls(), fact, claims)
    assert result_of(report, "demo.def.restated").error.code == E_CONCLUSION_MISMATCH


def test_reference_axioms_are_recorded() -> None:
    fact = definition(FACT, [N], N, fact_statement())
    report = check(*arith_decls(), fact, use(fact, []))  # claims no axioms
    assert result_of(report, "demo.def.restated").status == REJECTED


def test_def_node_needs_a_definition() -> None:
    fake = {"name": "arith.add_zero", "hash": STANDARD_AXIOMS["arith.add_zero"]}
    restated = theorem(
        "demo.def.restated", ARITH_STATEMENTS["arith.add_zero"], {"rule": "def", **fake}
    )
    report = check(*arith_decls(), restated)
    assert result_of(report, "demo.def.restated").error.code == E_UNKNOWN_DECL
