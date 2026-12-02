"""Linear arithmetic `ctx.linarith` (M12f, language-spec §23.4)."""

from collections.abc import Callable
from fractions import Fraction
from typing import Any

import pytest

from axiomweave import (
    EXTENSIONAL_AXIOMS,
    BackendUnavailableError,
    Eq,
    Falsehood,
    ForAll,
    Implies,
    ProofContext,
    Prop,
    Status,
    Theory,
    Var,
)
from axiomweave.backends import symbolic
from axiomweave.language import linarith as L
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers.integer import Int
from axiomweave.lib.numbers.rational import Rat
from axiomweave.lib.numbers.real import Real

x, y, z = Var("x", Real), Var("y", Real), Var("z", Real)
i, j = Var("i", Int), Var("j", Int)
p, q = Var("p", Rat), Var("q", Rat)


def _row(coeffs: dict[str, int], const: int, strict: bool, index: int) -> Any:
    form: dict[tuple[str, ...], Fraction] = {(k,): Fraction(c) for k, c in coeffs.items()}
    form[()] = Fraction(const)
    return L._row(form, strict, index)


def test_elimination_finds_a_certificate() -> None:
    # x > 0, y − x > 0, −y > 0 (indices 1, 2, 3): their sum is 0 > 0
    rows = [
        _row({"x": 1}, 0, True, 1),
        _row({"x": -1, "y": 1}, 0, True, 2),
        _row({"y": -1}, 0, True, 3),
    ]
    found = L.eliminate(rows)
    assert found is not None
    assert dict(found.origin) == {1: 1, 2: 1, 3: 1}


def test_elimination_of_a_satisfiable_system_finds_nothing() -> None:
    rows = [_row({"x": 1}, 0, True, 1), _row({"x": -1}, 2, False, 2)]  # 0 < x ≤ 2
    assert L.eliminate(rows) is None


def test_limits_are_module_constants() -> None:
    assert (L.MAX_CONSTRAINTS, L.MAX_HYPOTHESES) == (400, 40)


def _constant_statement(statement: Prop) -> Callable[[], Prop]:
    def build() -> Prop:
        return statement

    return build


def _theory(cases: dict[str, tuple[Prop, int]], name: str) -> dict[str, Any]:
    """One theorem per case: `count` intros, then linarith."""
    thy = Theory(name, imports=[AN.analysis])
    for label, (statement, count) in cases.items():
        build = _constant_statement(statement)
        build.__name__ = label

        @thy.proof(thy.theorem(build))
        def _(ctx: ProofContext, count: int = count) -> None:
            for _ in range(count):
                ctx.intro()
            ctx.linarith()

    report = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    return {r.name.removeprefix(name + "."): r for r in report.results if r.name.startswith(name)}


PROVABLE = {  # (statement, number of intros)
    "real_trans": (ForAll([x, y, z], Implies(x < y, y <= z, x < z)), 5),
    "real_eq": (ForAll([x, y], Implies(x <= y, y <= x, Eq(x, y))), 4),
    "real_two": (ForAll([x, y], Implies(x + y < 3, x - y < 1, x < 2)), 4),
    "real_big": (ForAll([x, y], Implies(x + y <= 1000, x - y <= 2, 2 * x <= 1002)), 4),
    "real_atoms": (ForAll([x, y], Implies(x * y < 1, 0 <= x * y + x * y, x * y < 2)), 4),
    "real_false": (ForAll([x], Implies(x < 0, 0 < x, Falsehood)), 3),
    "int_bounds": (ForAll([i, j], Implies(i + j <= 10, i - j <= 2, 2 * i <= 12)), 4),
    "int_eq": (ForAll([i, j], Implies(Eq(i, j + 1), j < i)), 3),
    "rat_half": (ForAll([p, q], Implies(p * Rat(1, 2) < q, q < p, 0 < p)), 4),
}
UNPROVABLE = {
    "real_converse": (ForAll([x, y], Implies(x < y, y < x)), 3),
    "int_nonlinear": (ForAll(i, 0 <= i * i), 1),  # i·i is an atom
}


@pytest.fixture(scope="module")
def results() -> dict[str, Any]:
    return _theory({**PROVABLE, **UNPROVABLE}, "demo.linarith")


@pytest.mark.parametrize("label", sorted(PROVABLE))
def test_linarith_proves(results: dict[str, Any], label: str) -> None:
    assert results[label].status is Status.VERIFIED, str(results[label])


@pytest.mark.parametrize("label", sorted(UNPROVABLE))
def test_linarith_fails_without_a_certificate(results: dict[str, Any], label: str) -> None:
    result = results[label]
    assert result.status is Status.REJECTED
    assert "no linear combination" in str(result.diagnostics[0])


def test_linarith_needs_a_comparison_goal() -> None:
    thy = Theory("demo.linarith.goal", imports=[AN.analysis])
    P = Prop.symbol("P")

    @thy.theorem
    def t() -> Prop:
        return P >> P

    @thy.proof(t)
    def _(ctx: ProofContext) -> None:
        ctx.linarith()

    result = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS).results[-1]
    assert result.status is Status.REJECTED
    assert "linarith needs a goal" in str(result.diagnostics[0])


def test_linarith_uses_extra_facts_and_no_external_tool(monkeypatch: pytest.MonkeyPatch) -> None:
    def missing() -> None:
        raise BackendUnavailableError("no SymPy")

    monkeypatch.setattr(symbolic, "_sympy", missing)
    thy = Theory("demo.linarith.using", imports=[AN.analysis])

    @thy.theorem
    def t() -> Prop:
        return ForAll([x, y], Implies(x**2 <= y, 0 <= y))

    @thy.proof(t)
    def _(ctx: ProofContext) -> None:
        x0 = ctx.intro()
        ctx.intro()
        ctx.intro()
        ctx.linarith(using=[ctx.spec(ctx.thm(AN.sq_nonneg), x0)])

    result = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS).results[-1]
    assert result.status is Status.VERIFIED, str(result)
