"""Arithmetic notation and `ctx.ring` over the number systems (M12f, language-spec §23)."""

from collections.abc import Callable
from typing import Any

import pytest

from axiomweave import (
    EXTENSIONAL_AXIOMS,
    AxwTypeError,
    BackendUnavailableError,
    Eq,
    ForAll,
    ProofContext,
    Prop,
    Status,
    Theory,
    Var,
)
from axiomweave.backends import symbolic
from axiomweave.backends.symbolic import IdentityCheck
from axiomweave.lib.arithmetic import order as NO
from axiomweave.lib.arithmetic import peano as PE
from axiomweave.lib.numbers import integer as I
from axiomweave.lib.numbers import rational as R
from axiomweave.lib.numbers import real as RE
from axiomweave.lib.numbers.integer import Int
from axiomweave.lib.numbers.rational import Rat
from axiomweave.lib.numbers.real import Real

x, y = Var("x", Real), Var("y", Real)
i, j = Var("i", Int), Var("j", Int)
p, q = Var("p", Rat), Var("q", Rat)
m, n = Var("m", PE.Nat), Var("n", PE.Nat)


def test_operators_build_the_library_terms() -> None:
    assert x + y == RE.add(x, y)
    assert x - y == RE.sub(x, y)
    assert x * y == RE.mul(x, y)
    assert -x == RE.neg(x)
    assert x**2 == RE.mul(x, x)
    assert x**3 == RE.mul(RE.mul(x, x), x)
    assert x**1 == x
    assert x**0 == RE.one
    assert (x < y) == RE.lt(x, y)
    assert (x <= y) == RE.le(x, y)
    assert (x > y) == RE.lt(y, x)
    assert (x >= y) == RE.le(y, x)
    assert (i - j) == I.sub(i, j)
    assert (p * q + p) == R.add(R.mul(p, q), p)
    assert (m + n) == PE.add(m, n)
    assert (m < n) == NO.lt(m, n)


def test_int_literals_take_the_sort_of_the_term() -> None:
    assert x + 1 == RE.add(x, RE.one)
    assert 1 + x == RE.add(RE.one, x)
    assert 2 - x == RE.sub(RE.add(RE.one, RE.one), x)
    assert (0 <= x) == RE.le(RE.zero, x)
    # notation ints are binary numerals of 0 and 1 in every sort; Int(n), Rat(n) stay as they are
    assert i * 3 == I.mul(i, I.add(I.add(I.one, I.one), I.one))
    assert p + 2 == R.add(p, R.add(R.one, R.one))
    assert m + 2 == PE.add(m, PE.numeral(2))
    assert Real(0) == RE.zero
    assert Real(-1) == RE.neg(RE.one)
    assert Real(5) == RE.add(RE.mul(RE.add(RE.one, RE.one), RE.add(RE.one, RE.one)), RE.one)


@pytest.mark.parametrize(
    "build",
    [
        lambda: x + i,  # different sorts
        lambda: x + 1.5,  # not an int
        lambda: x**-1,
        lambda: x**y,
        lambda: m - n,  # Nat has no negation
        lambda: -m,
        lambda: m + (-1),  # no negative Nat literal
        lambda: Real(1.5),
    ],
)
def test_notation_errors(build: Callable[[], object]) -> None:
    with pytest.raises(AxwTypeError):
        build()


def test_unregistered_sorts_have_no_notation() -> None:
    thy = Theory("demo.notation.sort")
    u = Var("u", thy.sort("U"))
    with pytest.raises(AxwTypeError, match="no arithmetic notation"):
        _ = u + u
    with pytest.raises(AxwTypeError):
        bool(x < y)  # a Prop has no truth value: chained comparisons are refused


def _constant_statement(statement: Prop) -> Callable[[], Prop]:
    def build() -> Prop:
        return statement

    return build


def _ring_theory(statements: dict[str, Prop], name: str) -> Theory:
    """One theorem per statement, each proved by intro… then ring."""
    thy = Theory(name, imports=[RE.real])
    for label, statement in statements.items():
        build = _constant_statement(statement)
        build.__name__ = label
        handle = thy.theorem(build)

        @thy.proof(handle)
        def _(ctx: ProofContext) -> None:
            while ctx.goals[0].target.tag == "forall":
                ctx.intro()
            ctx.ring()

    return thy


def _results(statements: dict[str, Prop], name: str) -> dict[str, Any]:
    report = _ring_theory(statements, name).check(allowed_axioms=EXTENSIONAL_AXIOMS)
    return {r.name.removeprefix(name + "."): r for r in report.results if r.name.startswith(name)}


IDENTITIES = {
    "real_binomial": ForAll([x, y], Eq((x + y) ** 2, x**2 + 2 * x * y + y**2)),
    "real_literals": ForAll(x, Eq(3 * (x + 2) - 6, x + x + x)),
    "int_squares": ForAll([i, j], Eq((i - j) * (i + j), i**2 - j**2)),
    "int_literals": ForAll([i], Eq(-(i * -1) + Int(-2), i - 2)),
    "rat_halves": ForAll(p, Eq(p * Rat(1, 2) + p * Rat(1, 2), p)),
    "rat_square": ForAll([p, q], Eq((p - q) * (p - q), p * p - 2 * p * q + q * q)),
}
NON_IDENTITIES = {
    "real_bad": (ForAll([x, y], Eq((x + y) ** 2, x**2 + y**2)), "2*x*y"),
    "int_bad": (ForAll(i, Eq(i + 1, i)), "1"),
    "rat_bad": (ForAll(p, Eq(p * Rat(1, 3) + p * Rat(1, 3), p)), "-p/3"),
}


@pytest.fixture(scope="module")
def ring_results() -> dict[str, Any]:
    statements = dict(IDENTITIES)
    statements.update({label: case[0] for label, case in NON_IDENTITIES.items()})
    return _results(statements, "demo.notation.ring")


@pytest.mark.parametrize("label", sorted(IDENTITIES))
def test_ring_proves_identities_in_each_number_system(
    ring_results: dict[str, Any], label: str
) -> None:
    result = ring_results[label]
    assert result.status is Status.VERIFIED, str(result)


@pytest.mark.parametrize("label", sorted(NON_IDENTITIES))
def test_ring_rejects_non_identities(ring_results: dict[str, Any], label: str) -> None:
    pytest.importorskip("sympy")
    result = ring_results[label]
    assert result.status is Status.REJECTED
    message = str(result.diagnostics[0])
    assert "ring: not a ring identity" in message
    assert NON_IDENTITIES[label][1] in message


def test_ring_rejects_a_wrong_candidate(monkeypatch: pytest.MonkeyPatch) -> None:
    """A pre-check that wrongly claims an identity cannot make a false goal verified: the
    library prover has to rebuild it and fails."""
    monkeypatch.setattr(symbolic, "check_view", lambda *_: IdentityCheck(True, "0"))
    statement = ForAll([x, y], Eq((x + y) ** 2, x**2 + y**2))
    result = _results({"t": statement}, "demo.notation.wrong")["t"]
    assert result.status is Status.REJECTED
    assert "could not rebuild the identity" in str(result.diagnostics[0])


def test_ring_works_without_sympy(monkeypatch: pytest.MonkeyPatch) -> None:
    def missing() -> None:
        raise BackendUnavailableError("no SymPy")

    monkeypatch.setattr(symbolic, "_sympy", missing)
    results = _results(
        {
            "good": ForAll([x, y], Eq((x - y) * (x + y), x**2 - y**2)),
            "bad": ForAll(x, Eq(x + 1, x)),
        },
        "demo.notation.nosympy",
    )
    good, bad = results["good"], results["bad"]
    assert good.status is Status.VERIFIED, str(good)  # the number libraries check without SymPy
    assert bad.status is Status.REJECTED
    assert "could not rebuild the identity" in str(bad.diagnostics[0])
