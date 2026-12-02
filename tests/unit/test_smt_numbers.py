"""Counterexample search over Int, Rat and Real (M12f, interop-spec §4.7, ai-spec §8.4)."""

import pytest

from axiomweave import (
    EXTENSIONAL_AXIOMS,
    Eq,
    Exists,
    ForAll,
    Implies,
    ProofContext,
    Prop,
    Status,
    Theory,
    Var,
)
from axiomweave.backends.smt import counterexample
from axiomweave.backends.smt_numbers import translatable
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers import real as RE
from axiomweave.lib.numbers.integer import Int
from axiomweave.lib.numbers.rational import Rat
from axiomweave.lib.numbers.real import Real

x, y = Var("x", Real), Var("y", Real)
i = Var("i", Int)
p, q = Var("p", Rat), Var("q", Rat)


def test_translatable_without_z3() -> None:
    assert translatable(ForAll([x, y], Implies(x < y, x * x < y * y)))
    assert translatable(ForAll(x, Eq(x * RE.inv(x), RE.one)))
    assert not translatable(ForAll(x, Eq(RE.sqrt(x), x)))  # sqrt is not translated
    assert not translatable(ForAll(p, ~Eq(p * p, Rat(2))))  # a quantifier over Rat


@pytest.mark.parametrize(
    ("statement", "values"),
    [
        (ForAll([x, y], Implies(x < y, x * x < y * y)), None),
        (ForAll(i, Implies(0 < i, 2 <= i)), {"i": "1"}),
        (ForAll([p, q], Implies(p < q, p * 2 < q)), None),
        (ForAll(x, Eq(x * RE.inv(x), RE.one)), {"x": "0"}),  # 1/0 = 0
        (ForAll(x, AN.abs_(x) <= x), None),
    ],
)
def test_counterexamples_are_found_and_rechecked(
    statement: Prop, values: dict[str, str] | None
) -> None:
    pytest.importorskip("z3")
    result = counterexample(statement, timeout_ms=5000)
    assert result.status == "found", str(result)
    assert result.checked  # confirmed with Python fractions, independently of Z3
    if values is not None:
        assert dict(result.model.values) == values  # type: ignore[union-attr]


@pytest.mark.parametrize(
    "statement",
    [
        ForAll([x, y], Implies(x < y, x < y + 1)),
        ForAll(i, Implies(0 < i, 1 <= i)),  # true in ℤ, false in ℝ
        Exists(x, Eq(x * x, Real(2))),  # true in ℝ
    ],
)
def test_true_statements_have_no_counterexample(statement: Prop) -> None:
    pytest.importorskip("z3")
    assert counterexample(statement, timeout_ms=5000).status == "none"


@pytest.mark.parametrize(
    ("statement", "reason"),
    [
        (Exists(p, Eq(p * p, Rat(2))), "quantifier over Rat"),
        (ForAll(x, Eq(RE.sqrt(x), x)), "not translated"),
    ],
)
def test_untranslated_statements_are_unknown(statement: Prop, reason: str) -> None:
    pytest.importorskip("z3")
    result = counterexample(statement, timeout_ms=5000)
    assert result.status == "unknown"
    assert reason in result.reason


def test_irrational_models_do_not_count_for_rat() -> None:
    pytest.importorskip("z3")
    result = counterexample(~Eq(p * p, Rat(2)), timeout_ms=5000)  # p free: true in ℚ
    assert result.status == "unknown"
    assert "irrational" in result.reason


def test_prove_refutes_a_false_number_goal() -> None:
    pytest.importorskip("z3")
    thy = Theory("demo.smt.numbers", imports=[AN.analysis])

    @thy.theorem
    def false_goal() -> Prop:
        return ForAll([x, y], Implies(x < y, x * x < y * y))

    @thy.proof(false_goal)
    def _(ctx: ProofContext) -> None:
        ctx.prove()

    result = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS).results[-1]
    assert result.status is Status.REJECTED
    assert "counterexample" in str(result.diagnostics[0])


def test_without_external_tools(monkeypatch: pytest.MonkeyPatch) -> None:
    """Without SymPy and Z3 the number libraries, manual proofs, ring, linarith and prove
    still work; only the counterexample search reports the missing backend."""
    import importlib.util

    from axiomweave import BackendUnavailableError
    from axiomweave.backends import smt, symbolic

    def missing() -> None:
        raise BackendUnavailableError("not installed")

    real_find_spec = importlib.util.find_spec
    monkeypatch.setattr(symbolic, "_sympy", missing)
    monkeypatch.setattr(smt, "_z3", missing)
    monkeypatch.setattr(
        importlib.util,
        "find_spec",
        lambda name, *a: None if name in ("z3", "sympy") else real_find_spec(name, *a),
    )
    thy = Theory("demo.no.tools", imports=[AN.analysis])

    @thy.theorem
    def by_hand() -> Prop:
        return ForAll(x, Eq(RE.add(x, RE.zero), x))

    @thy.proof(by_hand)
    def _(ctx: ProofContext) -> None:
        x0 = ctx.intro()
        ctx.exact(ctx.spec(ctx.thm(RE.add_zero), x0))

    @thy.theorem
    def by_ring() -> Prop:
        return ForAll([x, y], Eq((x + y) * (x - y), x * x - y * y))

    @thy.proof(by_ring)
    def _(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.intro()
        ctx.ring()

    @thy.theorem
    def by_linarith() -> Prop:
        return ForAll([x, y], Implies(x < y, x < y + 1))

    @thy.proof(by_linarith)
    def _(ctx: ProofContext) -> None:
        for _ in range(3):
            ctx.intro()
        ctx.linarith()

    @thy.theorem
    def by_prove() -> Prop:
        return ForAll([x, y], Implies(x < y, x < y))

    @thy.proof(by_prove)
    def _(ctx: ProofContext) -> None:
        ctx.prove()

    report = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    own = [r for r in report.results if r.name.startswith("demo.no.tools.")]
    assert [r.status for r in own] == [Status.VERIFIED] * 4, [str(r) for r in own]
    with pytest.raises(BackendUnavailableError):
        counterexample(ForAll(x, x < x + 1), timeout_ms=1000)
