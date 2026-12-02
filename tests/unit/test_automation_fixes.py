"""Counterexample search and automation defects (evaluation §5.3, step 3: P0-3, P1-4,
P1-6 – P1-9 and the automation items of P2)."""

from pathlib import Path

import pytest

from axiomweave import (
    EXTENSIONAL_AXIOMS,
    Eq,
    Exists,
    ForAll,
    ProofContext,
    ProofNotFound,
    Prop,
    SortParam,
    Status,
    TacticError,
    Theory,
    Var,
)
from axiomweave.kernel import STANDARD_AXIOMS
from axiomweave.lib.arithmetic.divisibility import divisibility
from axiomweave.lib.arithmetic.order import le
from axiomweave.lib.arithmetic.peano import Nat, add, arith, mul, numeral, succ, zero
from axiomweave.lib.hol.hol import hol

n, m = Var("n", Nat), Var("m", Nat)
Q = Prop.symbol("Q")


def verified(thy: Theory, allowed: object = None) -> list[Status]:
    report = thy.check(allowed_axioms=allowed)  # type: ignore[arg-type]
    return [r.status for r in report.results if r.name.startswith(thy.name + ".")]


# --- counterexample search -------------------------------------------------------------


def test_rat_and_real_variables_with_one_name_are_different() -> None:
    pytest.importorskip("z3")
    from axiomweave.backends.smt import counterexample
    from axiomweave.lib.numbers.rational import Rat
    from axiomweave.lib.numbers.real import Real

    xr, xq = Var("x", Real), Var("x", Rat)
    result = counterexample(Eq(xr, Real(1)), using=[Eq(xq, Rat(1))], timeout_ms=5000)
    assert result.status == "found"  # was: none (one Z3 variable for both)
    assert {name for name, _ in result.model.values} == {"x:Rat", "x:Real"}  # type: ignore[union-attr]


def test_a_sort_dropped_from_the_model_does_not_crash() -> None:
    pytest.importorskip("z3")
    from axiomweave.backends.smt import counterexample

    thy = Theory("demo.fix3.sort", imports=[arith])
    S = thy.sort("S")
    c = thy.const("c", [], S)
    result = counterexample(Eq(c, c) >> Q)  # type: ignore[arg-type]
    assert result.status == "found"  # was: an uncaught _NotEvaluable


def test_defined_constants_give_unknown() -> None:
    pytest.importorskip("z3")
    from axiomweave.backends.smt import counterexample

    thy = Theory("demo.fix3.def", imports=[arith])
    double = thy.define("double", [Nat], Nat, lambda k: add(k, k))
    result = counterexample(ForAll(n, Eq(double(n), add(n, n))))
    assert result.status == "unknown" and "defined constant" in result.reason  # was: found


# --- tactics and automation -------------------------------------------------------------


def test_spec_of_a_polymorphic_lemma_takes_any_term() -> None:
    A = SortParam("A")
    x = Var("x", A)
    thy = Theory("demo.fix3.spec", imports=[arith])

    @thy.theorem
    def lem() -> Prop:
        return ForAll(x, Eq(x, x))

    @thy.proof(lem)
    def _(ctx: ProofContext) -> None:
        ctx.exact(ctx.refl(ctx.intro()))

    @thy.theorem
    def at_one() -> Prop:
        return Eq(succ(zero), succ(zero))

    @thy.proof(at_one)
    def _(ctx: ProofContext) -> None:
        ctx.exact(ctx.spec(ctx.thm(lem), succ(zero)))  # was: "does not fit"

    assert verified(thy) == [Status.VERIFIED, Status.VERIFIED]


def test_prove_uses_a_bound_from_a_conjunction() -> None:
    thy = Theory("demo.fix3.interval", imports=[divisibility])
    two = numeral(2)

    @thy.theorem
    def small() -> Prop:
        return ForAll(m, (le(m, two) & Q) >> (Eq(m, zero) | Eq(m, numeral(1)) | Eq(m, two)))

    @thy.proof(small)
    def _(ctx: ProofContext) -> None:
        ctx.prove(timeout=60)  # was: StopIteration

    assert verified(thy) == [Status.VERIFIED]


def test_instantiation_is_simultaneous() -> None:
    a, b = Var("a", Nat), Var("b", Nat)
    R = Prop.symbol("R", Nat, Nat)
    assert R(a, b).subst_vars([(a, b), (b, a)]) == R(b, a)

    thy = Theory("demo.fix3.swap", imports=[arith])
    rel = thy.const("rel", [Nat, Nat], Prop)

    @thy.axiom
    def sym() -> Prop:
        return ForAll([a, b], rel(a, b) >> rel(b, a))  # type: ignore[operator]

    @thy.theorem
    def swapped() -> Prop:
        return ForAll([a, b], rel(b, a) >> rel(a, b))  # type: ignore[operator]

    @thy.proof(swapped)
    def _(ctx: ProofContext) -> None:
        ctx.prove()  # the instance (a, b) := (b, a) was computed as (a, a)

    assert verified(thy, [*STANDARD_AXIOMS, sym.name]) == [Status.VERIFIED]


def test_a_lemma_variable_cannot_capture_a_bound_variable() -> None:
    from axiomweave.ai.prove import _prop_match

    x, y, z = Var("x", Nat), Var("y", Nat), Var("z", Nat)
    R = Prop.symbol("R", Nat, Nat)
    subst: dict[object, object] = {}
    assert not _prop_match(ForAll(x, R(x, y)), ForAll(z, R(z, z)), frozenset({y.key}), subst)  # type: ignore[arg-type]
    assert subst == {}


def test_refutation_respects_the_time_limit(monkeypatch: pytest.MonkeyPatch) -> None:
    pytest.importorskip("z3")
    from axiomweave.ai import prove as P
    from axiomweave.backends import smt

    seen: list[int] = []

    def fake(prop: object, using: object = (), timeout_ms: int = 0) -> object:
        seen.append(timeout_ms)
        return smt.Counterexample("none", None, "", False, "context", "z3")

    monkeypatch.setattr(smt, "counterexample", fake)
    monkeypatch.setattr(P, "_refutable", lambda ctx, view: True)
    assert not P._refuted(None, None, 0.5)  # type: ignore[arg-type]
    assert not P._refuted(None, None, None)  # type: ignore[arg-type]
    assert seen == [500, P.REFUTE_TIMEOUT_MS]


def test_prove_reports_no_proof_as_proof_not_found() -> None:
    thy = Theory("demo.fix3.notfound", imports=[arith])
    seen: list[type] = []

    @thy.theorem
    def hard() -> Prop:
        return ForAll(n, Exists(m, Eq(n, add(m, m))))  # false, and not refutable by a model

    @thy.proof(hard)
    def _(ctx: ProofContext) -> None:
        with pytest.raises(TacticError) as caught:
            ctx.prove(max_plans=5)
        seen.append(type(caught.value))

    thy.check()
    assert seen == [ProofNotFound]


def test_axw_prove_counts_a_counterexample_as_unproven(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    pytest.importorskip("z3")
    from axiomweave.cli import main

    path = tmp_path / "false_goal.py"
    path.write_text(
        "from axiomweave import Eq, ForAll, Prop, Theory, Var\n"
        "from axiomweave.lib.arithmetic.peano import Nat, add, arith\n"
        'n = Var("n", Nat)\n'
        'thy = Theory("demo.falsegoal", imports=[arith])\n'
        "@thy.theorem\n"
        "def doubled() -> Prop:\n"
        "    return ForAll(n, Eq(add(n, n), n))\n",
        encoding="utf-8",
    )
    main(["prove", str(path)])
    out = capsys.readouterr().out
    assert "UNPROVEN" in out and "REJECTED" not in out  # was: REJECTED


# --- numeric evaluation and propositional instances ------------------------------------


def test_numeric_interval_shape_and_open_terms() -> None:
    from axiomweave.language.numeric import Numeric

    k = Var("k", Nat)
    assert Numeric._interval_shape(Exists(k, Eq(add(k, k), numeral(2)))) is None  # not k ≤ 2
    assert Numeric._interval_shape(Exists(k, Eq(add(m, k), numeral(2)))) == (False, m, numeral(2))
    big = mul(numeral(8), numeral(8))  # 64 is above the limit of 32
    numeric = Numeric(None, "test")  # type: ignore[arg-type]
    assert numeric.value(mul(big, m)) is None  # an open term, whatever the other factor
    with pytest.raises(TacticError):
        numeric.value(mul(big, numeral(1)))


def test_a_pattern_without_matches_gives_no_instance() -> None:
    from axiomweave.ai.propositional import _instances

    thy = Theory("demo.fix3.instances", imports=[arith])
    f = thy.const("f", [Nat], Nat)
    g = thy.const("g", [Nat], Nat)
    x, y, a = Var("x", Nat), Var("y", Nat), Var("a", Nat)
    R = Prop.symbol("R", Nat, Nat)
    lemma = ForAll([x, y], R(f(x), g(y)))  # type: ignore[arg-type]
    # g(y) fits no term of the sequent: the lemma is taken as irrelevant (a relevance
    # filter kept on purpose; filling y with every term made add_left_cancel unprovable)
    assert _instances(lemma, [f(a), a]) == []  # type: ignore[list-item]
    assert _instances(lemma, [f(a), g(a), a])  # type: ignore[list-item]


def test_hol_import_does_not_change_these_results() -> None:
    thy = Theory("demo.fix3.hol", imports=[arith, hol])

    @thy.theorem
    def trivial() -> Prop:
        return Q >> Q

    @thy.proof(trivial)
    def _(ctx: ProofContext) -> None:
        ctx.exact(ctx.intro())

    assert verified(thy, EXTENSIONAL_AXIOMS) == [Status.VERIFIED]
