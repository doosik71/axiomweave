"""Recorded proof traces (tooling-spec §5.5–§5.6)."""

import pytest

from axiomweave import (
    EXTENSIONAL_AXIOMS,
    Eq,
    ForAll,
    Implies,
    ProofContext,
    Prop,
    Status,
    Theory,
    Var,
)
from axiomweave.display import formula
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers import real as RE
from axiomweave.lib.numbers.real import Real

x, y = Var("x", Real), Var("y", Real)
P, Q, R = Prop.symbol("P"), Prop.symbol("Q"), Prop.symbol("R")


def build() -> tuple[Theory, dict[str, object]]:
    thy = Theory("demo.trace", imports=[AN.analysis])

    @thy.theorem
    def step_up() -> Prop:
        return ForAll([x, y], Implies(x < y, x < y + 1))

    @thy.proof(step_up)
    def _(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.intro()
        ctx.intro()
        ctx.linarith()

    @thy.theorem
    def by_fact() -> Prop:
        return ForAll(x, Eq(RE.add(x, RE.zero), x))

    @thy.proof(by_fact)
    def _(ctx: ProofContext) -> None:
        x0 = ctx.intro()
        ctx.exact(ctx.spec(ctx.thm(RE.add_zero), x0))

    @thy.theorem
    def split_goal() -> Prop:
        return Implies(P & Q, Q & P)

    @thy.proof(split_goal)
    def _(ctx: ProofContext) -> None:
        h = ctx.intro()
        ctx.split()
        ctx.exact(ctx.and_right(h))

    @thy.theorem
    def broken() -> Prop:
        return ForAll([x, y], Implies(x < y, y < x))

    @thy.proof(broken)
    def _(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.intro()
        h = ctx.intro()
        ctx.exact(h)

    names = {"step_up": step_up, "by_fact": by_fact, "split_goal": split_goal, "broken": broken}
    return thy, names


def test_steps_are_recorded() -> None:
    thy, t = build()
    report = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS, trace=True)

    steps = report.trace(t["step_up"]).steps
    assert [s.tactic for s in steps] == ["intro", "intro", "intro", "linarith"]
    assert steps[2].after[0].context[0][0] == "h1"
    assert steps[-1].after == () and steps[-1].error is None
    assert steps[0].line is not None

    fact = report.trace("demo.trace.by_fact").steps
    assert [s.tactic for s in fact] == ["intro", "exact"]
    # the facts a step uses are listed under it, in the order they were made
    assert fact[1].arguments == ("(2.2)",)
    assert [(f.label, f.rule, f.arguments) for f in fact[1].facts] == [
        ("2.1", "thm", ("add_zero",)),
        ("2.2", "spec", ("(2.1)", x)),
    ]
    assert fact[1].facts[1].prop == Eq(RE.add(x, RE.zero), x)

    split = report.trace(t["split_goal"])
    assert [s.tactic for s in split.steps] == ["intro", "split", "exact"]
    assert len(split.steps[1].after) == 2  # two goals after split
    assert len(split.steps[2].after) == 1  # one left open
    assert split.status is Status.UNPROVEN

    broken = report.trace(t["broken"])
    assert broken.status is Status.REJECTED
    assert broken.steps[-1].tactic == "exact" and "TacticError" in str(broken.steps[-1].error)


def test_a_fact_is_listed_once() -> None:
    thy = Theory("demo.trace.reuse")

    @thy.theorem
    def twice() -> Prop:
        return (P & Q) >> (Q & Q)

    @thy.proof(twice)
    def _(ctx: ProofContext) -> None:
        h = ctx.intro()
        q = ctx.and_right(h)
        ctx.split()
        ctx.exact(q)
        ctx.exact(q)

    steps = thy.check(trace=True).trace(twice).steps
    assert [(s.tactic, s.arguments, len(s.facts)) for s in steps] == [
        ("intro", (), 0),
        ("split", (), 0),
        ("exact", ("(3.1)",), 1),
        ("exact", ("(3.1)",), 0),
    ]
    assert steps[2].facts[0].arguments == ("h1",)  # hypotheses by name
    assert repr(thy.check(trace=True).trace(twice)) == (
        "<ProofTrace demo.trace.reuse.twice: 4 steps, VERIFIED>"
    )


def test_markdown_and_text() -> None:
    thy, t = build()
    report = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS, trace=True)
    shown = report.trace(t["step_up"])._repr_markdown_()
    assert shown.splitlines()[0] == "**`demo.trace.step_up`** · VERIFIED"
    assert r"$$\forall x, y \in \mathbb{R}.\ x < y \to x < y + 1$$" in shown
    assert r"$$h_{1} : x < y \vdash x < y + 1$$" in shown
    assert "· closes the goal" in shown and shown.endswith("proof complete")
    by_fact = report.trace(t["by_fact"])._repr_markdown_()
    assert "2. `exact` `(2.2)` · line" in by_fact
    assert r"   - (2.2) `spec` `(2.1)` $x$: $x + 0 = x$" in by_fact
    assert "open goals:" in report.trace(t["split_goal"])._repr_markdown_()
    assert "failed:" in report.trace(t["broken"])._repr_markdown_()
    assert str(report.trace(t["step_up"])).startswith("theorem demo.trace.step_up: VERIFIED")


def test_trace_changes_no_result() -> None:
    thy, t = build()
    plain = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    bundle = thy._export
    traced = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS, trace=True)
    assert all(r.trace is None for r in plain.results)
    assert [(r.name, r.status, r.axioms) for r in plain.results] == [
        (r.name, r.status, r.axioms) for r in traced.results
    ]
    assert thy._export == bundle
    imported = [r for r in traced.results if not r.name.startswith("demo.trace.")]
    assert imported and all(r.trace is None for r in imported)  # only this theory
    with pytest.raises(KeyError):
        plain.trace(t["step_up"])


def test_formula_of_a_proof_context() -> None:
    shown: list[str] = []
    thy = Theory("demo.trace.formula")

    @thy.theorem
    def curry() -> Prop:
        return (P >> Q) >> (P >> Q)

    @thy.proof(curry)
    def _(ctx: ProofContext) -> None:
        ctx.intro()
        shown.append(formula(ctx)._repr_markdown_())
        ctx.intro()
        ctx.auto()
        shown.append(formula(ctx)._repr_markdown_())

    assert thy.check().ok
    assert shown == [r"goal 1/1" + "\n\n" + r"$$h_{1} : P \to Q \vdash P \to Q$$", "no goals"]
