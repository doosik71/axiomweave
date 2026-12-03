"""Proof search loop `ctx.prove()` and its auto additions (ai-spec §6.3, §7)."""

from collections.abc import Callable

import pytest

from axiomweave import Eq, ForAll, Ne, ProofContext, Prop, Status, Theory, Var
from axiomweave.ai.prove import MAX_LEMMAS, Plan, select_lemmas
from axiomweave.bench import run
from axiomweave.bench.problems import PROBLEMS
from axiomweave.lib.arithmetic.peano import (
    Nat,
    add,
    arith,
    mul,
    succ,
    succ_inj,
    zero,
)
from axiomweave.lib.logic.classical import classical

BY_NAME = {p.name: p for p in PROBLEMS}
m, n = Var("m", Nat), Var("n", Nat)


def proved(statement: Prop, body: Callable[[ProofContext], None], imports=(arith,)) -> object:
    thy = Theory("demo.prove", imports=list(imports))

    @thy.theorem
    def t() -> Prop:
        return statement

    @thy.proof(t)
    def _(ctx: ProofContext) -> None:
        body(ctx)

    return thy.check().results[-1]


@pytest.mark.parametrize(
    "name",
    [
        "arith.n_ne_succ",
        "arith.add_cancel_right",
        "arith.add_eq_zero",
        "arith.succ_inj_add",
        "arith.one_ne_two",
    ],
)
def test_prove_solves_problems_needing_induction_or_axioms(name: str) -> None:
    record = run(BY_NAME[name], "prove")
    assert record.solved, record.error
    assert "classical.em" not in record.axioms


def test_prove_returns_the_plan() -> None:
    plans: list[Plan] = []

    def body(ctx: ProofContext) -> None:
        plans.append(ctx.prove())

    result = proved(ForAll(n, Ne(n, succ(n))), body)
    assert result.status is Status.VERIFIED, str(result)  # type: ignore[attr-defined]
    plan = plans[0]
    assert plan.kind == "induction"
    assert str(plan).startswith("induction@0(decide(); ")  # the base 0 ≠ S(0) is closed


def test_failure_leaves_the_state_unchanged() -> None:
    states: list[str] = []

    def body(ctx: ProofContext) -> None:
        ctx.intro()
        before = str(ctx)
        with pytest.raises(Exception, match=r"prove: no plan found \(\d+ plans tried\)"):
            ctx.prove(max_plans=2, refute=False)  # the counterexample check is tested below
        states.extend([before, str(ctx)])

    result = proved(ForAll(m, Eq(add(m, succ(zero)), m)), body)  # false, so unprovable
    assert result.status is Status.UNPROVEN  # type: ignore[attr-defined]
    assert states[0] == states[1]


def test_explicit_lemmas() -> None:
    plans: list[Plan] = []

    def body(ctx: ProofContext) -> None:
        plans.append(ctx.prove(lemmas=[succ_inj]))

    result = proved(ForAll(m, Eq(succ(m), succ(zero)) >> Eq(m, zero)), body)
    assert result.status is Status.VERIFIED  # type: ignore[attr-defined]
    assert plans[0].lemmas == (succ_inj,)


def test_lemma_selection() -> None:
    chosen: list[tuple[str, ...]] = []

    def body(ctx: ProofContext) -> None:
        chosen.append(tuple(h.name for h in select_lemmas(ctx, ctx.goals[0])))
        ctx.prove()

    result = proved(ForAll(n, Ne(n, succ(n))), body, imports=(arith, classical))
    assert result.status is Status.VERIFIED  # type: ignore[attr-defined]
    names = chosen[0]
    assert len(names) <= MAX_LEMMAS
    assert names == ("arith.succ_inj",)  # succ_ne_zero mentions zero, absent from the goal
    # theorems with add or mul and classical theorems (schematic, em) are not chosen


def test_arguments() -> None:
    errors: list[str] = []

    def body(ctx: ProofContext) -> None:
        for kwargs in ({"induction_depth": -1}, {"max_plans": 0}):
            try:
                ctx.prove(**kwargs)  # type: ignore[arg-type]
            except Exception as exc:  # noqa: BLE001 - recorded and asserted below
                errors.append(type(exc).__name__)
        ctx.prove()

    proved(Eq(add(zero, zero), zero), body)
    assert errors == ["AxwTypeError", "AxwTypeError"]


# --- auto additions used by the loop ---------------------------------------------------


def test_auto_uses_equalities_derived_by_closure() -> None:
    # (a = b → P), b = a ⊢ P needs the antecedent by symmetry (L→=, ai-spec §7.5).
    thy = Theory("demo.prove.eq")
    U = thy.sort("U")
    a = thy.const("a", [], U)
    b = thy.const("b", [], U)
    P = Prop.symbol("P")

    @thy.theorem
    def t() -> Prop:
        return (Eq(a, b) >> P) >> (Eq(b, a) >> P)

    @thy.proof(t)
    def _(ctx: ProofContext) -> None:
        ctx.auto()

    assert thy.check().ok


def test_auto_instantiates_the_whole_prefix_by_matching() -> None:
    def body(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.intro()
        h = ctx.intro()  # S(m) = S(n)
        ctx.auto(using=[h, ctx.thm(succ_inj)], depth=1)  # one instantiation of ∀m n

    statement = ForAll([m, n], Eq(succ(m), succ(n)) >> Eq(m, n))
    result = proved(statement, body)
    assert result.status is Status.VERIFIED, str(result)  # type: ignore[attr-defined]


# --- deep plans, witness + ring, permutative lemmas (ai-spec §7.3–7.4) ------------------


def test_deep_auto_plan_for_long_chains() -> None:
    record = run(BY_NAME["fol.iterate_4"], "prove")  # needs four instantiations
    assert record.solved, record.error


def test_witness_then_ring_plan() -> None:
    pytest.importorskip("sympy")  # ring on Nat needs SymPy
    plans: list[Plan] = []
    from axiomweave.bench.core import problem_theory

    def body(ctx: ProofContext) -> None:
        plans.append(ctx.prove())

    result = problem_theory(BY_NAME["arith.le_add_both"], body).check().results[-1]
    assert result.status is Status.VERIFIED, str(result)
    assert plans[0].kind == "witness_ring"
    assert str(plans[0]) == "exists(add(k, k1)); ring()"


def test_permutative_lemmas_are_not_selected() -> None:
    from axiomweave.ai.prove import _permutative
    from axiomweave.lib.arithmetic.peano import add_assoc, add_comm, add_right_comm, mul_comm

    assert _permutative(add_comm.statement) and _permutative(add_right_comm.statement)
    assert _permutative(mul_comm.statement)
    assert not _permutative(add_assoc.statement)  # the two sides have different shapes
    chosen: list[tuple[str, ...]] = []

    def body(ctx: ProofContext) -> None:
        chosen.append(tuple(h.name for h in select_lemmas(ctx, ctx.goals[0])))
        ctx.prove()

    proved(ForAll([m, n], Eq(add(m, n), add(n, m)) >> Eq(add(n, m), add(m, n))), body)
    assert "arith.add_comm" not in chosen[0] and "arith.add_assoc" in chosen[0]


def test_small_constant_witnesses() -> None:
    pytest.importorskip("sympy")  # ring on Nat needs SymPy
    record = run(BY_NAME["arith.dvd_refl"], "prove")  # the witness 1 is not in the goal
    assert record.solved, record.error


def test_existential_lemmas_only_for_existential_goals() -> None:
    from axiomweave.lib.arithmetic.order import order

    chosen: list[tuple[str, ...]] = []

    def body(ctx: ProofContext) -> None:
        ctx.intro()
        chosen.append(tuple(h.name for h in select_lemmas(ctx, ctx.goals[0])))
        ctx.prove()

    statement = ForAll([m, n], Eq(add(m, succ(n)), succ(add(m, n))))
    result = proved(statement, body, imports=(order,))
    assert result.status is Status.VERIFIED  # type: ignore[attr-defined]
    assert not any(name.startswith("arith.order.le_") for name in chosen[0])


def test_related_lemmas_reached_by_unfolding() -> None:
    # m · S(x) = 0 mentions no add, but unfolding by mul_succ gives m · x + m = 0,
    # which add_eq_zero_right matches (ai-spec §7.3, second selection).
    from axiomweave.ai.prove import related_lemmas
    from axiomweave.lib.arithmetic.order import order

    x = Var("x", Nat)
    chosen: list[tuple[str, ...]] = []

    def body(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.intro()
        chosen.append(tuple(h.name for h in related_lemmas(ctx, ctx.goals[0])))
        ctx.prove()

    statement = ForAll([m, x], Eq(mul(m, succ(x)), zero) >> Eq(m, zero))
    result = proved(statement, body, imports=(order,))
    assert result.status is Status.VERIFIED, str(result)  # type: ignore[attr-defined]
    assert chosen[0][0] == "arith.mul_succ" and "arith.order.add_eq_zero_right" in chosen[0]
    assert len(chosen[0]) <= MAX_LEMMAS
    record = run(BY_NAME["arith.mul_eq_zero"], "prove")
    assert record.solved, record.error


def test_split_plan_gives_each_conjunct_its_own_witness() -> None:
    from axiomweave.lib.arithmetic.divisibility import dvd
    from axiomweave.lib.arithmetic.peano import numeral

    plans: list[Plan] = []

    def body(ctx: ProofContext) -> None:
        plans.append(ctx.prove())

    two, four, six = numeral(2), numeral(4), numeral(6)
    result = proved(dvd(two, four) & dvd(two, six), body)
    assert result.status is Status.VERIFIED, str(result)  # type: ignore[attr-defined]
    assert plans[0].kind == "split"
    # each closed conjunct gets its own plan; computation comes before a witness
    assert [sub.kind for sub in plans[0].subs] == ["decide", "decide"]


def test_premises_matching_hypotheses_focus_the_selection() -> None:
    from axiomweave.ai.prove import _related
    from axiomweave.bench.core import problem_theory

    focused: list[tuple[str, ...]] = []

    def body(ctx: ProofContext) -> None:
        while ctx.goals[0].target.tag in ("forall", "imp"):
            ctx.intro()
        focused.append(tuple(h.name for h in _related(ctx, ctx.goals[0])[1]))

    problem_theory(BY_NAME["arith.prime_dvd_square"], body).check()
    assert focused[0] == ("arith.prime.prime_dvd_mul",)  # both premises match hypotheses


def test_forward_steps_put_closing_conclusions_first() -> None:
    # ¬prime(1): the conjunct 2 ≤ 1 is lt(1, 1), so lt_irrefl gives ⊥ in one step.
    from axiomweave.ai.prove import _applicable, _hypothesis_facts
    from axiomweave.bench.core import problem_theory

    steps: list[tuple[str, tuple[str, ...], bool]] = []

    def body(ctx: ProofContext) -> None:
        for rule, terms, closes in _applicable(ctx, _hypothesis_facts(ctx)):
            steps.append((getattr(rule, "name", "hyp"), tuple(str(t) for t in terms), closes))

    problem_theory(BY_NAME["arith.not_prime_one"], body).check()
    assert steps[0] == ("arith.order.lt_irrefl", ("succ(zero)",), True)
    assert ("arith.order.le_of_succ_le_succ", ("succ(zero)", "zero"), False) in steps


def test_forward_chaining_uses_hypotheses_as_rules() -> None:
    # is_gcd_unique: each gcd hypothesis ∀d. d ∣ a → d ∣ b → d ∣ g applied to the
    # other gcd gives g ∣ h and h ∣ g, and dvd_antisymm then closes g = h.
    from axiomweave.ai.prove import Planner
    from axiomweave.bench.core import problem_theory

    plans: list[Plan | None] = []

    def body(ctx: ProofContext) -> None:
        plans.append(Planner(ctx, None, 100)._forward(ctx.goals[0]))

    problem_theory(BY_NAME["arith.is_gcd_unique"], body).check()
    plan = plans[0]
    assert plan is not None and plan.kind == "forward"
    rules = [getattr(rule, "name", "hyp") for rule, _ in plan.steps]
    assert rules.count("hyp") >= 2 and rules[-1] == "arith.divisibility.dvd_antisymm"


def test_decide_plan_closes_closed_goals_first() -> None:
    from axiomweave.lib.arithmetic.divisibility import divisibility, dvd
    from axiomweave.lib.arithmetic.peano import numeral

    plans: list[Plan] = []
    statement = dvd(numeral(3), numeral(12)) & ~dvd(numeral(3), numeral(10))
    result = proved(statement, lambda ctx: plans.append(ctx.prove()), imports=(divisibility,))
    assert result.status is Status.VERIFIED, result.diagnostics  # type: ignore[attr-defined]
    assert str(plans[0]) == "split(decide(); decide())"


def test_forward_discharges_closed_premises_and_splits_by_a_bound() -> None:
    from axiomweave.lib.arithmetic.divisibility import divisibility, dvd
    from axiomweave.lib.arithmetic.peano import numeral

    plans: list[Plan] = []
    statement = ForAll(m, dvd(m, numeral(2)) >> (Eq(m, numeral(1)) | Eq(m, numeral(2))))
    result = proved(statement, lambda ctx: plans.append(ctx.prove()), imports=(divisibility,))
    assert result.status is Status.VERIFIED, result.diagnostics  # type: ignore[attr-defined]
    assert "le_of_dvd" in str(plans[0]) and "interval_cases" in str(plans[0])


def test_prove_solves_prime_two() -> None:
    record = run(BY_NAME["arith.prime_two"], "prove")
    assert record.solved, record.error
    assert "classical.em" not in record.axioms


# --- M10: counterexamples, time limit, traces (ai-spec §8) -------------------------------


def test_false_goal_fails_fast_with_a_counterexample() -> None:
    pytest.importorskip("z3")  # the counterexample search needs Z3
    states: list[str] = []

    def body(ctx: ProofContext) -> None:
        ctx.intro()
        before = str(ctx)
        with pytest.raises(Exception, match="prove: the goal has a counterexample"):
            ctx.prove()
        states.extend([before, str(ctx)])

    result = proved(ForAll(m, Eq(add(m, succ(zero)), m)), body)
    assert result.status is Status.UNPROVEN  # type: ignore[attr-defined]
    assert states[0] == states[1]


def test_no_refutation_with_definitions() -> None:
    thy = Theory("demo.refdef", imports=[arith])
    double = thy.define("double", [Nat], Nat, lambda x: add(x, x))
    messages: list[str] = []

    @thy.theorem
    def t() -> Prop:
        return Eq(double(succ(zero)), add(succ(zero), succ(zero)))

    @thy.proof(t)
    def _(ctx: ProofContext) -> None:
        try:
            ctx.prove(max_plans=3)
        except Exception as exc:
            messages.append(str(exc))
            raise

    thy.check()
    # Z3 would treat double as arbitrary and "refute" this true goal; prove must not.
    assert messages and "counterexample" not in messages[0]


def test_no_refutation_with_nonstandard_axioms() -> None:
    thy = Theory("demo.refax", imports=[arith])
    c = thy.const("c", [], Nat)

    @thy.axiom
    def c_is_one() -> Prop:
        return Eq(c, succ(zero))

    @thy.theorem
    def t() -> Prop:
        return Eq(c, succ(zero))

    @thy.proof(t)
    def _(ctx: ProofContext) -> None:
        ctx.prove()  # true from the axiom; a free model of c would falsify it

    report = thy.check(allowed_axioms=["demo.refax.c_is_one", *_standard()])
    assert report.results[-1].status is Status.VERIFIED  # type: ignore[attr-defined]


def _standard() -> list[str]:
    from axiomweave.kernel import STANDARD_AXIOMS

    return list(STANDARD_AXIOMS)


def test_time_limit_and_trace() -> None:
    trace: list[dict[str, object]] = []

    def slow(ctx: ProofContext) -> None:
        with pytest.raises(Exception, match=r"prove: time limit of 1e-09 s reached"):
            ctx.prove(timeout=1e-9, refute=False)
        ctx.prove(trace=trace)

    result = proved(ForAll(n, Ne(n, succ(n))), slow)
    assert result.status is Status.VERIFIED  # type: ignore[attr-defined]
    assert trace and set(trace[0]) == {"goal", "plan", "ok", "seconds"}
    assert trace[-1]["ok"] is True


@pytest.mark.parametrize(
    "kwargs", [{"timeout": 0}, {"timeout": True}, {"trace": "x"}, {"refute": 1}]
)
def test_new_arguments_are_checked(kwargs: dict[str, object]) -> None:
    def body(ctx: ProofContext) -> None:
        with pytest.raises(TypeError):
            ctx.prove(**kwargs)  # type: ignore[arg-type]
        ctx.intro()
        ctx.auto()

    proved(ForAll(n, Eq(n, n)), body)


def test_eval_problems_hide_the_theorem_itself() -> None:
    from axiomweave.bench.eval import eval_problems

    problems = {p.name: p for p in eval_problems()}
    assert len(problems) == 160
    zero_sub = problems["mod.zero_sub"]
    assert "arith.mod.zero_sub" in zero_sub.hidden
    assert "arith.mod.sub_self" in zero_sub.hidden  # declared later
    assert "arith.mod.pred_zero" not in zero_sub.hidden
    # search would find the theorem itself if it were not hidden
    assert not run(zero_sub, "search").solved
