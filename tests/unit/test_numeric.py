"""Computation tactics on closed natural numbers (language-spec §14.9)."""

from collections.abc import Callable

import pytest

from axiomweave import Eq, Falsehood, ForAll, Ne, Not, ProofContext, Prop, Status, Theory, Var
from axiomweave.errors import TacticError
from axiomweave.language.numeric import MAX_CASES, MAX_NUMERAL
from axiomweave.lib.arithmetic.divisibility import divisibility, dvd, le_of_dvd
from axiomweave.lib.arithmetic.order import le, lt
from axiomweave.lib.arithmetic.peano import Nat, add, arith, mul, numeral, zero

N = numeral
m = Var("m", Nat)
STANDARD = {
    "arith.add_zero",
    "arith.add_succ",
    "arith.mul_zero",
    "arith.mul_succ",
    "arith.succ_inj",
    "arith.succ_ne_zero",
    "arith.induction",
}

Proof = Callable[[ProofContext], None]


def check(statement: Prop, proof: Proof, imports: tuple[Theory, ...] = (divisibility,)) -> object:
    thy = Theory("demo.numeric", imports=list(imports))

    @thy.theorem
    def t() -> Prop:
        return statement

    thy.proof(t)(proof)
    return thy.check().results[-1]


def verified(statement: Prop, proof: Proof, imports: tuple[Theory, ...] = (divisibility,)) -> None:
    result = check(statement, proof, imports)
    assert result.status is Status.VERIFIED, result.diagnostics  # type: ignore[attr-defined]
    assert result.axioms <= STANDARD  # type: ignore[attr-defined]


def rejected(statement: Prop, proof: Proof, message: str) -> None:
    result = check(statement, proof)
    assert result.status is Status.REJECTED  # type: ignore[attr-defined]
    assert message in str(result.diagnostics[0])  # type: ignore[attr-defined]


def norm_num(ctx: ProofContext) -> None:
    ctx.norm_num()


def decide(ctx: ProofContext) -> None:
    ctx.decide()


# --- eval_num and norm_num -------------------------------------------------------------


def test_eval_num_proves_the_value() -> None:
    def proof(ctx: ProofContext) -> None:
        fact = ctx.eval_num(add(mul(N(3), N(4)), N(2)))
        assert fact.prop == Eq(add(mul(N(3), N(4)), N(2)), N(14))
        ctx.exact(fact)

    verified(Eq(add(mul(N(3), N(4)), N(2)), N(14)), proof)


@pytest.mark.parametrize(
    "statement",
    [
        Eq(mul(N(3), N(4)), N(12)),
        Eq(add(N(5), zero), mul(N(1), N(5))),
        Ne(add(N(2), N(2)), N(5)),
        Ne(zero, N(3)),
        Ne(N(3), zero),
        Eq(mul(N(4), N(8)), N(32)),
    ],
)
def test_norm_num_closes_true_goals(statement: Prop) -> None:
    verified(statement, norm_num, imports=(arith,))


@pytest.mark.parametrize(
    ("statement", "message"),
    [
        (Eq(add(N(2), N(2)), N(5)), "is false"),
        (Ne(mul(N(2), N(3)), N(6)), "is false"),
        (Eq(N(1), N(1)) & Eq(N(1), N(1)), "needs a goal"),
        (Eq(mul(N(6), N(6)), N(36)), "exceeds the limit"),
    ],
)
def test_norm_num_failures(statement: Prop, message: str) -> None:
    rejected(statement, norm_num, message)


def test_norm_num_rejects_open_terms() -> None:
    def proof(ctx: ProofContext) -> None:
        ctx.intro()
        with pytest.raises(TacticError, match="not between closed"):
            ctx.norm_num()
        ctx.exact(ctx.spec(ctx.thm(_add_zero()), ctx.goals[0].variables[0]))

    verified(ForAll(m, Eq(add(m, zero), m)), proof, imports=(arith,))


def _add_zero() -> object:
    from axiomweave.lib.arithmetic.peano import add_zero

    return add_zero


# --- decide ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    "statement",
    [
        le(N(2), N(5)),
        le(N(3), N(3)),
        Not(le(N(5), N(2))),
        Not(lt(N(3), N(3))),
        lt(zero, N(1)),
        dvd(N(3), N(12)),
        dvd(zero, zero),
        dvd(N(5), zero),
        Not(dvd(N(3), N(10))),
        Not(dvd(zero, N(2))),
        Not(dvd(N(7), N(30))),
        (dvd(N(2), N(6)) & le(N(1), N(2))) >> (Eq(N(1), N(2)) | dvd(N(4), N(8))),
        dvd(N(3), N(7)) >> Eq(zero, N(1)),
        Not(le(N(32), N(31))),
        Not(dvd(N(2), N(31))),
    ],
)
def test_decide_closes_true_propositions(statement: Prop) -> None:
    verified(statement, decide)


def test_decide_refutes_a_false_hypothesis() -> None:
    def proof(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.intro()  # 2 ∣ 7, a false closed hypothesis; the goal is not closed
        ctx.decide()

    verified(ForAll(m, dvd(N(2), N(7)) >> Eq(m, zero)), proof)


@pytest.mark.parametrize(
    ("statement", "message"),
    [
        (dvd(N(3), N(10)), "is false"),
        (ForAll(m, le(zero, m)), "not a decidable"),
        (le(N(40), N(41)), "exceeds the limit"),
    ],
)
def test_decide_failures(statement: Prop, message: str) -> None:
    rejected(statement, decide, message)


def test_failures_leave_the_goal_unchanged() -> None:
    def proof(ctx: ProofContext) -> None:
        before = str(ctx)
        with pytest.raises(TacticError):
            ctx.decide()
        with pytest.raises(TacticError):
            ctx.norm_num()
        assert str(ctx) == before
        ctx.intro()
        ctx.rfl()

    verified(ForAll(m, Eq(m, m)), proof)


def test_decide_without_arith_fails_cleanly() -> None:
    def proof(ctx: ProofContext) -> None:
        with pytest.raises(TacticError, match="needs arith"):
            ctx.decide()  # ⊥ → ⊥ is decidable, but the proof would need arith
        h = ctx.intro()
        ctx.exact(h)

    verified(Falsehood >> Falsehood, proof, imports=())


# --- interval_cases ---------------------------------------------------------------------


def divisors_of_two(ctx: ProofContext) -> None:
    x = ctx.intro()
    h = ctx.intro()
    two_ne_zero = ctx.have(Ne(N(2), zero))
    with ctx.focus():
        ctx.decide()
    bound = ctx.mp(ctx.mp(ctx.spec(ctx.thm(le_of_dvd), x, N(2)), two_ne_zero), h)
    count = ctx.interval_cases(bound)
    assert count == 3
    targets = [str(goal.target) for goal in ctx.goals[:3]]
    assert targets[0].startswith("zero = ")
    for _ in range(count):
        with ctx.focus():
            ctx.decide()


def test_interval_cases_divisors_of_two() -> None:
    verified(ForAll(m, dvd(m, N(2)) >> (Eq(m, N(1)) | Eq(m, N(2)))), divisors_of_two)


def test_interval_cases_order_and_copies() -> None:
    def proof(ctx: ProofContext) -> None:
        x = ctx.intro()
        h = ctx.intro()
        count = ctx.interval_cases(h)
        assert count == 3  # lt(x, 1 + 2): x = 0, 1, 2
        for i, goal in enumerate(ctx.goals):
            assert goal.target == le(N(i), N(5))
            props = [p for _, p in goal.context]
            assert Eq(x, N(i)) in props
            assert lt(N(i), add(N(1), N(2))) in props  # the copy of h
        for _ in range(count):
            with ctx.focus():
                ctx.decide()

    verified(ForAll(m, lt(m, add(N(1), N(2))) >> le(m, N(5))), proof)


def test_interval_cases_empty_range_closes_the_goal() -> None:
    def proof(ctx: ProofContext) -> None:
        ctx.intro()
        h = ctx.intro()
        assert ctx.interval_cases(h) == 0
        assert not ctx.goals

    verified(ForAll(m, lt(m, zero) >> Eq(m, N(7))), proof)


def test_interval_cases_keeps_later_goals_after() -> None:
    def proof(ctx: ProofContext) -> None:
        ctx.split()
        x = ctx.intro()
        h = ctx.intro()
        assert ctx.interval_cases(h) == 2
        assert ctx.goals[0].target == Eq(add(zero, zero), zero)
        assert ctx.goals[2].target == Eq(N(1), N(1))  # the right conjunct comes last
        for _ in range(2):
            with ctx.focus():
                ctx.norm_num()
        ctx.norm_num()
        del x

    statement = ForAll(m, le(m, N(1)) >> Eq(add(m, zero), m)) & Eq(N(1), N(1))
    verified(statement, proof)


@pytest.mark.parametrize(
    ("statement", "message"),
    [
        (ForAll(m, Eq(m, m) >> Eq(m, m)), "needs le(x, t) or lt(x, t)"),
        (ForAll(m, le(m, add(m, N(1))) >> Eq(m, m)), "not a closed term"),
        (ForAll(m, le(m, N(MAX_CASES)) >> Eq(m, m)), "exceed the limit"),
    ],
)
def test_interval_cases_failures(statement: Prop, message: str) -> None:
    def proof(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.interval_cases(ctx.intro())

    rejected(statement, proof, message)


def test_limits_are_documented_values() -> None:
    assert (MAX_NUMERAL, MAX_CASES) == (32, 16)
