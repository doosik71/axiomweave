"""Proof search loop `ctx.prove()` (ai-spec §7).

A plan is a tree of tactics: it closes a goal with `auto` or `ring`, possibly
after `intro` and `induction`. The proof context cannot be rolled back, so each
plan is first run in a trial context built from the current goal; only a plan
that closes the trial is replayed on the real context.
"""

import importlib.util
from collections.abc import Sequence
from dataclasses import dataclass
from typing import TYPE_CHECKING

from axiomweave.core.expressions import ForAll, Prop, Term
from axiomweave.errors import AxwError, TacticError

if TYPE_CHECKING:
    from axiomweave.language.proof import GoalView, ProofContext

NAT = "arith.Nat"
MAX_LEMMAS = 8
DEFAULT_INDUCTION_DEPTH = 1
DEFAULT_MAX_PLANS = 50
PLAN_AUTO_LIMIT = 20_000  # auto steps per trial (ai-spec §7.4)
DEEP_DEPTH = 6  # the deeper auto plans (ai-spec §7.4)


@dataclass(frozen=True)
class Plan:
    """`kind` is "auto", "ring", "lemmas" (intro, then auto with `lemmas`),
    "induction" (`intros` intros, induction, then `subs` for base and step) or
    "witness_ring" (destructure, give `witness`, eliminate defined variables, ring).
    `depth` is the auto depth (None: the default)."""

    kind: str
    lemmas: tuple[object, ...] = ()
    intros: int = 0
    subs: tuple["Plan", ...] = ()
    depth: int | None = None
    witness: Term | None = None

    def __str__(self) -> str:
        deep = f"depth={self.depth}" if self.depth is not None else ""
        if self.kind == "lemmas":
            names = ", ".join(_lemma_name(item) for item in self.lemmas)
            return f"auto(using=[{names}]{', ' + deep if deep else ''})"
        if self.kind == "induction":
            return f"induction@{self.intros}({self.subs[0]}; {self.subs[1]})"
        if self.kind == "witness_ring":
            return f"exists({self.witness}); ring()"
        return f"{self.kind}({deep})"


class _OutOfPlans(Exception):
    pass


def _lemma_name(item: object) -> str:
    """A lemma is a handle, or (handle, sorts) for an instance of a sort schema."""
    if isinstance(item, tuple):
        handle, sorts = item
        shown = ", ".join(f"{k}={v}" for k, v in sorts.items())
        return f"{getattr(handle, 'name', '?')}[{shown}]"
    return str(getattr(item, "name", "?"))


def _lemma_fact(ctx: "ProofContext", item: object) -> object:
    if isinstance(item, tuple):
        handle, sorts = item
        return ctx.thm(handle, sorts=sorts)
    return ctx.thm(item)


# --- executing a plan ---------------------------------------------------------------


def _intro_prefix(ctx: "ProofContext") -> None:
    while ctx.goals[0].target.tag in ("forall", "imp"):
        ctx.intro()


def _destructure(ctx: "ProofContext") -> list[object]:
    """Introduce the ∀/→ prefix and open every ∃ hypothesis; return the hypotheses."""
    facts: list[object] = []
    while ctx.goals[0].target.tag in ("forall", "imp"):
        introduced = ctx.intro()
        if not isinstance(introduced, Term):
            facts.append(introduced)
    index = 0
    while index < len(facts):
        fact = facts[index]
        if fact.prop.tag == "exists":  # type: ignore[attr-defined]
            _, opened = ctx.obtain(fact)  # type: ignore[arg-type]
            facts.append(opened)
        index += 1
    return facts


def _definition(prop: Prop) -> tuple[Term, Term, bool] | None:
    """For an equation that defines a variable, (variable, value, variable on the right)."""
    if prop.tag != "eq":
        return None
    left, right = prop.sides
    if right.is_var and right.key not in left.free_vars():
        return right, left, True
    if left.is_var and left.key not in right.free_vars():
        return left, right, False
    return None


def execute(ctx: "ProofContext", plan: Plan) -> None:
    """Run a plan on the current goal; it must close the goal."""
    if plan.kind == "auto":
        ctx.auto(limit=PLAN_AUTO_LIMIT, depth=plan.depth)
    elif plan.kind == "ring":
        while ctx.goals[0].target.tag == "forall":
            ctx.intro()
        ctx.ring()
    elif plan.kind == "lemmas":
        _intro_prefix(ctx)
        ctx.auto(
            using=[_lemma_fact(ctx, item) for item in plan.lemmas],  # type: ignore[misc]
            limit=PLAN_AUTO_LIMIT,
            depth=plan.depth,
        )
    elif plan.kind == "witness_ring":
        facts = _destructure(ctx)
        assert plan.witness is not None
        ctx.exists(plan.witness)
        for fact in facts:
            found = _definition(fact.prop)  # type: ignore[attr-defined]
            if found is not None and ctx.goals[0].target.contains(found[0]):
                ctx.rewrite(fact, reverse=found[2])  # type: ignore[arg-type]
        ctx.ring()
    elif plan.kind == "induction":
        for _ in range(plan.intros):
            ctx.intro()
        ctx.induction()
        for sub in plan.subs:
            with ctx.focus():
                execute(ctx, sub)
    else:  # pragma: no cover - plans are built only here
        raise AssertionError(plan.kind)


# --- trial contexts (ai-spec §7.1) ----------------------------------------------------


def _closed(view: "GoalView") -> Prop:
    statement = view.target
    for _, hyp in reversed(view.context):
        statement = hyp >> statement
    return ForAll(list(view.variables), statement) if view.variables else statement


def _trial(ctx: "ProofContext", view: "GoalView") -> "ProofContext":
    from axiomweave.language.proof import ProofContext

    trial = ProofContext(_closed(view), ctx._resolve, ctx._candidates)
    for var in view.variables:
        trial.intro(var.name)
    for _ in view.context:
        trial.intro()
    return trial


# --- lemma selection (ai-spec §7.3) ---------------------------------------------------


def _constants(props: Sequence[Prop]) -> set[str]:
    names: set[str] = set()
    for p in props:
        _, consts = p.symbols()
        names |= {c.name for c in consts}
    return names


def _sorts(props: Sequence[Prop]) -> list[object]:
    found: list[object] = []
    for p in props:
        sorts, _ = p.symbols()
        for s in sorted(sorts, key=lambda s: s.name):
            if s not in found:
                found.append(s)
    return found


def _shape(term: Term) -> object:
    node = term._node
    if node[0] == "var":
        return "_"
    return (node[1].name, tuple(_shape(a) for a in node[2]))


def _permutative(statement: Prop) -> bool:
    """∀x̄. l = r where r is l with its variables permuted (e.g. add_comm). Such
    equations match almost every term and swamp the ∀L search (ai-spec §7.3)."""
    body = statement
    while body.tag == "forall":
        body = body.body
    if body.tag != "eq":
        return False
    left, right = body.sides
    return _shape(left) == _shape(right) and left.free_vars() == right.free_vars()


def _has_exists(prop: Prop) -> bool:
    tag = prop.tag
    if tag == "exists":
        return True
    if tag == "forall":
        return _has_exists(prop.body)
    if tag in ("and", "or", "imp"):
        return _has_exists(prop.left) or _has_exists(prop.right)
    return False


def select_lemmas(ctx: "ProofContext", view: "GoalView") -> tuple[object, ...]:
    """Lemmas for `auto(using=...)`; a sort schema contributes one instance for each
    combination of the goal's sorts (ai-spec §7.3)."""
    import itertools

    props = [view.target, *(p for _, p in view.context)]
    goal_exists = any(_has_exists(p) for p in props)
    goal_constants = _constants(props)
    goal_sorts = _sorts(props)
    chosen: list[object] = []
    candidates = ctx._candidates() if ctx._candidates is not None else ()
    for handle, axioms in candidates:
        if "classical.em" in axioms:
            continue
        ref = ctx._resolve(handle)
        statement = ref.statement
        if statement.signature() or _permutative(statement):
            continue
        if _has_exists(statement) and not goal_exists:  # e.g. le_refl for an equation
            continue
        if not _constants([statement]) <= goal_constants:
            continue
        if not ref.sort_params:
            chosen.append(handle)
        else:
            for combination in itertools.product(goal_sorts, repeat=len(ref.sort_params)):
                chosen.append((handle, dict(zip(ref.sort_params, combination, strict=True))))
        if len(chosen) >= MAX_LEMMAS:
            break
    return tuple(chosen[:MAX_LEMMAS])


# --- plan enumeration (ai-spec §7.4) --------------------------------------------------


class Planner:
    def __init__(
        self, ctx: "ProofContext", lemmas: Sequence[object] | None, max_plans: int
    ) -> None:
        self.ctx = ctx
        self.lemmas = None if lemmas is None else tuple(lemmas)
        self.max_plans = max_plans
        self.tried = 0
        self.has_sympy = importlib.util.find_spec("sympy") is not None

    def _try(self, view: "GoalView", plan: Plan) -> bool:
        self.tried += 1
        if self.tried > self.max_plans:
            raise _OutOfPlans
        try:
            trial = _trial(self.ctx, view)
            execute(trial, plan)
        except AxwError:
            return False
        return not trial.goals

    def solve(self, view: "GoalView", depth: int) -> Plan | None:
        candidates: list[Plan] = [Plan("auto")]
        body = view.target
        prefix: list[str] = []
        while body.tag == "forall":
            prefix.append(body.var.sort.name)
            body = body.body
        if self.has_sympy and body.tag == "eq" and body.sides[0].sort.name == NAT:
            candidates.append(Plan("ring"))
        lemmas = self.lemmas if self.lemmas is not None else select_lemmas(self.ctx, view)
        if lemmas:
            candidates.append(Plan("lemmas", lemmas))
        witness = self._witness_plan(view) if self.has_sympy else None
        if witness is not None:
            candidates.append(witness)
        for plan in candidates:
            if self._try(view, plan):
                return plan
        if depth > 0:
            for position, sort in enumerate(prefix):
                if sort != NAT:
                    continue
                found = self._induction(view, position, depth)
                if found is not None:
                    return found
        # Deeper instantiation last, e.g. for chains like f(f(f(f(a)))) (ai-spec §7.4).
        deep = [Plan("auto", depth=DEEP_DEPTH)]
        if lemmas:
            deep.append(Plan("lemmas", lemmas, depth=DEEP_DEPTH))
        for plan in deep:
            if self._try(view, plan):
                return plan
        return None

    def _witness_plan(self, view: "GoalView") -> Plan | None:
        """A witness w for ∃k:Nat. t = u (after destructuring) such that t[w] = u[w]
        is a polynomial identity once defined variables are replaced (SymPy)."""
        import itertools

        from axiomweave.ai.propositional import _function_symbols, _terms
        from axiomweave.backends.symbolic import check_identity

        try:
            trial = _trial(self.ctx, view)
            facts = _destructure(trial)
        except AxwError:
            return None
        goal = trial.goals[0].target
        if goal.tag != "exists" or goal.var.sort.name != NAT or goal.body.tag != "eq":
            return None
        props = [goal, *(f.prop for f in facts)]  # type: ignore[attr-defined]
        terms = [t for t in _terms(props) if t.sort == goal.var.sort]
        variables = [t for t in terms if t.is_var]
        combined = [
            const(*args)
            for const in _function_symbols(props)
            if const.result == goal.var.sort
            for args in itertools.product(
                *[[v for v in variables if v.sort == s] for s in const.args]
            )
        ]
        from axiomweave.lib.arithmetic.peano import succ, zero

        small = [zero, succ(zero)]  # witnesses such as 1 in n · 1 = n (ai-spec §7.4)
        for w in dict.fromkeys([*terms, *combined, *small]):
            body = goal.body.subst_var(goal.var, w)
            for fact in facts:
                found = _definition(fact.prop)  # type: ignore[attr-defined]
                if found is not None:
                    body = body.subst_var(found[0], found[1])
            try:
                if check_identity(*body.sides).identity:
                    return Plan("witness_ring", witness=w)
            except AxwError:
                continue
        return None

    def _induction(self, view: "GoalView", intros: int, depth: int) -> Plan | None:
        try:
            trial = _trial(self.ctx, view)
            for _ in range(intros):
                trial.intro()
            trial.induction()
        except AxwError:
            return None
        base_view, step_view = trial.goals
        base = self.solve(base_view, depth - 1)
        if base is None:
            return None
        step = self.solve(step_view, depth - 1)
        if step is None:
            return None
        plan = Plan("induction", intros=intros, subs=(base, step))
        return plan if self._try(view, plan) else None


def prove(
    ctx: "ProofContext",
    lemmas: Sequence[object] | None,
    induction_depth: int,
    max_plans: int,
) -> Plan:
    """Find a plan for the current goal, replay it on `ctx`, and return it."""
    planner = Planner(ctx, lemmas, max_plans)
    try:
        plan = planner.solve(ctx.goals[0], induction_depth)
    except _OutOfPlans:
        plan = None
    if plan is None:
        raise TacticError(f"prove: no plan found ({min(planner.tried, max_plans)} plans tried)")
    try:
        execute(ctx, plan)
    except AxwError as exc:  # pragma: no cover - plans are deterministic
        raise TacticError(f"prove: replay of {plan} failed (possible defect): {exc}") from exc
    return plan
