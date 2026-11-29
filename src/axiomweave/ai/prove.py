"""Proof search loop `ctx.prove()` (ai-spec §7).

A plan is a tree of tactics: it closes a goal with `auto` or `ring`, possibly
after `intro` and `induction`. The proof context cannot be rolled back, so each
plan is first run in a trial context built from the current goal; only a plan
that closes the trial is replayed on the real context.
"""

import importlib.util
from collections.abc import Sequence
from dataclasses import dataclass
from typing import TYPE_CHECKING, Any

from axiomweave.core.expressions import ForAll, Prop, Term
from axiomweave.errors import AxwError, TacticError

if TYPE_CHECKING:
    from axiomweave.language.proof import Fact, GoalView, ProofContext

NAT = "arith.Nat"
MAX_LEMMAS = 8
DEFAULT_INDUCTION_DEPTH = 1
DEFAULT_MAX_PLANS = 50
PLAN_AUTO_LIMIT = 20_000  # auto steps per trial (ai-spec §7.4)
DEEP_DEPTH = 6  # the deeper auto plans (ai-spec §7.4)
FORWARD_STEPS = 2  # forward lemma applications tried per goal (ai-spec §7.4)


@dataclass(frozen=True)
class Plan:
    """`kind` is "auto", "ring", "lemmas" (intro, then auto with `lemmas`),
    "induction" (`intros` intros, induction, then `subs` for base and step) or
    "witness_ring" (destructure, give `witness`, eliminate defined variables, ring),
    "split" (intro, split, `subs` for the two sides) or "forward" (apply `lemmas[0]`
    at `terms` to hypotheses, keep the result as a hypothesis, then `subs[0]`).
    `depth` is the auto depth (None: the default)."""

    kind: str
    lemmas: tuple[object, ...] = ()
    intros: int = 0
    subs: tuple["Plan", ...] = ()
    depth: int | None = None
    witness: Term | None = None
    terms: tuple[Term, ...] = ()

    def __str__(self) -> str:
        deep = f"depth={self.depth}" if self.depth is not None else ""
        if self.kind == "lemmas":
            names = ", ".join(_lemma_name(item) for item in self.lemmas)
            return f"auto(using=[{names}]{', ' + deep if deep else ''})"
        if self.kind == "induction":
            return f"induction@{self.intros}({self.subs[0]}; {self.subs[1]})"
        if self.kind == "witness_ring":
            return f"exists({self.witness}); ring()"
        if self.kind == "split":
            return f"split({self.subs[0]}; {self.subs[1]})"
        if self.kind == "forward":
            return f"forward({_lemma_name(self.lemmas[0])}; {self.subs[0]})"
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
    elif plan.kind in ("induction", "split"):
        if plan.kind == "split":
            _intro_prefix(ctx)
            ctx.split()
        else:
            for _ in range(plan.intros):
                ctx.intro()
            ctx.induction()
        for sub in plan.subs:
            with ctx.focus():
                execute(ctx, sub)
    elif plan.kind == "forward":
        derived = _forward_fact(ctx, plan.lemmas[0], plan.terms, _hypothesis_facts(ctx))
        ctx.have(derived.prop)
        with ctx.focus():
            ctx.exact(derived)
        execute(ctx, plan.subs[0])
    else:  # pragma: no cover - plans are built only here
        raise AssertionError(plan.kind)


# --- one-step forward reasoning (ai-spec §7.4) ----------------------------------------


def _hypothesis_facts(ctx: "ProofContext") -> list["Fact"]:
    """Introduce the ∀/→ prefix; the hypotheses as facts, with their conjuncts."""
    from axiomweave.language.proof import Fact, _hyp

    _intro_prefix(ctx)
    goal = ctx._current()
    facts = [Fact(prop, _hyp(name), goal.names) for name, prop in goal.context]
    index = 0
    while index < len(facts):
        if facts[index].prop.tag == "and":
            facts.extend([ctx.and_left(facts[index]), ctx.and_right(facts[index])])
        index += 1
    return facts


def _prefix(statement: Prop) -> tuple[list[Term], Prop]:
    variables: list[Term] = []
    body = statement
    while body.tag == "forall":
        variables.append(body.var)
        body = body.body
    return variables, body


def _match_all(
    premises: list[Prop], props: list[Prop], keys: frozenset[Any], subst: dict[Any, Term]
) -> dict[Any, Term] | None:
    """A substitution matching every premise to some hypothesis (first found)."""
    if not premises:
        return subst
    for prop in props:
        trial = dict(subst)
        if _prop_match(premises[0], prop, keys, trial):
            found = _match_all(premises[1:], props, keys, trial)
            if found is not None:
                return found
    return None


def _forward_steps(
    ctx: "ProofContext", facts: list["Fact"]
) -> list[tuple[object, tuple[Term, ...]]]:
    """Lemmas whose premises all match hypotheses, with the instantiating terms:
    first those concluding ⊥ or the target, then by the size of the matched
    premises; conclusions already known are skipped."""
    props = [f.prop for f in facts]
    goal_exists = any(_has_exists(p) for p in [ctx.goals[0].target, *props])
    ranked: list[tuple[int, int, object, tuple[Term, ...]]] = []
    candidates = ctx._candidates() if ctx._candidates is not None else ()
    for index, (handle, axioms) in enumerate(candidates):
        ref = ctx._resolve(handle)
        statement = ref.statement
        if "classical.em" in axioms or ref.sort_params or statement.signature():
            continue
        if _permutative(statement) or (_has_exists(statement) and not goal_exists):
            continue
        variables, body = _prefix(statement)
        premises, conclusion = _premises(body)
        if not premises:
            continue
        keys = frozenset(v.key for v in variables)
        subst = _match_all(premises, props, keys, {})
        if subst is None or any(v.key not in subst for v in variables):
            continue
        terms = tuple(subst[v.key] for v in variables)
        instance = conclusion
        for v, t in zip(variables, terms, strict=True):
            instance = instance.subst_var(v, t)
        if instance in props:
            continue
        score = sum(_size(p) for p in premises)
        if instance.tag == "false" or instance == ctx.goals[0].target:
            score += 1000  # the step closes the goal by itself
        ranked.append((-score, index, handle, terms))
    ranked.sort(key=lambda r: r[:2])
    return [(handle, terms) for _, _, handle, terms in ranked]


def _forward_fact(
    ctx: "ProofContext", handle: object, terms: tuple[Term, ...], facts: list["Fact"]
) -> "Fact":
    """The lemma at `terms`, with each premise discharged by an equal hypothesis."""
    fact = ctx.spec(ctx.thm(handle), *terms)
    while fact.prop.tag == "imp":
        premise = fact.prop.left
        fact = ctx.mp(fact, next(f for f in facts if f.prop == premise))
    return fact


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


def _subterms(term: Term) -> list[Term]:
    found = [term]
    for item in found:
        if item._node[0] == "app":
            found.extend(a for a in item._node[2] if a not in found)
    return found


def _term_constants(term: Term) -> set[str]:
    return {t._node[1].name for t in _subterms(term) if t._node[0] == "app"}


def _matrix(statement: Prop) -> tuple[frozenset[object], Prop]:
    keys = []
    body = statement
    while body.tag == "forall":
        keys.append(body.var.key)
        body = body.body
    return frozenset(keys), body


def _all_terms(props: Sequence[Prop]) -> list[Term]:
    """Subterms of the atoms, also under binders (the lemmas plan introduces the
    ∀/→ prefix before auto, so its variables become ordinary terms)."""
    found: list[Term] = []
    stack = list(props)
    while stack:
        p = stack.pop()
        if p.tag in ("and", "or", "imp"):
            stack.extend([p.left, p.right])
        elif p.tag in ("forall", "exists"):
            stack.append(p.body)
        else:
            sides = p.sides if p.tag == "eq" else p.args if p.tag in ("pvar", "pred") else ()
            for side in sides:
                found.extend(t for t in _subterms(side) if t not in found)
    return found


def _var_patterns(prop: Prop, keys: frozenset[object]) -> list[Term]:
    """The atoms' sides that are applications mentioning a quantified variable."""
    found: list[Term] = []
    stack = [prop]
    while stack:
        p = stack.pop()
        if p.tag in ("and", "or", "imp"):
            stack.extend([p.left, p.right])
        elif p.tag in ("forall", "exists"):
            stack.append(p.body)
        elif p.tag == "eq":
            for side in p.sides:
                if not side.is_var and side.free_vars() & keys and side not in found:
                    found.append(side)
    return found


def _prop_match(pattern: Prop, prop: Prop, keys: frozenset[Any], subst: dict[Any, Term]) -> bool:
    """First-order matching of a lemma's formula against a goal formula; bound
    variables are matched to bound variables of the same sort."""
    from axiomweave.ai.propositional import _match

    tag = pattern.tag
    if tag != prop.tag:
        return False
    if tag == "eq":
        return all(
            _match(a, b, keys, subst) for a, b in zip(pattern.sides, prop.sides, strict=True)
        )
    if tag in ("pvar", "pred"):
        if pattern._node[1] != prop._node[1] or len(pattern.args) != len(prop.args):
            return False
        return all(_match(a, b, keys, subst) for a, b in zip(pattern.args, prop.args, strict=True))
    if tag in ("and", "or", "imp"):
        return _prop_match(pattern.left, prop.left, keys, subst) and _prop_match(
            pattern.right, prop.right, keys, subst
        )
    if tag in ("forall", "exists"):
        if pattern.var.sort != prop.var.sort:
            return False
        inner = dict(subst)
        inner[pattern.var.key] = prop.var
        if not _prop_match(pattern.body, prop.body, keys | {pattern.var.key}, inner):
            return False
        subst.update({key: t for key, t in inner.items() if key != pattern.var.key})
        return True
    return pattern == prop  # atoms and ⊥


def _size(prop: Prop) -> int:
    """Occurrences of function symbols in the formula's atoms."""
    stack, total = [prop], 0
    while stack:
        p = stack.pop()
        if p.tag in ("and", "or", "imp"):
            stack.extend([p.left, p.right])
        elif p.tag in ("forall", "exists"):
            stack.append(p.body)
        else:
            sides = p.sides if p.tag == "eq" else p.args if p.tag in ("pvar", "pred") else ()
            for side in sides:
                stack_terms = [side]
                while stack_terms:
                    t = stack_terms.pop()
                    if t._node[0] == "app":
                        total += 1
                        stack_terms.extend(t._node[2])
    return total


def _premises(body: Prop) -> tuple[list[Prop], Prop]:
    premises = []
    while body.tag == "imp":
        premises.append(body.left)
        body = body.right
    return premises, body


def _sequent(view: "GoalView") -> tuple[list[Prop], Prop]:
    """Hypotheses (with their conjuncts) and target once the ∀/→ prefix is introduced."""
    hypotheses = [p for _, p in view.context]
    core = view.target
    while core.tag in ("forall", "imp"):
        if core.tag == "imp":
            hypotheses.append(core.left)
        core = core.right if core.tag == "imp" else core.body
    index = 0
    while index < len(hypotheses):
        if hypotheses[index].tag == "and":
            hypotheses.extend([hypotheses[index].left, hypotheses[index].right])
        index += 1
    return hypotheses, core


def related_lemmas(ctx: "ProofContext", view: "GoalView") -> tuple[object, ...]:
    """The second selection of ai-spec §7.3 (see `_related`)."""
    return _related(ctx, view)[0]


def _related(
    ctx: "ProofContext", view: "GoalView"
) -> tuple[tuple[object, ...], tuple[object, ...]]:
    """The second selection of ai-spec §7.3: unfolding equations that bring in new
    symbols, then lemmas over the enlarged symbols ranked by relevance (patterns
    matching goal or unfolded terms, premises matching hypotheses, a conclusion
    matching the target), and the focused selection: the unfolding equations and
    the top lemma when its score is strictly the highest (else empty)."""
    from axiomweave.ai.propositional import _match

    props = [view.target, *(p for _, p in view.context)]
    goal_exists = any(_has_exists(p) for p in props)
    goal_constants = _constants(props)
    eligible: list[tuple[object, Prop]] = []
    candidates = ctx._candidates() if ctx._candidates is not None else ()
    for handle, axioms in candidates:
        ref = ctx._resolve(handle)
        statement = ref.statement
        if "classical.em" in axioms or ref.sort_params or statement.signature():
            continue
        if _permutative(statement) or (_has_exists(statement) and not goal_exists):
            continue
        eligible.append((handle, statement))
    terms = _all_terms(props)
    unfolders: list[object] = []
    reached = set(goal_constants)
    unfolded: list[Term] = []
    for handle, statement in eligible:
        keys, body = _matrix(statement)
        if body.tag != "eq":
            continue
        left, right = body.sides
        new = _constants([statement]) - goal_constants
        if left.is_var or not new or not right.free_vars() <= left.free_vars():
            continue
        if not _term_constants(left) <= goal_constants:
            continue  # the left side must already be in the goal's vocabulary
        instances = []
        for t in terms:
            subst: dict[object, Term] = {}
            if _match(left, t, keys, subst):  # type: ignore[arg-type]
                instances.append(right._replace(subst))  # type: ignore[arg-type]
        if instances:
            unfolders.append(handle)
            reached |= new
            unfolded.extend(instances)
    pool = terms + [s for t in unfolded for s in _subterms(t) if s not in terms]
    hypotheses, core = _sequent(view)
    ranked: list[tuple[int, int, object]] = []
    for index, (handle, statement) in enumerate(eligible):
        if handle in unfolders or not _constants([statement]) <= reached:
            continue
        keys, body = _matrix(statement)
        score = 0
        for pattern in _var_patterns(body, keys):
            if any(_match(pattern, t, keys, {}) for t in pool):  # type: ignore[arg-type]
                score += 1
        premises, conclusion = _premises(body)
        for premise in premises:  # weighted by size: le(a, b) says little, prime(p) much
            if any(_prop_match(premise, hyp, keys, {}) for hyp in hypotheses):
                score += _size(premise)
        if _prop_match(conclusion, core, keys, {}):
            score += 1
        if score:
            ranked.append((-score, index, handle))
    ranked.sort(key=lambda r: r[:2])
    chosen = unfolders + [handle for _, _, handle in ranked]
    unique = bool(ranked) and (len(ranked) == 1 or ranked[0][0] < ranked[1][0])
    focused = (*unfolders, ranked[0][2]) if unique else ()
    return tuple(chosen[:MAX_LEMMAS]), focused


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
        if view.target.tag == "and":  # ∧R is invertible: nothing is lost by splitting first
            return self._split(view, depth)
        # A witness checked by SymPy is cheap and nearly certain, so it goes first.
        witness = self._witness_plan(view) if self.has_sympy else None
        candidates: list[Plan] = [witness] if witness is not None else []
        candidates.append(Plan("auto"))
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
        for plan in candidates:
            if self._try(view, plan):
                return plan
        split = self._split(view, depth)
        if split is not None:
            return split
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
        if self.lemmas is None:  # lemmas reached by unfolding, ranked by relevance (§7.3)
            related, focused = _related(self.ctx, view)
            if focused and focused != related:  # the clearly best lemma alone first
                deep.append(Plan("lemmas", focused))
            if related and related != lemmas:
                deep.append(Plan("lemmas", related))
        for plan in deep:
            if self._try(view, plan):
                return plan
        return self._forward(view) if self.lemmas is None else None

    def _forward(self, view: "GoalView") -> Plan | None:
        """Apply a lemma to the hypotheses once, keep the result as a hypothesis, then
        select lemmas again (e.g. 2 ≤ 1 gives 1 ≤ 0, which not_succ_le_zero refutes)."""
        try:
            trial = _trial(self.ctx, view)
            steps = _forward_steps(trial, _hypothesis_facts(trial))
        except AxwError:
            return None
        for handle, terms in steps[:FORWARD_STEPS]:
            try:
                after = _trial(self.ctx, view)
                derived = _forward_fact(after, handle, terms, _hypothesis_facts(after))
                after.have(derived.prop)
                with after.focus():
                    after.exact(derived)
            except AxwError:
                continue
            target = after.goals[0].target
            if derived.prop.tag == "false" or derived.prop == target:
                subs = [Plan("auto")]  # the new hypothesis closes the goal
            else:
                related, focused = _related(self.ctx, after.goals[0])
                subs = [Plan("lemmas", c) for c in dict.fromkeys((focused, related)) if c]
            for sub in subs:
                plan = Plan("forward", lemmas=(handle,), subs=(sub,), terms=terms)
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

    def _split(self, view: "GoalView", depth: int) -> Plan | None:
        """After the ∀/→ prefix, solve the two sides of a conjunction separately, so
        each side gets every plan (e.g. its own witness)."""
        try:
            trial = _trial(self.ctx, view)
            _intro_prefix(trial)
            if trial.goals[0].target.tag != "and":
                return None
            trial.split()
        except AxwError:
            return None
        left_view, right_view = trial.goals
        left = self.solve(left_view, depth)
        if left is None:
            return None
        right = self.solve(right_view, depth)
        if right is None:
            return None
        plan = Plan("split", subs=(left, right))
        return plan if self._try(view, plan) else None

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
