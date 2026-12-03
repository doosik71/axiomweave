"""Proof search loop `ctx.prove()` (ai-spec §7).

A plan is a tree of tactics: it closes a goal with `auto` or `ring`, possibly
after `intro` and `induction`. The proof context cannot be rolled back, so each
plan is first run in a trial context built from the current goal; only a plan
that closes the trial is replayed on the real context.
"""

import importlib.util
import time
from collections.abc import Sequence
from dataclasses import dataclass
from typing import TYPE_CHECKING, Any

from axiomweave.core.expressions import ForAll, Prop, Term
from axiomweave.errors import AxwError, ProofNotFound, TacticError

if TYPE_CHECKING:
    from axiomweave.language.proof import Fact, GoalView, ProofContext

NAT = "arith.Nat"
MAX_LEMMAS = 8
DEFAULT_INDUCTION_DEPTH = 1
DEFAULT_MAX_PLANS = 50
PLAN_AUTO_LIMIT = 20_000  # auto steps per trial (ai-spec §7.4)
DEEP_DEPTH = 6  # the deeper auto plans (ai-spec §7.4)
FORWARD_ROUNDS = 3  # forward chaining rounds (ai-spec §7.4)
FORWARD_WIDTH = 8  # new facts kept per round
FORWARD_MATCHES = 64  # substitutions considered per rule
REFUTE_TIMEOUT_MS = 2000  # the counterexample search before planning (ai-spec §8.4)


@dataclass(frozen=True)
class Plan:
    """`kind` is "auto", "ring", "lemmas" (intro, then auto with `lemmas`),
    "induction" (`intros` intros, induction, then `subs` for base and step) or
    "witness_ring" (destructure, give `witness`, eliminate defined variables, ring),
    "split" (intro, split, `subs` for the two sides) or "forward" (apply each rule
    of `steps` at its terms to the hypotheses, keeping every result as a hypothesis,
    then `subs[0]`; a rule is a lemma handle or a hypothesis formula).
    "decide" (intro, then decide), "interval" (case split by interval_cases on the
    hypothesis `on`, then `subs[0]` for every case) or "close" (decide, else auto).
    `depth` is the auto depth (None: the default)."""

    kind: str
    lemmas: tuple[object, ...] = ()
    intros: int = 0
    subs: tuple["Plan", ...] = ()
    depth: int | None = None
    witness: Term | None = None
    steps: tuple[tuple[object, tuple[Term, ...]], ...] = ()
    on: Prop | None = None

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
            rules = ", ".join(_rule_name(rule) for rule, _ in self.steps)
            return f"forward({rules}; {self.subs[0]})"
        if self.kind == "interval":
            return f"interval_cases({self.on}; {self.subs[0]})"
        return f"{self.kind}({deep})"


class _OutOfPlans(Exception):
    pass


class _OutOfTime(Exception):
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
        known = _hypothesis_facts(ctx)
        for rule, terms in plan.steps:
            known.extend(_with_conjuncts(ctx, [_keep(ctx, _apply(ctx, rule, terms, known))]))
        execute(ctx, plan.subs[0])
    elif plan.kind == "decide":
        _intro_prefix(ctx)
        ctx.decide()
    elif plan.kind == "close":
        try:
            ctx.decide()  # decide leaves the goal unchanged when it fails
        except AxwError:
            ctx.auto(limit=PLAN_AUTO_LIMIT)
    elif plan.kind == "interval":
        assert plan.on is not None
        # the bound may be a hypothesis or a conjunct of one, as in _forward
        bound = next(f for f in _hypothesis_facts(ctx) if f.prop == plan.on)
        count = ctx.interval_cases(bound)
        for _ in range(count):
            with ctx.focus():
                execute(ctx, plan.subs[0])
    else:  # pragma: no cover - plans are built only here
        raise AssertionError(plan.kind)


# --- forward chaining (ai-spec §7.4) -------------------------------------------------


def _rule_name(rule: object) -> str:
    return "hyp" if isinstance(rule, Prop) else _lemma_name(rule)


def _with_conjuncts(ctx: "ProofContext", facts: list["Fact"]) -> list["Fact"]:
    index = 0
    while index < len(facts):
        if facts[index].prop.tag == "and":
            facts.extend([ctx.and_left(facts[index]), ctx.and_right(facts[index])])
        index += 1
    return facts


def _hypothesis_facts(ctx: "ProofContext") -> list["Fact"]:
    """Introduce the ∀/→ prefix; the hypotheses as facts, with their conjuncts."""
    from axiomweave.language.proof import Fact, _hyp

    _intro_prefix(ctx)
    goal = ctx._current()
    return _with_conjuncts(ctx, [Fact(prop, _hyp(name), goal.names) for name, prop in goal.context])


def _prefix(statement: Prop) -> tuple[list[Term], Prop]:
    variables: list[Term] = []
    body = statement
    while body.tag == "forall":
        variables.append(body.var)
        body = body.body
    return variables, body


def _match_every(
    premises: list[Prop], props: list[Prop], keys: frozenset[Any], subst: dict[Any, Term]
) -> list[dict[Any, Term]]:
    """Substitutions matching every premise to some hypothesis (at most FORWARD_MATCHES).
    An (in)equation premise may also be left unmatched; the caller then requires its
    instance to be closed and decidably true (ai-spec §7.4)."""
    if not premises:
        return [subst]
    found: list[dict[Any, Term]] = []
    for prop in props:
        trial = dict(subst)
        if _prop_match(premises[0], prop, keys, trial):
            found.extend(_match_every(premises[1:], props, keys, trial))
            if len(found) >= FORWARD_MATCHES:
                return found[:FORWARD_MATCHES]
    if _decidable_shape(premises[0]):
        found.extend(_match_every(premises[1:], props, keys, dict(subst)))
    return found[:FORWARD_MATCHES]


def _decidable_shape(prop: Prop) -> bool:
    """t = u or t ≠ u: premises that decide() may discharge once they are closed."""
    if prop.tag == "imp" and prop.right.tag == "false":
        prop = prop.left
    return prop.tag == "eq"


def _decided(ctx: "ProofContext", prop: Prop) -> bool:
    """True if prop is closed and decidably true (language-spec §14.9)."""
    from axiomweave.language.numeric import Numeric

    try:
        return Numeric(ctx, "decide").decidable(prop) is True
    except AxwError:  # a value above the limit
        return False


def _rules(ctx: "ProofContext", facts: list["Fact"]) -> list[tuple[object, Prop, int]]:
    """Forward rules: hypotheses with premises (∀x̄. A → … → B or A → B), then
    eligible lemmas (§7.3 conditions 1, 2, 4, 5); a hypothesis rule gets a bonus."""
    props = [f.prop for f in facts]
    goal_exists = any(_has_exists(p) for p in [ctx.goals[0].target, *props])
    rules: list[tuple[object, Prop, int]] = []
    for prop in props:
        if _premises(_prefix(prop)[1])[0]:
            rules.append((prop, prop, 100))
    candidates = ctx._candidates() if ctx._candidates is not None else ()
    for handle, axioms in candidates:
        ref = ctx._resolve(handle)
        statement = ref.statement
        if "classical.em" in axioms or ref.sort_params or statement.signature():
            continue
        if _permutative(statement) or (_has_exists(statement) and not goal_exists):
            continue
        rules.append((handle, statement, 0))
    return rules


def _applicable(
    ctx: "ProofContext", facts: list["Fact"]
) -> list[tuple[object, tuple[Term, ...], bool]]:
    """Rule applications whose premises all match hypotheses and whose conclusions
    are new: (rule, terms, closes the goal). Those concluding ⊥ or the target come
    first, then hypothesis rules, then by the size of the matched premises."""
    props = [f.prop for f in facts]
    target = ctx.goals[0].target
    ranked: list[tuple[int, int, object, tuple[Term, ...], bool]] = []
    seen: set[Prop] = set(props)
    for order, (rule, statement, bonus) in enumerate(_rules(ctx, facts)):
        variables, body = _prefix(statement)
        premises, conclusion = _premises(body)
        keys = frozenset(v.key for v in variables)
        size = sum(_size(p) for p in premises)
        for subst in _match_every(premises, props, keys, {}):
            if any(v.key not in subst for v in variables):
                continue
            terms = tuple(subst[v.key] for v in variables)
            instance = conclusion.subst_vars(zip(variables, terms, strict=True))
            if instance in seen:
                continue
            instances = _instances(premises, variables, terms)
            if not all(p in props or _decided(ctx, p) for p in instances):
                continue
            seen.add(instance)
            closes = instance.tag == "false" or instance == target
            score = (1000 if closes else 0) + bonus + size
            ranked.append((-score, order, rule, terms, closes))
    ranked.sort(key=lambda r: r[:2])
    return [(rule, terms, closes) for _, _, rule, terms, closes in ranked]


def _apply(
    ctx: "ProofContext", rule: object, terms: tuple[Term, ...], facts: list["Fact"]
) -> "Fact":
    """The rule at `terms`, with each premise discharged by an equal hypothesis or,
    failing that, by decide() (a closed true (in)equation)."""
    if isinstance(rule, Prop):
        fact = next(f for f in facts if f.prop == rule)
        fact = ctx.spec(fact, *terms) if terms else fact
    else:
        fact = ctx.spec(ctx.thm(rule), *terms) if terms else ctx.thm(rule)
    while fact.prop.tag == "imp":
        premise = fact.prop.left
        known = next((f for f in facts if f.prop == premise), None)
        if known is None:
            known = ctx.have(premise)
            with ctx.focus():
                ctx.decide()
        fact = ctx.mp(fact, known)
    return fact


def _instances(premises: list[Prop], variables: list[Term], terms: tuple[Term, ...]) -> list[Prop]:
    return [p.subst_vars(zip(variables, terms, strict=True)) for p in premises]


def _keep(ctx: "ProofContext", derived: "Fact") -> "Fact":
    """Add a derived fact to the goal as a hypothesis (have, then exact)."""
    kept = ctx.have(derived.prop)
    with ctx.focus():
        ctx.exact(derived)
    return kept


def _decide_applies(ctx: "ProofContext", view: "GoalView") -> bool:
    """decide() can close the goal: after the ∀/→ prefix, a closed target that is true or
    a closed hypothesis that is false."""
    from axiomweave.language.numeric import Numeric

    hypotheses, core = _sequent(view)
    numeric = Numeric(ctx, "decide")
    try:
        if numeric.decidable(core) is True:
            return True
        return any(numeric.decidable(h) is False for h in hypotheses)
    except AxwError:
        return False


def _bounds(ctx: "ProofContext", facts: list["Fact"]) -> list[Prop]:
    """Hypotheses le(x, t) or lt(x, t) with t closed and at most MAX_CASES cases."""
    from axiomweave.language.numeric import MAX_CASES, Numeric

    numeric = Numeric(ctx, "interval_cases")
    found: list[Prop] = []
    for fact in facts:
        shape = numeric._interval_shape(fact.prop)
        if shape is None or fact.prop in found:
            continue
        strict, _, bound = shape
        try:
            value = numeric.value(bound)
        except AxwError:
            continue
        if value is not None and value + 1 - strict <= MAX_CASES:
            found.append(fact.prop)
    return found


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
    if node[0] != "app":  # call, λ or a proposition (L4): an opaque leaf
        return ("~", term._alpha_key())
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
        new = {key: t for key, t in inner.items() if key != pattern.var.key and key not in subst}
        if any(prop.var.key in t.free_vars() for t in new.values()):
            return False  # a lemma variable would stand for a term with the bound variable
        subst.update(new)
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
        self,
        ctx: "ProofContext",
        lemmas: Sequence[object] | None,
        max_plans: int,
        deadline: float | None = None,
        trace: list[dict[str, Any]] | None = None,
    ) -> None:
        self.ctx = ctx
        self.lemmas = None if lemmas is None else tuple(lemmas)
        self.max_plans = max_plans
        self.deadline = deadline  # time.perf_counter() value (ai-spec §8.3)
        self.trace = trace  # one entry per tried plan (ai-spec §8.5)
        self.tried = 0
        self.has_sympy = importlib.util.find_spec("sympy") is not None

    def _try(self, view: "GoalView", plan: Plan) -> bool:
        self.tried += 1
        if self.tried > self.max_plans:
            raise _OutOfPlans
        if self.deadline is not None and time.perf_counter() > self.deadline:
            raise _OutOfTime
        start = time.perf_counter()
        try:
            trial = _trial(self.ctx, view)
            execute(trial, plan)
            ok = not trial.goals
        except AxwError:
            ok = False
        if self.trace is not None:
            self.trace.append(
                {
                    "goal": str(_closed(view)),
                    "plan": str(plan),
                    "ok": ok,
                    "seconds": round(time.perf_counter() - start, 4),
                }
            )
        return ok

    def solve(self, view: "GoalView", depth: int) -> Plan | None:
        if view.target.tag == "and":  # ∧R is invertible: nothing is lost by splitting first
            return self._split(view, depth)
        # Computation and a witness checked by SymPy are cheap and nearly certain.
        candidates: list[Plan] = [Plan("decide")] if _decide_applies(self.ctx, view) else []
        witness = self._witness_plan(view) if self.has_sympy else None
        if witness is not None:
            candidates.append(witness)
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
        if self.lemmas is None:  # forward chaining to ⊥ or the goal is cheap (§7.4)
            forward = self._forward(view)
            if forward is not None:
                return forward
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
        return None

    def _forward(self, view: "GoalView") -> Plan | None:
        """Forward chaining: up to FORWARD_ROUNDS rounds, each adding up to
        FORWARD_WIDTH new facts from lemmas and hypotheses applied to the
        hypotheses, until a fact is ⊥ or the target; then auto() closes the goal
        (e.g. ¬prime(1): lt_irrefl on 2 ≤ 1; is_gcd_unique: both gcd hypotheses,
        then dvd_antisymm). Chains that do not close the goal are not tried."""
        steps: list[tuple[object, tuple[Term, ...]]] = []
        try:
            trial = _trial(self.ctx, view)
            facts = _hypothesis_facts(trial)
            for _ in range(FORWARD_ROUNDS):
                found = _applicable(trial, facts)
                closing = [(rule, terms) for rule, terms, closes in found if closes][:1]
                chosen = closing or [(rule, terms) for rule, terms, _ in found[:FORWARD_WIDTH]]
                for rule, terms in chosen:
                    kept = _keep(trial, _apply(trial, rule, terms, facts))
                    facts.extend(_with_conjuncts(trial, [kept]))
                    steps.append((rule, terms))
                if closing:
                    plan = Plan("forward", subs=(Plan("auto"),), steps=tuple(steps))
                    return plan if self._try(view, plan) else None
                if not chosen:
                    break
        except AxwError:
            return None
        # No chain reaches ⊥ or the target: split by a small bound on a variable,
        # e.g. m ≤ 2 from m ∣ 2 (le_of_dvd with 2 ≠ 0 decided), and close each case.
        for bound in _bounds(trial, facts):
            case = Plan("interval", subs=(Plan("close"),), on=bound)
            plan = Plan("forward", subs=(case,), steps=tuple(steps)) if steps else case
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


def _refutable(ctx: "ProofContext", view: "GoalView") -> bool:
    """A Z3 model of the goal's negation is a real counterexample (ai-spec §8.4): every
    axiom of the environment is standard or extensional (true in the standard model), the
    goal mentions no defined symbol, and its type definitions are number systems that the
    search translates faithfully (interop-spec §4.7)."""
    from axiomweave.backends.smt import _uses_type_definitions
    from axiomweave.backends.smt_numbers import translatable
    from axiomweave.kernel import EXTENSIONAL_AXIOMS
    from axiomweave.language.theory import Definition

    candidates = ctx._candidates() if ctx._candidates is not None else ()
    for handle, _ in candidates:
        ref = ctx._resolve(handle)
        if ref.kind == "axiom" and EXTENSIONAL_AXIOMS.get(ref.name) != ref.hash:
            return False
    for prop in (view.target, *(p for _, p in view.context)):
        if any(isinstance(c, Definition) for c in prop.symbols()[1]):
            return False
        if prop.is_higher_order():  # Z3 does not decide these goals (language-spec §18.8)
            return False
        if _uses_type_definitions(prop) and not translatable(prop):
            return False
    return True


def _refuted(ctx: "ProofContext", view: "GoalView", timeout: float | None = None) -> bool:
    """The counterexample search before planning; False when it does not apply. It takes
    at most REFUTE_TIMEOUT_MS, and no more than the time limit of prove()."""
    if importlib.util.find_spec("z3") is None or not _refutable(ctx, view):
        return False
    from axiomweave.backends.smt import counterexample

    limit = REFUTE_TIMEOUT_MS if timeout is None else min(REFUTE_TIMEOUT_MS, int(timeout * 1000))
    if limit <= 0:
        return False
    try:
        return counterexample(view, timeout_ms=limit).found
    except AxwError:  # e.g. a construct the encoder does not support
        return False


def prove(
    ctx: "ProofContext",
    lemmas: Sequence[object] | None,
    induction_depth: int,
    max_plans: int,
    timeout: float | None = None,
    trace: list[dict[str, Any]] | None = None,
    refute: bool = True,
) -> Plan:
    """Find a plan for the current goal, replay it on `ctx`, and return it."""
    start = time.perf_counter()
    view = ctx.goals[0]
    if refute and _refuted(ctx, view, timeout):
        if trace is not None:
            seconds = round(time.perf_counter() - start, 4)
            trace.append(
                {
                    "goal": str(_closed(view)),
                    "plan": "counterexample",
                    "ok": False,
                    "seconds": seconds,
                }
            )
        raise ProofNotFound("prove: the goal has a counterexample")
    deadline = None if timeout is None else start + timeout
    planner = Planner(ctx, lemmas, max_plans, deadline, trace)
    try:
        plan = planner.solve(view, induction_depth)
    except _OutOfPlans:
        plan = None
    except _OutOfTime:
        raise ProofNotFound(
            f"prove: time limit of {timeout} s reached ({planner.tried - 1} plans tried)"
        ) from None
    if plan is None:
        raise ProofNotFound(f"prove: no plan found ({min(planner.tried, max_plans)} plans tried)")
    try:
        execute(ctx, plan)
    except AxwError as exc:  # pragma: no cover - plans are deterministic
        raise TacticError(f"prove: replay of {plan} failed (possible defect): {exc}") from exc
    return plan
