"""Recorded proof traces for notebooks (tooling-spec §5.5–§5.6).

`Theory.check(trace=True)` gives each proof context a `Recorder`. The goal tactics that the
proof function calls directly become steps (the goal they acted on and the open goals after
them). The forward rules are not steps: the facts they build remember how they were made,
and a step lists the facts it uses, in the order they were made, with the propositions they
prove (each once; later steps refer to them by label). Calls made inside a tactic
(automation, helpers of the tactic itself) are not recorded. Recording only observes: it
changes no goal, derivation or result, and the kernel does not check it.
"""

import functools
import sys
from collections.abc import Callable
from dataclasses import dataclass
from typing import Any

from axiomweave.core.expressions import Prop, Term

#: goal tactics: each direct call is a step
STEP_TACTICS = (
    "intro",
    "split",
    "left",
    "right",
    "cases",
    "exfalso",
    "apply",
    "exact",
    "assumption",
    "have",
    "exists",
    "obtain",
    "rfl",
    "rewrite",
    "induction",
    "funext",
    "propext",
    "auto",
    "prove",
    "ring",
    "linarith",
    "norm_num",
    "decide",
    "interval_cases",
)
#: forward rules: their facts are listed under the step that uses them
FACT_RULES = (
    "thm",
    "spec",
    "mp",
    "and_intro",
    "and_left",
    "and_right",
    "or_inl",
    "or_inr",
    "absurd",
    "refl",
    "symm",
    "trans",
    "congr",
    "subst",
    "lift",
    "ring_eq",
    "eval_num",
)

#: an argument as shown: a term or prop, a (variable, body) context, or code text
Argument = Term | Prop | tuple[Term, Term | Prop] | str


@dataclass(frozen=True)
class DerivedFact:
    """A fact built by a forward rule, shown under the first step that uses it."""

    label: str  # "6.2": the 2nd fact listed under step 6
    rule: str  # the method name, e.g. "spec"; for "thm" the argument is the declaration
    arguments: tuple[Argument, ...]  # facts by label or hypothesis name
    prop: Prop  # what it proves


@dataclass(frozen=True)
class ProofStep:
    """One goal tactic called by the proof function."""

    index: int  # from 1
    tactic: str  # the method name, e.g. "intro"
    arguments: tuple[Argument, ...]  # terms and props as given, facts by label or name
    line: int | None  # line of the call in the proof function's file
    before: Any  # GoalView the tactic acted on (None if there was no goal)
    after: tuple[Any, ...]  # GoalViews open afterwards, the current goal first
    error: str | None = None  # the exception message if the tactic failed
    facts: tuple[DerivedFact, ...] = ()  # facts it uses, listed here for the first time


@dataclass(frozen=True, repr=False)
class ProofTrace:
    """The recorded steps of one proof (tooling-spec §5.5)."""

    theorem: str
    statement: Prop
    status: Any  # Status of the theorem
    steps: tuple[ProofStep, ...]

    def __repr__(self) -> str:
        return f"<ProofTrace {self.theorem}: {len(self.steps)} steps, {_status(self.status)}>"

    def _repr_markdown_(self) -> str:
        from axiomweave.language import latex

        lines = [f"**`{self.theorem}`** · {_status(self.status)}", ""]
        lines += [f"$${latex.prop(self.statement)}$$", ""]
        previous: tuple[Any, ...] = (_initial(self.statement),)
        for step in self.steps:
            lines.append(f"{step.index}. {_heading(step, previous)}")
            if step.facts:
                lines.append("")
                for fact in step.facts:
                    shown = _call(fact.rule, fact.arguments, markdown=True)
                    lines.append(f"   - ({fact.label}) {shown}: ${latex.prop(fact.prop)}$")
            for goal in _new_goals(step, previous):
                lines += ["", f"   $${_goal_latex(goal, step.before)}$$"]
            lines.append("")
            previous = step.after
        lines.append(_ending(self.steps, markdown=True))
        return "\n".join(lines)

    def __str__(self) -> str:
        lines = [f"theorem {self.theorem}: {_status(self.status)}", f"  {self.statement}"]
        previous: tuple[Any, ...] = (_initial(self.statement),)
        for step in self.steps:
            lines.append(f"{step.index}. {_heading(step, previous, markdown=False)}")
            for fact in step.facts:
                shown = _call(fact.rule, fact.arguments, markdown=False)
                lines.append(f"     ({fact.label}) {shown}: {fact.prop}")
            for goal in _new_goals(step, previous):
                lines.append("     " + _goal_text(goal, step.before))
            previous = step.after
        lines.append(_ending(self.steps, markdown=False))
        return "\n".join(lines)


def _status(status: Any) -> str:
    return str(getattr(status, "value", status))


def _initial(statement: Prop) -> Any:
    from axiomweave.language.proof import GoalView

    return GoalView((), statement)


def _new_goals(step: ProofStep, previous: tuple[Any, ...]) -> list[Any]:
    return [goal for goal in step.after if goal not in previous]


def _call(name: str, arguments: tuple[Argument, ...], markdown: bool) -> str:
    from axiomweave.language import latex

    parts = [f"`{name}`" if markdown else name]
    for argument in arguments:
        if isinstance(argument, Prop):
            parts.append(f"${latex.prop(argument)}$" if markdown else str(argument))
        elif isinstance(argument, Term):
            parts.append(f"${latex.term(argument)}$" if markdown else str(argument))
        elif isinstance(argument, tuple):
            var, body = argument
            if markdown:
                text = latex.prop(body) if isinstance(body, Prop) else latex.term(body)
                parts.append(f"${latex.name(var.name)} \\mapsto {text}$")
            else:
                parts.append(f"{var.name} ↦ {body}")
        else:
            parts.append(f"`{argument}`" if markdown else argument)
    return " ".join(parts)


def _heading(step: ProofStep, previous: tuple[Any, ...], markdown: bool = True) -> str:
    text = _call(step.tactic, step.arguments, markdown)
    if step.line is not None:
        text += f" · line {step.line}" if markdown else f" (line {step.line})"
    if step.error is not None:
        text += f" · **failed:** {step.error}" if markdown else f": failed: {step.error}"
    elif len(step.after) < len(previous) and not _new_goals(step, previous):
        text += " · closes the goal" if markdown else ": closes the goal"
    return text


def _goal_latex(goal: Any, before: Any) -> str:
    from axiomweave.language import latex

    variables, context = _added(goal, before)
    return latex.goal(variables, context, goal.target)


def _goal_text(goal: Any, before: Any) -> str:
    variables, context = _added(goal, before)
    parts = [f"{v.name} : {v.sort}" for v in variables]
    parts += [f"{name} : {prop}" for name, prop in context]
    return ", ".join(parts) + (" " if parts else "") + f"⊢ {goal.target}"


def _added(goal: Any, before: Any) -> tuple[list[Any], list[Any]]:
    """The variables and hypotheses of `goal` that `before` did not have."""
    if before is None:
        return list(goal.variables), list(goal.context)
    variables = [v for v in goal.variables if v not in before.variables]
    context = [entry for entry in goal.context if entry not in before.context]
    return variables, context


def _ending(steps: tuple[ProofStep, ...], markdown: bool) -> str:
    from axiomweave.language import latex

    if not steps:
        return "no steps recorded"
    last = steps[-1]
    if last.error is not None:
        return "the proof stopped at a failed step"
    if not last.after:
        return "proof complete"
    if not markdown:
        return "open goals:\n" + "\n".join(f"     {goal}" for goal in last.after)
    goals = "\n\n".join(f"$${latex.goal(g.variables, g.context, g.target)}$$" for g in last.after)
    return "open goals:\n\n" + goals


# --- recording ------------------------------------------------------------------------------


@dataclass
class _Made:
    """A fact built by a forward rule while recording."""

    order: int
    fact: object
    rule: str
    raw: tuple[object, ...]  # the arguments as passed
    label: str | None = None  # set when a step first lists it


class Recorder:
    """Collects the steps of one proof context."""

    def __init__(self) -> None:
        self.steps: list[ProofStep] = []
        self.depth = 0
        self._made: dict[int, _Made] = {}  # id(fact) -> how it was made

    def trace(self, theorem: str, statement: Prop, status: Any) -> ProofTrace:
        return ProofTrace(theorem, statement, status, tuple(self.steps))

    def add(
        self,
        tactic: str,
        raw: tuple[object, ...],
        line: int | None,
        before_goals: tuple[Any, ...],
        after: tuple[Any, ...],
        error: str | None = None,
    ) -> None:
        index = len(self.steps) + 1
        made = self._uses(raw)
        for k, record in enumerate(made, start=1):
            record.label = f"{index}.{k}"
        facts = tuple(
            DerivedFact(
                str(record.label),
                record.rule,
                tuple(self._argument(a) for a in record.raw),
                _proposition(record.fact),
            )
            for record in made
        )
        arguments = tuple(self._argument(a) for a in raw)
        before = before_goals[0] if before_goals else None
        self.steps.append(ProofStep(index, tactic, arguments, line, before, after, error, facts))

    def remember(self, fact: object, rule: str, raw: tuple[object, ...]) -> None:
        self._made[id(fact)] = _Made(len(self._made), fact, rule, raw)

    def _record(self, value: object) -> _Made | None:
        record = self._made.get(id(value))
        return record if record is not None and record.fact is value else None

    def _uses(self, raw: tuple[object, ...]) -> list[_Made]:
        """The recorded facts behind the arguments that no step has listed yet, oldest first."""
        found: dict[int, _Made] = {}

        def visit(value: object) -> None:
            if isinstance(value, list | tuple):
                for item in value:
                    visit(item)
                return
            record = self._record(value)
            if record is None or record.label is not None or record.order in found:
                return
            found[record.order] = record
            for argument in record.raw:
                visit(argument)

        for value in raw:
            visit(value)
        return [found[k] for k in sorted(found)]

    def _argument(self, value: object) -> Argument:
        if isinstance(value, Term | Prop):
            return value
        if (
            isinstance(value, tuple)
            and len(value) == 2
            and isinstance(value[0], Term)
            and value[0].is_var
            and isinstance(value[1], Term | Prop)
        ):
            return (value[0], value[1])  # a context or motive: variable ↦ body
        return self._plain(value)

    def _plain(self, value: object) -> str:
        record = self._record(value)
        if record is not None:
            return f"({record.label})" if record.label else "…"
        derivation = getattr(value, "_derivation", None)
        if isinstance(derivation, dict) and derivation.get("rule") == "hyp":
            return str(derivation["name"])
        if hasattr(value, "_derivation") or hasattr(value, "ref"):
            return "…"
        if isinstance(value, list | tuple):
            inner = ", ".join(self._plain(v) for v in value)
            return f"[{inner}]" if isinstance(value, list) else f"({inner})"
        if isinstance(value, Term):
            return value.name if value.is_var else "…"
        if isinstance(value, str | int | bool | float) or value is None:
            return repr(value)
        named = getattr(value, "name", None)
        return named.rsplit(".", 1)[-1] if isinstance(named, str) else type(value).__name__


def _proposition(fact: object) -> Prop:
    prop = getattr(fact, "prop", None)
    if isinstance(prop, Prop):
        return prop
    return fact.statement  # type: ignore[attr-defined, no-any-return]  # SchemaFact


def _caller_line() -> int | None:
    frame = sys._getframe(2)  # the caller of the wrapper
    return frame.f_lineno if frame is not None else None


def _raw(args: tuple[Any, ...], kwargs: dict[str, Any]) -> tuple[object, ...]:
    return args + tuple(kwargs.values())


def _step(name: str, method: Callable[..., Any]) -> Callable[..., Any]:
    @functools.wraps(method)
    def wrapper(self: Any, *args: Any, **kwargs: Any) -> Any:
        recorder: Recorder | None = self._recorder
        if recorder is None or recorder.depth:
            return method(self, *args, **kwargs)
        line = _caller_line()
        before = self.goals
        recorder.depth += 1
        try:
            result = method(self, *args, **kwargs)
        except Exception as exc:
            recorder.depth -= 1
            error = f"{type(exc).__name__}: {exc}"
            recorder.add(name, _raw(args, kwargs), line, before, self.goals, error)
            raise
        recorder.depth -= 1
        recorder.add(name, _raw(args, kwargs), line, before, self.goals)
        return result

    return wrapper


def _rule(name: str, method: Callable[..., Any]) -> Callable[..., Any]:
    @functools.wraps(method)
    def wrapper(self: Any, *args: Any, **kwargs: Any) -> Any:
        recorder: Recorder | None = self._recorder
        if recorder is None or recorder.depth:
            return method(self, *args, **kwargs)
        line = _caller_line()
        recorder.depth += 1
        try:
            result = method(self, *args, **kwargs)
        except Exception as exc:
            recorder.depth -= 1
            goals = self.goals
            error = f"{type(exc).__name__}: {exc}"
            recorder.add(name, _raw(args, kwargs), line, goals, goals, error)
            raise
        recorder.depth -= 1
        # thm: show the declaration's name, not its substitution or sorts
        raw = (_DeclName(args[0]),) if name == "thm" and args else _raw(args, kwargs)
        recorder.remember(result, name, raw)
        return result

    return wrapper


class _DeclName:
    """A declaration given to ctx.thm, shown by its short name."""

    def __init__(self, decl: object) -> None:
        named = getattr(decl, "name", None)
        self.name = named if isinstance(named, str) else type(decl).__name__


def instrument(cls: type) -> None:
    """Wrap the tactics of ProofContext so that a recorder, when present, sees them."""
    for name in STEP_TACTICS:
        setattr(cls, name, _step(name, getattr(cls, name)))
    for name in FACT_RULES:
        setattr(cls, name, _rule(name, getattr(cls, name)))
