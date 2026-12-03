"""Proof context: goal tactics, forward rules and derivation building
(language-spec §6–7, §12.5–12.6, §13.3–13.4, §14.4, §18.6).

Tactics build a kernel derivation tree (kernel-spec §5, §13.5) whose open
positions are `_Goal` objects. Propositions and terms stay named while the
proof runs; `finish()` replaces each goal by its solution and encodes them with
de Bruijn indices relative to the variables in scope at each node.
"""

from collections.abc import Callable, Iterator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass, field
from typing import Any

from axiomweave.core.expressions import (
    PROP_TYPE,
    Eq,
    Falsehood,
    ForAll,
    Fun,
    Lam,
    PredicateSymbol,
    Prop,
    SchemaValue,
    Sort,
    SortParam,
    Term,
    TypeApp,
    VarKey,
    _binder_var,
    _fresh_name,
    as_type,
    base_sorts,
    is_higher_type,
    is_local_name,
    term_var,
    to_expr,
    to_term,
    type_json,
)
from axiomweave.errors import (
    AxwTypeError,
    BackendUnavailableError,
    DeclarationError,
    ScopeError,
    TacticError,
)

Context = tuple[tuple[str, Prop], ...]
Variables = tuple[Term, ...]
Scope = frozenset[str]  # "h:<hypothesis>" and "v:<variable>" entries


@dataclass(frozen=True)
class DeclRef:
    """What a proof may know about an earlier declaration."""

    # "axiom", "theorem", "definition", "typedef", "typedef_pred", "typedef_inj", "spec",
    # and in L5 "inductive", "ind_inj", "ind_distinct", "ind_induct", "ind_rec", "nat_rec"
    kind: str
    name: str
    hash: str
    statement: Prop
    sort_params: tuple[str, ...] = ()  # fragment L2S / L5
    ctors: tuple[int, ...] = ()  # fragment L5 constructor index(es)


Resolver = Callable[[object], DeclRef]
# Declarations a proof may refer to, in environment order, with their axioms.
Candidates = Callable[[], Sequence[tuple[object, frozenset[str]]]]


@dataclass(frozen=True)
class GoalView:
    """Read-only view of an open goal."""

    context: Context
    target: Prop
    variables: Variables = ()

    def _repr_html_(self) -> str:
        from axiomweave.display import goals_html

        return goals_html([self])

    def __str__(self) -> str:
        lines = [f"  {v.name} : {v.sort}" for v in self.variables]
        lines += [f"  {name} : {prop}" for name, prop in self.context]
        lines.append(f"  ⊢ {self.target}")
        return "\n".join(lines)


@dataclass(frozen=True)
class SchemaFact:
    """The result of `ctx.thm` for a theorem whose sort parameters are not determined
    yet (language-spec §15.6). `exact`, `apply`, `spec` and `mp` determine them from
    the goal or their arguments; other uses raise TacticError."""

    ref: DeclRef

    @property
    def statement(self) -> Prop:
        return self.ref.statement

    def __str__(self) -> str:
        return f"{self.ref.name} (sort parameters {', '.join(self.ref.sort_params)} undetermined)"


def unify_sort(p: Sort, t: Sort, params: frozenset[str], mapping: dict[str, Sort]) -> bool:
    """Match the sort `p`, whose sort parameters `params` are holes, against `t`;
    extends `mapping` (parameter -> sort)."""
    if p.name in params:
        return mapping.setdefault(p.name, t) == t
    if isinstance(p, Fun) and isinstance(t, Fun):
        return unify_sort(p.domain, t.domain, params, mapping) and unify_sort(
            p.codomain, t.codomain, params, mapping
        )
    if isinstance(p, TypeApp) and isinstance(t, TypeApp):
        return (
            p.datatype == t.datatype
            and len(p.args) == len(t.args)
            and all(unify_sort(a, b, params, mapping) for a, b in zip(p.args, t.args, strict=True))
        )
    return p == t


def unify_sorts(
    pattern: object, target: object, params: frozenset[str], mapping: dict[str, Sort]
) -> bool:
    """Structural match of a proposition or term whose sort parameters `params` are
    holes; extends `mapping` (parameter -> sort). Names and shapes must agree."""

    def sort(p: Sort, t: Sort) -> bool:
        return unify_sort(p, t, params, mapping)

    def term(p: Term, t: Term) -> bool:
        pn, tn = p._node, t._node
        if pn[0] != tn[0] or not sort(p.sort, t.sort):
            return False
        if pn[0] == "var":
            return True
        if pn[0] == "prop":
            return prop(pn[1], tn[1])
        if pn[0] == "lam":
            return sort(pn[1].sort, tn[1].sort) and term(pn[2], tn[2])
        if pn[0] == "call":
            if not term(pn[1], tn[1]):
                return False
        elif pn[0] == "papp":
            if (
                pn[1] != tn[1]
                or len(pn[3]) != len(tn[3])
                or not all(sort(a, b) for a, b in zip(pn[3], tn[3], strict=True))
            ):
                return False
        elif pn[1] != tn[1]:
            return False
        if len(pn[2]) != len(tn[2]):
            return False
        return all(term(a, b) for a, b in zip(pn[2], tn[2], strict=True))

    def prop(p: Prop, t: Prop) -> bool:
        tag = p.tag
        if tag != t.tag:
            return False
        if tag == "false":
            return True
        if tag == "atom":
            return p.name == t.name
        if tag in ("pvar", "pred"):
            if p._node[1] != t._node[1] or len(p.args) != len(t.args):
                return False
            return all(term(a, b) for a, b in zip(p.args, t.args, strict=True))
        if tag == "eq":
            return all(term(a, b) for a, b in zip(p.sides, t.sides, strict=True))
        if tag == "term":
            return term(p.term, t.term)
        if tag in ("forall", "exists"):
            return sort(p.var.sort, t.var.sort) and prop(p.body, t.body)
        return prop(p.left, t.left) and prop(p.right, t.right)

    if isinstance(pattern, Prop) and isinstance(target, Prop):
        return prop(pattern, target)
    if isinstance(pattern, Term) and isinstance(target, Term):
        return term(pattern, target)
    return False


@dataclass(frozen=True)
class Fact:
    """A proposition derived in a context; `prop` is what it proves."""

    prop: Prop
    _derivation: Any = field(repr=False, compare=False)
    _scope: Scope = field(repr=False, compare=False)


class _Goal:
    __slots__ = ("context", "solution", "target", "variables")

    def __init__(self, context: Context, target: Prop, variables: Variables = ()) -> None:
        self.context = context
        self.target = target
        self.variables = variables
        self.solution: Any = None

    @property
    def names(self) -> Scope:
        return frozenset(f"h:{name}" for name, _ in self.context) | frozenset(
            f"v:{v.name}" for v in self.variables
        )

    def with_target(self, target: Prop) -> "_Goal":
        return _Goal(self.context, target, self.variables)

    def extended(self, name: str, prop: Prop, target: Prop) -> "_Goal":
        return _Goal((*self.context, (name, prop)), target, self.variables)

    def with_var(self, var: Term, target: Prop) -> "_Goal":
        return _Goal(self.context, target, (*self.variables, var))


class _Binder:
    """A proposition under one extra bound variable (the `prop` of `ex_i`)."""

    __slots__ = ("prop", "var")

    def __init__(self, var: Term, prop: Prop) -> None:
        self.var = var
        self.prop = prop


class _Subst:
    """A schematic substitution, encoded relative to the scope where it is used."""

    __slots__ = ("values",)

    def __init__(self, values: dict[str, SchemaValue]) -> None:
        self.values = values


def _realize(node: Any, scope: Variables) -> Any:
    if isinstance(node, _Goal):
        return _realize(node.solution, scope)
    if isinstance(node, Prop | Term):
        return node.to_json(scope)
    if isinstance(node, _Binder):
        return node.prop.to_json((*scope, node.var))
    if isinstance(node, _Subst):
        encoded: dict[str, Any] = {}
        for name in sorted(node.values):
            params, body = node.values[name]
            if params:
                encoded[name] = {
                    "params": [type_json(p.sort) for p in params],
                    "body": body.to_json((*scope, *params)),
                }
            else:
                encoded[name] = body.to_json(scope)
        return encoded
    if isinstance(node, dict):
        inner = (*scope, node["_var"]) if "_var" in node else scope
        result: dict[str, Any] = {}
        for key, value in node.items():
            if key == "_var":
                continue
            result[key] = _realize(value, inner if key == "body" else scope)
        return result
    return node


def _hyp(name: str) -> dict[str, Any]:
    return {"rule": "hyp", "name": name}


class ProofContext:
    """The `ctx` argument of a proof function."""

    def __init__(
        self, statement: Prop, resolve: Resolver, candidates: Candidates | None = None
    ) -> None:
        self._root = _Goal((), statement)
        self._stack: list[list[_Goal]] = [[self._root]]
        self._resolve = resolve
        self._candidates = candidates
        self._used_names: set[str] = set()
        self._used_vars: set[str] = set()
        # variable name -> (sort name, scope where it was introduced)
        self._var_scopes: dict[str, tuple[str, Scope]] = {}
        self._counter = 0
        self._recorder: Any = None  # a trace.Recorder under Theory.check(trace=True)

    # --- state ------------------------------------------------------------------

    @property
    def goals(self) -> tuple[GoalView, ...]:
        """Open goals, the current goal first."""
        return tuple(
            GoalView(goal.context, goal.target, goal.variables)
            for goals in reversed(self._stack)
            for goal in goals
        )

    def _repr_html_(self) -> str:
        from axiomweave.display import goals_html

        return goals_html(self.goals)

    def __str__(self) -> str:
        goals = self.goals
        if not goals:
            return "no goals"
        return "\n".join(f"goal {i}/{len(goals)}\n{goal}" for i, goal in enumerate(goals, start=1))

    def finish(self) -> dict[str, Any] | None:
        """The derivation JSON if every goal is closed, otherwise None."""
        if any(self._stack):
            return None
        result: dict[str, Any] = _realize(self._root, ())
        return result

    # --- helpers ----------------------------------------------------------------

    def _current(self) -> _Goal:
        goals = self._stack[-1]
        if not goals:
            raise TacticError("no goals left")
        return goals[0]

    def _replace(self, new_goals: list[_Goal]) -> None:
        self._stack[-1][0:1] = new_goals

    def _check_names(
        self, hypotheses: Sequence[str | None], variables: Sequence[str | None]
    ) -> None:
        """Raise the errors of `_fresh` / `_fresh_var` before any state changes, so that a
        tactic that fails on a name leaves the proof as it was."""
        given = [n for n in hypotheses if n is not None]
        for name in given:
            if not is_local_name(name):
                raise TacticError(f"invalid hypothesis name {name!r}")
            if name in self._used_names:
                raise TacticError(f"hypothesis name {name!r} is already used in this proof")
        if len(set(given)) != len(given):
            raise TacticError(f"hypothesis names {given} must be different")
        for var_name in variables:
            if var_name is None:
                continue
            if not is_local_name(var_name):
                raise TacticError(f"invalid variable name {var_name!r}")
            if var_name in self._used_vars:
                raise TacticError(f"variable name {var_name!r} is already used in this proof")

    def _fresh(self, name: str | None) -> str:
        if name is None:
            while True:
                self._counter += 1
                name = f"h{self._counter}"
                if name not in self._used_names:
                    break
        elif not is_local_name(name):
            raise TacticError(f"invalid hypothesis name {name!r}")
        elif name in self._used_names:
            raise TacticError(f"hypothesis name {name!r} is already used in this proof")
        self._used_names.add(name)
        return name

    def _fresh_var(self, name: str | None, default: Term, target: Prop, goal: _Goal) -> str:
        """A new variable name: `name`, or the binder name made unique (language-spec §12.5).

        Besides names already used in this proof, the default avoids names that the
        goal uses with a different sort, since one name may not have two sorts."""
        if name is not None:
            if not is_local_name(name):
                raise TacticError(f"invalid variable name {name!r}")
            if name in self._used_vars:
                raise TacticError(f"variable name {name!r} is already used in this proof")
            chosen = name
        else:
            taken = set(self._used_vars)
            for prop in (target, *(p for _, p in goal.context)):
                taken |= {n for n, s in prop.var_sorts().items() if s != default.sort}
            base = default.name
            chosen = base if base not in taken else _fresh_name(base, taken)
        self._used_vars.add(chosen)
        return chosen

    @staticmethod
    def _fact(value: object) -> Fact:
        if isinstance(value, SchemaFact):
            raise TacticError(
                f"the sort parameters {', '.join(value.ref.sort_params)} of {value.ref.name} "
                "cannot be determined here; give sorts={...} to ctx.thm"
            )
        if not isinstance(value, Fact):
            raise AxwTypeError(f"expected a Fact, got {type(value).__name__}")
        return value

    def _settle(self, schema: SchemaFact, pattern: Prop, target: Prop) -> Fact | None:
        """Instantiate a schema so that `pattern` (part of its statement) matches `target`."""
        mapping: dict[str, Sort] = {}
        params = frozenset(schema.ref.sort_params)
        if not unify_sorts(pattern, target, params, mapping) or set(mapping) != params:
            return None
        return self._instance(schema.ref, None, mapping)

    @staticmethod
    def _prop(value: object) -> Prop:
        if not isinstance(value, Prop):
            raise AxwTypeError(f"expected a Prop, got {type(value).__name__}")
        return value

    @staticmethod
    def _term(value: object) -> Term:
        if not isinstance(value, Term):
            raise AxwTypeError(f"expected a Term, got {type(value).__name__}")
        return value

    @staticmethod
    def _value(value: object) -> Term:
        """A term of any type; a proposition is a term of type Prop (language-spec §18.6)."""
        if not isinstance(value, Term | Prop):
            raise AxwTypeError(f"expected a Term, got {type(value).__name__}")
        return to_term(value)

    @staticmethod
    def _expect(prop: Prop, tag: str, what: str) -> tuple[Prop, Prop]:
        if prop.tag != tag:
            symbol = {"and": "∧", "or": "∨", "imp": "→"}[tag]
            raise TacticError(f"{what} needs a '{symbol}' proposition, got {prop}")
        return prop.left, prop.right

    @staticmethod
    def _expect_quantifier(prop: Prop, tag: str, what: str) -> None:
        if prop.tag != tag:
            symbol = "∀" if tag == "forall" else "∃"
            raise TacticError(f"{what} needs a '{symbol}' proposition, got {prop}")

    def _in_scope(self, fact: Fact, goal: _Goal) -> None:
        if not fact._scope <= goal.names:
            missing = ", ".join(sorted(n[2:] for n in fact._scope - goal.names))
            raise ScopeError(f"fact {fact.prop} depends on names not in this goal: {missing}")

    def _scope_of(self, free: frozenset[VarKey]) -> Scope:
        """The scope a proposition or term with these free variables depends on."""
        scope: Scope = frozenset()
        for name, sort in sorted(free):
            introduced = self._var_scopes.get(name)
            if introduced is None or introduced[0] != sort:
                raise ScopeError(f"variable {name} was not introduced in this proof")
            scope = self._join_scopes(scope, introduced[1])
        return scope

    def _check_free(self, free: frozenset[VarKey], goal: _Goal, what: str) -> None:
        available = {v.key for v in goal.variables}
        missing = sorted(name for name, sort in free if (name, sort) not in available)
        if missing:
            raise ScopeError(f"{what} uses variables not in this goal: {', '.join(missing)}")

    @staticmethod
    def _join_scopes(*scopes: Scope) -> Scope:
        result: Scope = frozenset()
        for scope in scopes:
            if scope <= result:
                continue
            if result <= scope:
                result = scope
                continue
            raise ScopeError("facts come from unrelated goals and cannot be combined")
        return result

    def _join(self, *facts: Fact) -> Scope:
        return self._join_scopes(*(f._scope for f in facts))

    # --- goal tactics (language-spec §6.3, §12.5) -------------------------------

    def intro(self, name: str | None = None) -> Any:
        """Introduce the premise of `A → B` (returns a Fact) or the variable of `∀x. A`
        (returns its Term)."""
        goal = self._current()
        if goal.target.tag == "forall":
            target = goal.target
            var = term_var(self._fresh_var(name, target.var, target, goal), target.var.sort)
            sub = goal.with_var(var, target.open(var))
            solution = {"rule": "all_i", "sort": type_json(var.sort), "_var": var, "body": sub}
            goal.solution = solution
            self._var_scopes[var.name] = (var.sort.name, sub.names)
            self._replace([sub])
            return to_expr(var)
        a, b = self._expect(goal.target, "imp", "intro")
        h = self._fresh(name)
        sub = goal.extended(h, a, b)
        goal.solution = {"rule": "imp_i", "name": h, "hyp": a, "body": sub}
        self._replace([sub])
        return Fact(a, _hyp(h), sub.names)

    def split(self) -> None:
        goal = self._current()
        a, b = self._expect(goal.target, "and", "split")
        left, right = goal.with_target(a), goal.with_target(b)
        goal.solution = {"rule": "and_i", "left": left, "right": right}
        self._replace([left, right])

    def left(self) -> None:
        goal = self._current()
        a, b = self._expect(goal.target, "or", "left")
        sub = goal.with_target(a)
        goal.solution = {"rule": "or_i1", "of": sub, "right": b}
        self._replace([sub])

    def right(self) -> None:
        goal = self._current()
        a, b = self._expect(goal.target, "or", "right")
        sub = goal.with_target(b)
        goal.solution = {"rule": "or_i2", "left": a, "of": sub}
        self._replace([sub])

    def cases(self, fact: Any, names: tuple[str | None, str | None] | None = None) -> Any:
        goal = self._current()
        if isinstance(fact, Term):
            if names is not None:
                raise TacticError("cases on a datatype term does not take disjunction branch names")
            self._cases_datatype(goal, fact)
            return ()
        fact = self._fact(fact)
        self._in_scope(fact, goal)
        a, b = self._expect(fact.prop, "or", "cases")
        first, second = names if names is not None else (None, None)
        self._check_names((first, second), ())
        h1, h2 = self._fresh(first), self._fresh(second)
        left = goal.extended(h1, a, goal.target)
        right = goal.extended(h2, b, goal.target)
        goal.solution = {
            "rule": "or_e",
            "of": fact._derivation,
            "left_name": h1,
            "left": left,
            "right_name": h2,
            "right": right,
        }
        self._replace([left, right])
        return Fact(a, _hyp(h1), left.names), Fact(b, _hyp(h2), right.names)

    def _datatype_of(self, sort: Sort) -> tuple[Any, tuple[Sort, ...]] | None:
        from axiomweave.language.inductive import DataType

        if isinstance(sort, TypeApp) and isinstance(sort.datatype, DataType):
            return sort.datatype, sort.args
        if isinstance(sort, DataType) and not sort.params:
            return sort, ()
        return None

    def _induct_fact(self, datatype: Any, type_args: tuple[Sort, ...]) -> Fact:
        ref = self._resolve(datatype.induct_law)
        sorts = {p.name: ty for p, ty in zip(datatype.params, type_args, strict=True)}
        return self._instance(ref, None, sorts if sorts else None)

    def _cases_datatype(self, goal: _Goal, term: Term) -> None:
        info = self._datatype_of(term.sort)
        if info is None:
            raise TacticError(f"cases: {term} has type {term.sort}, expected a datatype")
        self._check_free(term.free_vars(), goal, "cases")
        datatype, type_args = info
        v = self._motive_var(term.sort, goal.target, term)
        body = goal.target.abstract(term, v)
        ind_fact = self._induct_fact(datatype, type_args)
        inst = self.spec(ind_fact, Lam(v, body))

        # Extract H_1, ..., H_m from inst.prop = H_1 → ... → H_m → ∀v. body
        cur = inst.prop
        hyps: list[Prop] = []
        for _ in datatype.constructors:
            assert cur.tag == "imp"
            hyps.append(cur.left)
            cur = cur.right

        subs: list[_Goal] = []
        deriv: Any = inst._derivation
        for hyp in hyps:
            # Strip leading ∀ā and recursive IH premises from H_i
            c_vars: list[Term] = []
            h_cur = hyp
            avoid = {x.name for x in goal.variables} | h_cur.var_names()
            while h_cur.tag == "forall":
                vn = h_cur.var.name
                if vn in avoid:
                    vn = _fresh_name(vn, avoid)
                avoid.add(vn)
                cv = term_var(vn, h_cur.var.sort)
                c_vars.append(cv)
                h_cur = h_cur.open(cv)
            ih_props: list[Prop] = []
            while h_cur.tag == "imp":
                ih_props.append(h_cur.left)
                h_cur = h_cur.right
            sub_target = ForAll(c_vars, h_cur) if c_vars else h_cur
            sub = goal.with_target(sub_target)
            subs.append(sub)
            # Lift proof of sub_target to proof of H_i
            branch: Any = sub
            for cv in c_vars:
                branch = {"rule": "all_e", "of": branch, "term": cv}
            used_hyps = {n for n, _ in goal.context}
            ih_names: list[str] = []
            for _ in ih_props:
                hn = _fresh_name("_ih", used_hyps)
                used_hyps.add(hn)
                ih_names.append(hn)
            for hn, ih_p in zip(reversed(ih_names), reversed(ih_props), strict=True):
                branch = {"rule": "imp_i", "name": hn, "hyp": ih_p, "body": branch}
            for cv in reversed(c_vars):
                branch = {"rule": "all_i", "sort": type_json(cv.sort), "_var": cv, "body": branch}
            deriv = {"rule": "imp_e", "fn": deriv, "arg": branch}

        goal.solution = {"rule": "all_e", "of": deriv, "term": term}
        self._replace(subs)

    def exfalso(self) -> None:
        goal = self._current()
        sub = goal.with_target(Falsehood)
        goal.solution = {"rule": "false_e", "of": sub, "goal": goal.target}
        self._replace([sub])

    def apply(self, fact: Fact) -> None:
        goal = self._current()
        if isinstance(fact, SchemaFact):
            conclusion, settled = fact.statement, None
            while conclusion.tag == "imp" and settled is None:
                conclusion = conclusion.right
                settled = self._settle(fact, conclusion, goal.target)
            if settled is None:
                raise TacticError(f"apply: {fact} does not conclude {goal.target}")
            fact = settled
        fact = self._fact(fact)
        self._in_scope(fact, goal)
        matched = self._pattern_instance(fact, goal.target)
        if matched is not None:
            fact = matched
            if fact.prop == goal.target:
                goal.solution = fact._derivation
                self._replace([])
                return
        premises: list[Prop] = []
        prop = fact.prop
        while prop.tag == "imp":
            premises.append(prop.left)
            prop = prop.right
            if prop == goal.target:
                break
        else:
            raise TacticError(f"apply: {fact.prop} does not conclude {goal.target}")
        subgoals = [goal.with_target(premise) for premise in premises]
        derivation: Any = fact._derivation
        for sub in subgoals:
            derivation = {"rule": "imp_e", "fn": derivation, "arg": sub}
        goal.solution = derivation
        self._replace(subgoals)

    def exact(self, fact: Fact) -> None:
        goal = self._current()
        if isinstance(fact, SchemaFact):
            settled = self._settle(fact, fact.statement, goal.target)
            if settled is None:
                raise TacticError(f"exact: {fact} does not match {goal.target}")
            fact = settled
        fact = self._fact(fact)
        self._in_scope(fact, goal)
        if fact.prop != goal.target:
            raise TacticError(f"exact: fact proves {fact.prop}, goal is {goal.target}")
        goal.solution = fact._derivation
        self._replace([])

    def assumption(self) -> None:
        goal = self._current()
        for name, prop in reversed(goal.context):
            if prop == goal.target:
                goal.solution = _hyp(name)
                self._replace([])
                return
        raise TacticError(f"assumption: no hypothesis proves {goal.target}")

    def have(self, prop: Prop, name: str | None = None) -> Fact:
        goal = self._current()
        a = self._prop(prop)
        self._check_free(a.free_vars(), goal, "have")
        h = self._fresh(name)
        lemma = goal.with_target(a)
        rest = goal.extended(h, a, goal.target)
        goal.solution = {
            "rule": "imp_e",
            "fn": {"rule": "imp_i", "name": h, "hyp": a, "body": rest},
            "arg": lemma,
        }
        self._replace([lemma, rest])
        return Fact(a, _hyp(h), rest.names)

    def exists(self, term: Term) -> None:
        """Prove `∃x:S. A` by giving a witness: the goal becomes A[term/x]."""
        goal = self._current()
        target = goal.target
        self._expect_quantifier(target, "exists", "exists")
        t = self._value(term)
        if t.sort != target.var.sort:
            raise TacticError(f"exists: witness {t} has sort {t.sort}, expected {target.var.sort}")
        self._check_free(t.free_vars(), goal, "exists")
        sub = goal.with_target(target.body.subst_var(target.var, t))
        goal.solution = {
            "rule": "ex_i",
            "prop": _Binder(target.var, target.body),
            "witness": t,
            "of": sub,
        }
        self._replace([sub])

    def obtain(
        self, fact: Fact, names: tuple[str | None, str | None] | None = None
    ) -> tuple[Any, Fact]:
        """Use `∃x:S. A`: add a variable y and hypothesis A[y/x] to the current goal."""
        goal = self._current()
        fact = self._fact(fact)
        self._in_scope(fact, goal)
        prop = fact.prop
        self._expect_quantifier(prop, "exists", "obtain")
        var_name, hyp_name = names if names is not None else (None, None)
        self._check_names((hyp_name,), (var_name,))
        var = term_var(self._fresh_var(var_name, prop.var, prop, goal), prop.var.sort)
        h = self._fresh(hyp_name)
        opened = prop.open(var)
        sub = goal.with_var(var, goal.target).extended(h, opened, goal.target)
        goal.solution = {
            "rule": "ex_e",
            "of": fact._derivation,
            "name": h,
            "_var": var,
            "body": sub,
        }
        self._var_scopes[var.name] = (var.sort.name, sub.names - {f"h:{h}"})
        self._replace([sub])
        return to_expr(var), Fact(opened, _hyp(h), sub.names)

    @contextmanager
    def focus(self) -> Iterator[None]:
        """Work on the current goal only; it must be closed when the block ends."""
        goal = self._current()
        depth = len(self._stack)
        self._stack[-1].pop(0)
        self._stack.append([goal])

        def restore() -> None:  # the goal comes back unsolved, as before the block
            del self._stack[depth:]
            goal.solution = None
            self._stack[-1].insert(0, goal)

        try:
            yield
        except BaseException:
            restore()
            raise
        if self._stack[-1]:
            restore()
            raise TacticError("focused goal is not closed at the end of the block")
        self._stack.pop()

    @contextmanager
    def _atomic(self) -> Iterator[None]:
        """Undo every change to the proof state if the block raises: the goal stack, the
        current goal's solution and the names used. Tactics only change the current goal
        and the goals they create, so this restores the state before the block."""
        stack = [list(frame) for frame in self._stack]
        goal = self._stack[-1][0] if self._stack[-1] else None
        solution = goal.solution if goal is not None else None
        used_names, used_vars = set(self._used_names), set(self._used_vars)
        scopes, counter = dict(self._var_scopes), self._counter
        try:
            yield
        except BaseException:
            self._stack[:] = stack
            if goal is not None:
                goal.solution = solution
            self._used_names, self._used_vars = used_names, used_vars
            self._var_scopes, self._counter = scopes, counter
            raise

    # --- forward rules (language-spec §6.4, §12.5) -------------------------------

    def mp(self, f: Fact, g: Fact) -> Fact:
        if isinstance(f, SchemaFact):
            g = self._fact(g)
            settled = None
            if f.statement.tag == "imp":
                settled = self._settle(f, f.statement.left, g.prop)
            if settled is None:
                raise TacticError(f"mp: {f} does not take {g.prop}")
            f = settled
        f, g = self._fact(f), self._fact(g)
        a, b = self._expect(f.prop, "imp", "mp")
        if g.prop != a:
            raise TacticError(f"mp: argument proves {g.prop}, expected {a}")
        derivation = {"rule": "imp_e", "fn": f._derivation, "arg": g._derivation}
        return Fact(b, derivation, self._join(f, g))

    def and_intro(self, f: Fact, g: Fact) -> Fact:
        f, g = self._fact(f), self._fact(g)
        derivation = {"rule": "and_i", "left": f._derivation, "right": g._derivation}
        return Fact(f.prop & g.prop, derivation, self._join(f, g))

    def and_left(self, f: Fact) -> Fact:
        f = self._fact(f)
        a, _ = self._expect(f.prop, "and", "and_left")
        return Fact(a, {"rule": "and_e1", "of": f._derivation}, f._scope)

    def and_right(self, f: Fact) -> Fact:
        f = self._fact(f)
        _, b = self._expect(f.prop, "and", "and_right")
        return Fact(b, {"rule": "and_e2", "of": f._derivation}, f._scope)

    def or_inl(self, f: Fact, right: Prop) -> Fact:
        f, b = self._fact(f), self._prop(right)
        scope = self._join_scopes(f._scope, self._scope_of(b.free_vars()))
        return Fact(f.prop | b, {"rule": "or_i1", "of": f._derivation, "right": b}, scope)

    def or_inr(self, left: Prop, f: Fact) -> Fact:
        a, f = self._prop(left), self._fact(f)
        scope = self._join_scopes(f._scope, self._scope_of(a.free_vars()))
        return Fact(a | f.prop, {"rule": "or_i2", "left": a, "of": f._derivation}, scope)

    def absurd(self, f: Fact, goal: Prop) -> Fact:
        f, a = self._fact(f), self._prop(goal)
        if f.prop != Falsehood:
            raise TacticError(f"absurd needs a proof of ⊥, got {f.prop}")
        scope = self._join_scopes(f._scope, self._scope_of(a.free_vars()))
        return Fact(a, {"rule": "false_e", "of": f._derivation, "goal": a}, scope)

    def spec(self, f: Fact, *terms: Term | Prop) -> Fact:
        """From `∀x₁ … xₙ. A` derive A[t₁/x₁, …, tₙ/xₙ]."""
        if isinstance(f, SchemaFact):
            mapping: dict[str, Sort] = {}
            params = frozenset(f.ref.sort_params)
            body = f.statement
            for term in terms:
                t = self._value(term)
                # only the sorts must agree: t may be any term (a constant, an application)
                if body.tag != "forall" or not unify_sort(body.var.sort, t.sort, params, mapping):
                    raise TacticError(f"spec: {t} does not fit {f}")
                body = body.body
            if set(mapping) != params:
                missing = ", ".join(sorted(params - set(mapping)))
                raise TacticError(f"spec: the terms do not determine sort parameters {missing}")
            f = self._instance(f.ref, None, mapping)
        f = self._fact(f)
        if not terms:
            raise TacticError("spec needs at least one term")
        prop, derivation, scope = f.prop, f._derivation, f._scope
        for term in terms:
            t = self._value(term)
            self._expect_quantifier(prop, "forall", "spec")
            if t.sort != prop.var.sort:
                raise TacticError(f"spec: {t} has sort {t.sort}, expected {prop.var.sort}")
            scope = self._join_scopes(scope, self._scope_of(t.free_vars()))
            prop = prop.body.subst_var(prop.var, t)
            derivation = {"rule": "all_e", "of": derivation, "term": t}
        return Fact(prop, derivation, scope)

    # --- equality (language-spec §13.3–13.4) --------------------------------------

    @staticmethod
    def _sides(prop: Prop, what: str) -> tuple[Term, Term]:
        if prop.tag != "eq":
            raise TacticError(f"{what} needs an equality, got {prop}")
        return prop.sides

    def _motive_var(self, sort: Any, *things: Prop | Term) -> Term:
        """A variable for an `eq_e` motive whose name occurs in none of `things`."""
        taken = set(self._used_vars)
        for thing in things:
            taken |= thing.var_names() if isinstance(thing, Prop) else set(thing._names or ())
        return term_var(_fresh_name("z", taken), sort)

    def _symm_derivation(self, derivation: Any, t: Term, u: Term) -> dict[str, Any]:
        """u = t from a derivation of t = u (logic-spec §13.5)."""
        z = self._motive_var(t.sort, t, u)
        return {
            "rule": "eq_e",
            "eq": derivation,
            "motive": _Binder(z, Eq(z, t)),
            "of": {"rule": "eq_refl", "term": t},
        }

    def rfl(self) -> None:
        """Close a goal `t = t`."""
        goal = self._current()
        t, u = self._sides(goal.target, "rfl")
        if t != u:
            raise TacticError(f"rfl: {t} and {u} are different terms")
        goal.solution = {"rule": "eq_refl", "term": t}
        self._replace([])

    def rewrite(self, fact: Fact, reverse: bool = False) -> None:
        """With `fact : t = u`, replace the free occurrences of t in the goal by u
        (or of u by t when `reverse` is true)."""
        goal = self._current()
        fact = self._fact(fact)
        self._in_scope(fact, goal)
        t, u = self._sides(fact.prop, "rewrite")
        source, target_term = (u, t) if reverse else (t, u)
        if not goal.target.contains(source):
            raise TacticError(f"rewrite: {source} does not occur in {goal.target}")
        z = self._motive_var(t.sort, goal.target, t, u)
        motive = goal.target.abstract(source, z)
        sub = goal.with_target(motive.subst_var(z, target_term))
        equation = fact._derivation if reverse else self._symm_derivation(fact._derivation, t, u)
        goal.solution = {"rule": "eq_e", "eq": equation, "motive": _Binder(z, motive), "of": sub}
        self._replace([sub])

    def refl(self, term: Term) -> Fact:
        """t = t."""
        t = self._value(term)
        return Fact(Eq(t, t), {"rule": "eq_refl", "term": t}, self._scope_of(t.free_vars()))

    def symm(self, f: Fact) -> Fact:
        """From t = u derive u = t."""
        f = self._fact(f)
        t, u = self._sides(f.prop, "symm")
        return Fact(Eq(u, t), self._symm_derivation(f._derivation, t, u), f._scope)

    def trans(self, f: Fact, g: Fact) -> Fact:
        """From t = u and u = v derive t = v."""
        f, g = self._fact(f), self._fact(g)
        t, u = self._sides(f.prop, "trans")
        u2, v = self._sides(g.prop, "trans")
        if u != u2:
            raise TacticError(f"trans: {f.prop} and {g.prop} do not share the middle term")
        z = self._motive_var(t.sort, t, v)
        derivation = {
            "rule": "eq_e",
            "eq": g._derivation,
            "motive": _Binder(z, Eq(t, z)),
            "of": f._derivation,
        }
        return Fact(Eq(t, v), derivation, self._join(f, g))

    def congr(self, f: Fact, context: tuple[Term, Term]) -> Fact:
        """From t = u and (x, s) derive s[t/x] = s[u/x]."""
        f = self._fact(f)
        t, u = self._sides(f.prop, "congr")
        if not (isinstance(context, tuple) and len(context) == 2):
            raise TacticError("congr expects an (x, s) pair of a variable and a term")
        x, s = context
        if isinstance(x, Prop) and x.tag == "term":  # a Prop-typed variable (L4)
            x = to_term(x)
        if isinstance(s, Prop):  # a proposition used as a term of type Prop
            s = to_term(s)
        if not (isinstance(x, Term) and x.is_var) or not isinstance(s, Term):
            raise TacticError("congr expects an (x, s) pair of a variable and a term")
        if x.sort != t.sort:
            raise TacticError(f"congr: {x} has sort {x.sort}, the equation has sort {t.sort}")
        left = s._replace({x.key: t})
        z = self._motive_var(t.sort, s, t, u, left)
        derivation = {
            "rule": "eq_e",
            "eq": f._derivation,
            "motive": _Binder(z, Eq(left, s._replace({x.key: z}))),
            "of": {"rule": "eq_refl", "term": left},
        }
        free = frozenset(k for k in s.free_vars() if k != x.key)
        scope = self._join_scopes(f._scope, self._scope_of(free))
        return Fact(Eq(left, s._replace({x.key: u})), derivation, scope)

    def subst(self, f: Fact, g: Fact, motive: tuple[Term, Prop] | None = None) -> Fact:
        """From t = u and g, replace t by u: in every free occurrence, or where the
        variable of `motive = (x, A)` stands (then g must prove A[t/x])."""
        f, g = self._fact(f), self._fact(g)
        t, u = self._sides(f.prop, "subst")
        if motive is None:
            if not g.prop.contains(t):
                raise TacticError(f"subst: {t} does not occur in {g.prop}")
            var = self._motive_var(t.sort, g.prop, t, u)
            body = g.prop.abstract(t, var)
        else:
            if not (isinstance(motive, tuple) and len(motive) == 2):
                raise TacticError("subst motive must be an (x, A) pair")
            var, body = motive
            if isinstance(var, Prop) and var.tag == "term":  # a Prop-typed variable (L4)
                var = to_term(var)
            if not (isinstance(var, Term) and var.is_var) or not isinstance(body, Prop):
                raise TacticError("subst motive must be an (x, A) pair")
            if var.sort != t.sort:
                raise TacticError(f"subst: {var} has sort {var.sort}, expected {t.sort}")
            if g.prop != body.subst_var(var, t):
                raise TacticError(f"subst: {g.prop} is not the motive at {t}")
        derivation = {
            "rule": "eq_e",
            "eq": f._derivation,
            "motive": _Binder(var, body),
            "of": g._derivation,
        }
        free = frozenset(k for k in body.free_vars() if k != var.key)
        scope = self._join_scopes(self._join(f, g), self._scope_of(free))
        return Fact(body.subst_var(var, u), derivation, scope)

    # --- natural numbers and inductive datatypes (language-spec §14.4, logic-spec §20) --

    def induction(self) -> None:
        """Split `∀n:Nat. A` using `arith.induction`, or `∀x:D τ̄. A` for an inductive
        datatype `D` using `ind_induct` (I3)."""
        goal = self._current()
        target = goal.target
        self._expect_quantifier(target, "forall", "induction")
        sort = target.var.sort
        if sort.name == "arith.Nat":
            # Look the axiom up by its canonical name, so that any loaded copy of the
            # `arith` library in this theory's environment is used.
            motive = Prop.symbol("P", sort)
            schema = self._instance(
                self._resolve("arith.induction"), {motive: ((target.var,), target.body)}
            )
            self.apply(schema)
            return
        info = self._datatype_of(sort)
        if info is None:
            raise TacticError(f"induction needs a goal ∀x:Nat or ∀x:DataType, got {target}")
        datatype, type_args = info
        ind_fact = self._induct_fact(datatype, type_args)
        inst = self.spec(ind_fact, Lam(target.var, target.body))
        if not datatype.constructors:
            self.exact(inst)
        else:
            self.apply(inst)

    # --- extensionality (language-spec §18.6) --------------------------------------------

    def _hol(self, name: str) -> Any:
        try:
            return self._resolve(name)
        except DeclarationError as exc:
            raise TacticError(f"{exc}; it is in axiomweave.lib.hol") from None

    def funext(self, name: str | None = None) -> Any:
        """Turn a goal f = g between functions into ∀x. f(x) = g(x) with `hol.funext`, then
        introduce x (named `name`) and return it."""
        goal = self._current()
        f, g = self._sides(goal.target, "funext")
        if not isinstance(f.sort, Fun):
            raise TacticError(f"funext needs an equality of functions, got {goal.target}")
        self._check_names((), (name,))
        sorts = {"A": f.sort.domain, "B": f.sort.codomain}
        fact = self._instance(self._hol("hol.funext"), None, sorts)
        self.apply(self.spec(fact, f, g))
        return self.intro(name)

    def propext(self) -> None:
        """Split a goal A = B between propositions into A → B and B → A with
        `hol.propext`."""
        goal = self._current()
        a, b = self._sides(goal.target, "propext")
        if a.sort != PROP_TYPE:
            raise TacticError(f"propext needs an equality of propositions, got {goal.target}")
        fact = self._instance(self._hol("hol.propext"), None)
        self.apply(self.spec(fact, a, b))

    # --- type definitions (language-spec §19.1) -------------------------------------------

    def lift(self, typedef: object, function: object) -> Fact:
        """T4 of `typedef` instantiated with F = `function` of type σ1 → … → σk → over:
        (∀s̄. P (F s̄)) → ∃g. ∀s̄. rep (g s̄) = F s̄."""
        from axiomweave.language.typedef import TypeDef

        if not isinstance(typedef, TypeDef):
            raise AxwTypeError(f"lift expects a TypeDef, got {typedef!r}")
        f = self._value(function)
        sigmas: list[Sort] = []
        sort = f.sort
        while sort != typedef.over:
            if not isinstance(sort, Fun):
                raise TacticError(f"lift: {f} : {f.sort} is not a function into {typedef.over}")
            sigmas.append(sort.domain)
            sort = sort.codomain
        for sigma in sigmas:  # (D11) logic-spec §19.3
            if any(isinstance(b, SortParam) for b in base_sorts(sigma)):
                raise TacticError(f"lift: the argument type {sigma} may not use sort parameters")
        ref = self._resolve(typedef)
        derivation = {
            "rule": "typedef_lift",
            "name": ref.name,
            "hash": ref.hash,
            "args": [type_json(sigma) for sigma in sigmas],
        }
        return self.spec(Fact(typedef.lift_law(sigmas), derivation, frozenset()), f)

    # --- higher-order pattern matching (language-spec §18.6) ---------------------------

    def _pattern_instance(self, fact: Fact, target: Prop) -> Fact | None:
        """Instantiate the leading ∀ binders of `fact` by matching one of its conclusions
        against `target`, if a binder has a function type or type Prop. Returns None when
        the fact has no such binder."""
        body = fact.prop
        metas: list[Term] = []
        while body.tag == "forall":
            metas.append(body.var)
            body = body.body
        if not any(is_higher_type(m.sort) for m in metas):
            return None
        keys = {m.key for m in metas}
        conclusions = [body]
        while conclusions[-1].tag == "imp":
            conclusions.append(conclusions[-1].right)
        for premises, conclusion in enumerate(conclusions):
            solution: dict[VarKey, Term] = {}
            if not _match_prop(conclusion, target, keys, {}, solution):
                continue
            if set(solution) != keys:
                continue
            instance = self.spec(fact, *(solution[m.key] for m in metas))
            rest = instance.prop
            for _ in range(premises):
                rest = rest.right
            if rest == target:
                return instance
        raise TacticError(
            f"apply: no higher-order pattern instance of {fact.prop} concludes {target}; "
            "instantiate it with ctx.spec"
        )

    # --- propositional automation (ai-spec §3.2) -----------------------------------------

    def auto(
        self,
        using: Sequence[Fact] = (),
        limit: int | None = None,
        depth: int | None = None,
        first_order: bool = True,
    ) -> None:
        """Close the current goal from the context hypotheses and `using` by
        intuitionistic reasoning: complete for propositional goals (ai-spec §3), and
        with quantifier and equality rules bounded by `depth` (ai-spec §6)."""
        from axiomweave.ai.propositional import DEFAULT_DEPTH, DEFAULT_LIMIT, auto

        limit = DEFAULT_LIMIT if limit is None else limit
        depth = DEFAULT_DEPTH if depth is None else depth
        if type(limit) is not int or limit <= 0:
            raise AxwTypeError(f"auto: limit must be a positive int, got {limit!r}")
        if type(depth) is not int or depth < 0:
            raise AxwTypeError(f"auto: depth must be a non-negative int, got {depth!r}")
        if type(first_order) is not bool:
            raise AxwTypeError(f"auto: first_order must be a bool, got {first_order!r}")
        goal = self._current()
        facts: dict[Prop, Fact] = {}
        for name, prop in goal.context:
            facts.setdefault(prop, Fact(prop, _hyp(name), goal.names))
        for item in using:
            fact = self._fact(item)
            self._in_scope(fact, goal)
            facts.setdefault(fact.prop, fact)
        auto(self, facts, limit, depth, first_order)

    # --- proof search loop (ai-spec §7.2) ------------------------------------------------

    def prove(
        self,
        lemmas: Sequence[object] | None = None,
        induction_depth: int | None = None,
        max_plans: int | None = None,
        timeout: float | None = None,
        trace: list[dict[str, Any]] | None = None,
        refute: bool = True,
    ) -> Any:
        """Find a plan of intro, induction, auto and ring that closes the current goal,
        trying each plan in a trial context first; return the plan used. `timeout` (seconds),
        `trace` and `refute` are described in ai-spec §8.3–8.5."""
        from axiomweave.ai.prove import DEFAULT_INDUCTION_DEPTH, DEFAULT_MAX_PLANS, prove

        depth = DEFAULT_INDUCTION_DEPTH if induction_depth is None else induction_depth
        plans = DEFAULT_MAX_PLANS if max_plans is None else max_plans
        if type(depth) is not int or depth < 0:
            raise AxwTypeError(f"prove: induction_depth must be a non-negative int, got {depth!r}")
        if type(plans) is not int or plans <= 0:
            raise AxwTypeError(f"prove: max_plans must be a positive int, got {plans!r}")
        if timeout is not None and (
            isinstance(timeout, bool) or not isinstance(timeout, int | float) or timeout <= 0
        ):
            raise AxwTypeError(f"prove: timeout must be a positive number, got {timeout!r}")
        if trace is not None and not isinstance(trace, list):
            raise AxwTypeError(f"prove: trace must be a list, got {type(trace).__name__}")
        if type(refute) is not bool:
            raise AxwTypeError(f"prove: refute must be a bool, got {refute!r}")
        self._current()
        return prove(self, lemmas, depth, plans, timeout, trace, refute)

    # --- theorem search (ai-spec §4.4) -------------------------------------------------

    def search(self, limit: int | None = None) -> tuple[Any, ...]:
        """Theorems and axioms of the environment whose conclusion fits the current goal,
        best first. The proof state is not changed."""
        from axiomweave.ai.search import DEFAULT_LIMIT, search

        if limit is None:
            limit = DEFAULT_LIMIT
        if type(limit) is not int or limit <= 0:
            raise AxwTypeError(f"search: limit must be a positive int, got {limit!r}")
        self._current()
        candidates = self._candidates() if self._candidates is not None else ()
        return search(self, candidates, limit)

    # --- semiring identities (interop-spec §5.3) ----------------------------------------

    def ring(self, using: Fact | None = None) -> None:
        """Close a goal `t = u` that is a polynomial identity over Nat, or a commutative ring
        identity over a number sort that registered a ring prover (Int, Rat, Real;
        language-spec §23), or, with `using`, in the commutative (semi)ring that the fact
        `using` states (language-spec §24.6)."""
        goal = self._current()
        t, u = self._sides(goal.target, "ring")
        self.exact(self._ring(t, u, using))

    def ring_eq(self, t: Term, u: Term, using: Fact | None = None) -> Fact:
        """t = u for a polynomial identity over Nat or a ring identity of a number sort, or
        of the structure that the fact `using` states."""
        t, u = self._term(t), self._term(u)
        self._check_free(t.free_vars() | u.free_vars(), self._current(), "ring_eq")
        return self._ring(t, u, using)

    def _ring(self, t: Term, u: Term, using: Fact | None = None) -> Fact:
        from axiomweave.backends.symbolic import check_identity
        from axiomweave.language.ring import NAT, prove_equal

        if using is not None:
            # the general prover lives with the structures (axiomweave.lib.algebra)
            from axiomweave.lib.algebra.tactic import structure_ring

            fact = self._fact(using)
            self._in_scope(fact, self._current())
            if t.sort != u.sort:
                raise TacticError(f"ring: the sides have sorts {t.sort} and {u.sort}")
            return structure_ring(self, fact, t.sort).ring_eq(t, u)
        if t.sort.name != NAT or u.sort.name != NAT:
            return self._number_ring(t, u)
        check = check_identity(t, u)
        if not check.identity:
            raise TacticError(f"ring: not a polynomial identity: lhs - rhs = {check.difference}")
        return prove_equal(self, t, u)

    def linarith(self, using: Sequence[Fact] = ()) -> None:
        """Close a goal a < b, a ≤ b, a = b or ⊥ of a number sort (Int, Rat, Real) that
        follows linearly from the comparisons among the hypotheses and `using`
        (language-spec §23.4)."""
        from axiomweave.language.linarith import linarith

        with self._atomic():  # a failed search leaves the goal as it was
            linarith(self, using)

    def _number_ring(self, t: Term, u: Term) -> Fact:
        """ring over a registered number sort: an optional SymPy pre-check, then the
        library's prover, whose proof the kernel checks (language-spec §23)."""
        from axiomweave.backends.symbolic import check_view
        from axiomweave.language.notation import system_of

        if t.sort != u.sort:
            raise TacticError(f"ring: the sides have sorts {t.sort} and {u.sort}")
        system = system_of(t.sort)
        if system is None or system.ring is None:
            raise TacticError(
                f"ring works on terms of sort Nat or of a number sort with a ring prover "
                f"(Int, Rat, Real), got sort {t.sort}"
            )
        if system.view is not None:
            try:
                check = check_view(t, u, system.view)
            except BackendUnavailableError:
                check = None  # no SymPy: the prover alone decides
            if check is not None and not check.identity:
                raise TacticError(f"ring: not a ring identity: lhs - rhs = {check.difference}")
        try:
            return system.ring(self, t, u)
        except TacticError as exc:
            raise TacticError(
                f"ring: could not rebuild the identity in {system.library}: {exc}"
            ) from exc

    # --- computation on closed natural numbers (language-spec §14.9) --------------------

    def eval_num(self, term: Term) -> Fact:
        """t = n̲ for a closed term t of value n."""
        from axiomweave.language.numeric import Numeric

        t = self._term(term)
        numeric = Numeric(self, "eval_num")
        if numeric.value(t) is None:
            raise TacticError(f"eval_num: {t} is not a closed natural-number term")
        numeric.require()
        return numeric.eval(t)

    def norm_num(self) -> None:
        """Close a true goal t = u or t ≠ u between closed natural-number terms."""
        from axiomweave.language.numeric import Numeric

        goal = self._current()
        target = goal.target
        negated = target.tag == "imp" and target.right == Falsehood and target.left.tag == "eq"
        equation = target.left if negated else target
        if equation.tag != "eq":
            raise TacticError(f"norm_num needs a goal t = u or t ≠ u, got {target}")
        numeric = Numeric(self, "norm_num")
        values = [numeric.value(side) for side in equation.sides]
        if None in values:
            raise TacticError(f"norm_num: {equation} is not between closed natural-number terms")
        if (values[0] == values[1]) == negated:
            raise TacticError(f"norm_num: {target} is false")
        numeric.require()
        if negated:
            h = self.intro()
            self.exact(numeric.refute_eq(h))
        else:
            self.exact(numeric.prove_eq(*equation.sides))

    def decide(self) -> None:
        """Close the goal if it is a true closed proposition of the decidable fragment, or
        else refute a hypothesis that is a false one (language-spec §14.9)."""
        from axiomweave.language.numeric import Numeric

        goal = self._current()
        numeric = Numeric(self, "decide")
        value = numeric.decidable(goal.target)
        if value:
            numeric.require()
            numeric.prove_goal()
            return
        for name, prop in reversed(goal.context):
            if numeric.decidable(prop) is False:
                numeric.require()
                numeric.refute_goal(Fact(prop, _hyp(name), goal.names))
                return
        reason = "is false" if value is False else "is not a decidable closed proposition"
        raise TacticError(f"decide: {goal.target} {reason}, and no hypothesis is decidably false")

    def interval_cases(self, fact: Fact) -> int:
        """Split the goal by the values of x from `fact : le(x, t)` or `lt(x, t)` with t
        closed; return the number of new goals (language-spec §14.9)."""
        from axiomweave.language.numeric import Numeric

        goal = self._current()
        fact = self._fact(fact)
        self._in_scope(fact, goal)
        numeric = Numeric(self, "interval_cases")
        numeric.require(order=True)
        return numeric.interval_cases(fact)

    # --- counterexample search (interop-spec §4.2) -------------------------------------

    def counterexample(self, using: Sequence[object] = (), timeout_ms: int = 5000) -> Any:
        """Search a classical model where the current goal's hypotheses and `using`
        hold and its target fails. Advisory only: goals and derivations are unchanged."""
        from axiomweave.backends.smt import counterexample

        goal = self._current()
        premises: list[Prop] = []
        for item in using:
            if isinstance(item, Fact):
                self._in_scope(item, goal)
                premises.append(item.prop)
            else:
                prop = self._prop(item)
                self._check_free(prop.free_vars(), goal, "counterexample premise")
                premises.append(prop)
        view = GoalView(goal.context, goal.target, goal.variables)
        return counterexample(view, premises, timeout_ms)

    def thm(
        self,
        decl: object,
        subst: Mapping[object, object] | None = None,
        sorts: Mapping[Any, Any] | None = None,
    ) -> Fact:
        if isinstance(decl, str):
            raise AxwTypeError(f"thm expects a Theorem or Axiom handle, got {decl!r}")
        ref = self._resolve(decl)
        if ref.sort_params and sorts is None:  # infer the sort arguments (§15.6)
            inferred = self._sorts_from_subst(ref, subst)
            if set(inferred) == set(ref.sort_params):
                return self._instance(ref, subst, inferred)
            if subst:
                missing = ", ".join(p for p in ref.sort_params if p not in inferred)
                raise TacticError(
                    f"thm: the substitution does not determine sort parameters {missing} "
                    f"of {ref.name}; give sorts={{...}}"
                )
            return SchemaFact(ref)  # type: ignore[return-value]
        return self._instance(ref, subst, sorts)

    def _sorts_from_subst(
        self, ref: DeclRef, subst: Mapping[object, object] | None
    ) -> dict[str, Sort]:
        """Sort arguments determined by the argument sorts of predicate-variable keys."""
        signature = ref.statement.signature()
        mapping: dict[str, Sort] = {}
        params = set(ref.sort_params)

        def bind(expected: Sort, given: Sort) -> None:  # also inside function types
            if expected.name in params:
                if mapping.setdefault(expected.name, given) != given:
                    raise TacticError(f"thm: conflicting sorts for parameter {expected.name}")
            elif isinstance(expected, Fun) and isinstance(given, Fun):
                bind(expected.domain, given.domain)
                bind(expected.codomain, given.codomain)
            elif (
                isinstance(expected, TypeApp)
                and isinstance(given, TypeApp)
                and expected.datatype == given.datatype
                and len(expected.args) == len(given.args)
            ):
                for a, b in zip(expected.args, given.args, strict=True):
                    bind(a, b)

        for key in subst or {}:
            name, arg_sorts = self._subst_key(key)
            for expected, given in zip(signature.get(name, ()), arg_sorts, strict=False):
                bind(expected, given)
        return mapping

    def _sort_args(self, ref: DeclRef, sorts: Mapping[Any, Any] | None) -> dict[str, Sort]:
        """Check `sorts` against the sort parameters of `ref` (language-spec §15.3)."""
        given: dict[str, Sort] = {}
        for key, value in (sorts or {}).items():
            name = key.name if isinstance(key, SortParam) else key
            if not isinstance(name, str) or not (isinstance(value, Sort) or value is Prop):
                raise TacticError("sorts maps sort parameters to sorts")
            given[name] = as_type(value)
        if set(given) != set(ref.sort_params):
            expected = ", ".join(ref.sort_params) or "none"
            raise TacticError(f"{ref.name} takes sort parameters: {expected}; got {sorted(given)}")
        own = set(self._root.target.sort_params())
        for value in given.values():
            for base in base_sorts(value):  # also inside function types such as A → Nat
                if isinstance(base, SortParam) and base not in own:
                    raise TacticError(f"sort parameter {base} is not a parameter of this theorem")
        return given

    def _instance(
        self,
        ref: DeclRef,
        subst: Mapping[object, object] | None,
        sorts: Mapping[Any, Any] | None = None,
    ) -> Fact:
        if ref.kind == "typedef":  # the handle itself is no statement (P1-10)
            short = ref.name.rsplit(".", 1)[-1]
            raise TacticError(
                f"thm: {ref.name} is a type definition, not a statement; use "
                f"ctx.thm({short}.pred_law) or ctx.thm({short}.inj_law) (language-spec §19)"
            )
        if ref.kind == "inductive":
            short = ref.name.rsplit(".", 1)[-1]
            raise TacticError(
                f"thm: {ref.name} is an inductive datatype, not a statement; use "
                f"ctx.induction() or ctx.thm({short}.induct_law / .inj_law / .distinct_law / .rec_law)"
            )
        if ref.kind in ("typedef_pred", "typedef_inj", "spec"):  # language-spec §19
            if subst or sorts:
                raise TacticError(f"the law of {ref.name} takes no substitution or sorts")
            reference: dict[str, Any] = {"rule": ref.kind, "name": ref.name, "hash": ref.hash}
            return Fact(ref.statement, reference, frozenset())
        if ref.kind == "definition":  # no schematic variables (language-spec §17.2, L5)
            if subst:
                raise TacticError(f"{ref.name} is a definition and takes no substitution")
            sort_args = self._sort_args(ref, sorts)
            statement = ref.statement.rename_sorts(sort_args) if sort_args else ref.statement
            reference = {"rule": "def", "name": ref.name, "hash": ref.hash}
            if sort_args:
                reference["types"] = [type_json(sort_args[p]) for p in ref.sort_params]
            return Fact(statement, reference, frozenset())
        if ref.kind in ("ind_inj", "ind_distinct", "ind_induct", "ind_rec"):
            if subst:
                raise TacticError(f"the law of {ref.name} takes no substitution")
            sort_args = self._sort_args(ref, sorts)
            statement = ref.statement.rename_sorts(sort_args) if sort_args else ref.statement
            types = [type_json(sort_args[p]) for p in ref.sort_params]
            reference = {"rule": ref.kind, "name": ref.name, "hash": ref.hash, "types": types}
            if ref.kind in ("ind_inj", "ind_rec"):
                reference["ctor"] = ref.ctors[0]
            elif ref.kind == "ind_distinct":
                reference["ctors"] = list(ref.ctors)
            return Fact(statement, reference, frozenset())
        if ref.kind == "nat_rec":
            if subst:
                raise TacticError("nat_rec takes no substitution")
            sort_args = self._sort_args(ref, sorts)
            statement = ref.statement.rename_sorts(sort_args)
            types = [type_json(sort_args[p]) for p in ref.sort_params]
            reference = {"rule": "nat_rec", "ctor": ref.ctors[0], "types": types}
            return Fact(statement, reference, frozenset())
        sort_args = self._sort_args(ref, sorts)
        statement = ref.statement.rename_sorts(sort_args)
        signature = statement.signature()
        values: dict[str, SchemaValue] = {}
        scope: Scope = frozenset()
        for key, value in (subst or {}).items():
            name, arg_sorts = self._subst_key(key)
            if name not in signature:
                raise TacticError(f"{name} does not occur in {ref.name}")
            if signature[name] != arg_sorts:
                raise TacticError(f"{name} has a different arity in {ref.name}")
            params, body = self._subst_value(name, arg_sorts, value)
            param_keys = {p.key for p in params}
            free = frozenset(k for k in body.free_vars() if k not in param_keys)
            scope = self._join_scopes(scope, self._scope_of(free))
            values[name] = (params, body)
        derivation: dict[str, Any] = {
            "rule": "thm" if ref.kind == "theorem" else "ax",
            "name": ref.name,
            "hash": ref.hash,
            "subst": _Subst(values),
        }
        if sort_args:
            derivation["sorts"] = {key: type_json(value) for key, value in sort_args.items()}
        return Fact(statement.instantiate(values), derivation, scope)

    @staticmethod
    def _subst_key(key: object) -> tuple[str, tuple[Any, ...]]:
        if isinstance(key, Prop) and key.is_atom:
            return key.name, ()
        if isinstance(key, PredicateSymbol):
            return key.name, key.sorts
        raise TacticError(f"substitution keys must be atoms or predicate symbols, got {key!r}")

    def _subst_value(self, name: str, sorts: tuple[Any, ...], value: object) -> SchemaValue:
        if not sorts:
            return (), self._prop(value)
        if not (isinstance(value, tuple) and len(value) == 2):
            raise TacticError(f"the value for {name} must be a (variables, Prop) pair")
        params_obj, body = value
        given = tuple(params_obj) if isinstance(params_obj, Sequence) else (params_obj,)
        try:
            params = tuple(_binder_var(p, "substitution") for p in given)
        except AxwTypeError:
            params = ()
        if len(params) != len(sorts) or any(
            p.sort != s for p, s in zip(params, sorts, strict=False)
        ):
            raise TacticError(f"the variables for {name} must have sorts {list(map(str, sorts))}")
        if len({p.name for p in params}) != len(params):
            raise TacticError(f"the variables for {name} must have distinct names")
        if isinstance(body, Term) and body.sort == PROP_TYPE:
            body = to_expr(body)
        return params, self._prop(body)


# --- higher-order pattern matching (language-spec §18.6) ---------------------------------

Bound = dict[VarKey, Term]  # pattern binder -> target binder


def _match_prop(
    p: Prop, t: Prop, metas: set[VarKey], bound: Bound, solution: dict[VarKey, Term]
) -> bool:
    """Match pattern `p` against `t`; metavariables in pattern position are solved, others
    are left for the final comparison."""
    if p.tag == "term" and _meta_head(p.term, metas) is not None:
        return _match_term(p.term, to_term(t), metas, bound, solution)
    if p.tag != t.tag:
        return False
    tag = p.tag
    if tag == "false":
        return True
    if tag == "atom":
        return p.name == t.name
    if tag in ("and", "or", "imp"):
        return _match_prop(p.left, t.left, metas, bound, solution) and _match_prop(
            p.right, t.right, metas, bound, solution
        )
    if tag in ("forall", "exists"):
        if p.var.sort != t.var.sort:
            return False
        inner = {**bound, p.var.key: t.var}
        return _match_prop(p.body, t.body, metas, inner, solution)
    if tag in ("pvar", "pred") and p._node[1] != t._node[1]:
        return False
    pairs = list(zip(p.terms(), t.terms(), strict=False))
    if len(p.terms()) != len(t.terms()):
        return False
    return all(_match_term(a, b, metas, bound, solution) for a, b in pairs)


def _meta_head(term: Term, metas: set[VarKey]) -> Term | None:
    head = term._node[1] if term.tag == "call" else term
    return head if head.is_var and head.key in metas else None


def _match_term(
    p: Term, t: Term, metas: set[VarKey], bound: Bound, solution: dict[VarKey, Term]
) -> bool:
    head = _meta_head(p, metas)
    if head is not None:
        args = p._node[2] if p.tag == "call" else ()
        keys = [a.key if a.is_var else None for a in args]
        if any(k is None or k not in bound for k in keys) or len(set(keys)) != len(keys):
            return True  # not a pattern: checked when the instance is compared
        params = [bound[k] for k in keys if k is not None]
        value = Lam(params, t) if params else t
        targets = {v.key for v in bound.values()}
        if value.free_vars() & targets or value.sort != head.sort:
            return False
        previous = solution.setdefault(head.key, value)
        return previous == value
    if p.tag != t.tag:
        return False
    tag = p.tag
    if tag == "var":
        if p.key in bound:
            return t.is_var and t.key == bound[p.key].key
        return t == p
    if tag == "prop":
        return _match_prop(p._node[1], t._node[1], metas, bound, solution)
    if tag == "lam":
        pv, tv = p._node[1], t._node[1]
        if pv.sort != tv.sort:
            return False
        return _match_term(p._node[2], t._node[2], metas, {**bound, pv.key: tv}, solution)
    if tag == "app" and p._node[1] != t._node[1]:
        return False
    if tag == "papp" and (p._node[1] != t._node[1] or p._node[3] != t._node[3]):
        return False
    pc, tc = p.children(), t.children()
    if len(pc) != len(tc):
        return False
    return all(_match_term(a, b, metas, bound, solution) for a, b in zip(pc, tc, strict=True))


# Recording for Theory.check(trace=True) (tooling-spec §5.5).
from axiomweave.language.trace import instrument

instrument(ProofContext)
