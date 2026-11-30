"""Type checking and conclusion recomputation (kernel-spec §8.4, §13.7–13.8, §14, §18;
logic-spec §8, §12–13, §17).

Individual variables are de Bruijn indices. `delta` is the tuple of sorts of
the variables in scope; index i refers to delta[-1 - i]. A hypothesis records
the depth len(delta) at which it was introduced and is shifted on lookup.
"""

from dataclasses import dataclass, field
from typing import NoReturn

from axiomweave.kernel.axioms import STANDARD_AXIOMS
from axiomweave.kernel.certificate import PROP_RESULT, Node, Prop, PropTable
from axiomweave.kernel.errors import (
    E_DEFINITION,
    E_HASH_MISMATCH,
    E_HYP_NOT_FRESH,
    E_HYP_UNKNOWN,
    E_RULE_MISMATCH,
    E_SUBST_DOMAIN,
    E_TYPE,
    E_UNKNOWN_DECL,
    KernelError,
)


@dataclass(frozen=True)
class Accepted:
    """An accepted declaration in the environment E."""

    kind: str  # "axiom", "theorem", "sort", "const" or "definition"
    hash: str
    statement: Prop | None = None
    axioms: frozenset[str] = frozenset()
    # Argument sorts of each schematic variable of the statement (() for atoms).
    signature: dict[str, tuple[str, ...]] = field(default_factory=dict)
    args: tuple[str, ...] = ()  # const and definition argument sorts
    result: str = ""  # const and definition result sort, or PROP_RESULT
    sort_params: tuple[str, ...] = ()  # sort parameters of an L2S axiom or theorem


Environment = dict[str, Accepted]
Delta = tuple[str, ...]
Context = dict[str, tuple[Prop, int]]  # hypothesis name -> (proposition, depth)
Result = tuple[Prop, frozenset[str]]  # conclusion, axiom dependencies


def _fail(code: str, path: str, message: str) -> NoReturn:
    raise KernelError(code, path, message)


# --- type checking (kernel-spec §13.7) -----------------------------------------


def _sort_decl(env: Environment, name: str, path: str) -> None:
    decl = env.get(name)
    if decl is None or decl.kind != "sort":
        _fail(E_UNKNOWN_DECL, path, f"no accepted sort named {name!r} before this point")


def _const(env: Environment, name: str, path: str) -> Accepted:
    decl = env.get(name)
    if decl is None or decl.kind not in ("const", "definition"):  # a definition is a constant
        _fail(E_UNKNOWN_DECL, path, f"no accepted constant named {name!r} before this point")
    return decl


def _check_args(
    env: Environment,
    table: PropTable,
    args: tuple[Prop, ...],
    expected: tuple[str, ...],
    delta: Delta,
    path: str,
    name: str,
) -> None:
    if len(args) != len(expected):
        _fail(E_TYPE, path, f"{name!r} takes {len(expected)} arguments, got {len(args)}")
    for i, (arg, sort) in enumerate(zip(args, expected, strict=True)):
        actual = sort_of(env, table, arg, delta, path)
        if actual != sort:
            _fail(E_TYPE, path, f"argument {i} of {name!r} has sort {actual!r}, expected {sort!r}")


def sort_of(env: Environment, table: PropTable, term: Prop, delta: Delta, path: str) -> str:
    """The sort of an individual term in variable context delta."""
    node = table.nodes[term]
    if node[0] == "var":
        index = node[1]
        if index >= len(delta):
            _fail(E_TYPE, path, f"variable index {index} is not bound ({len(delta)} in scope)")
        return delta[-1 - index]
    if node[0] == "app":
        decl = _const(env, node[1], path)
        if decl.result == PROP_RESULT:
            _fail(E_TYPE, path, f"predicate {node[1]!r} is used as a term")
        _check_args(env, table, node[2], decl.args, delta, path, node[1])
        return decl.result
    _fail(E_TYPE, path, f"expected a term, got {table.show(term)}")


def check_prop(
    env: Environment,
    table: PropTable,
    prop: Prop,
    delta: Delta,
    path: str,
    signature: dict[str, tuple[str, ...]] | None = None,
    params: frozenset[str] = frozenset(),
) -> None:
    """Check that prop is well formed in delta. With `signature`, also record the
    argument sorts of each schematic variable and require them to be unique."""

    def record(name: str, sorts: tuple[str, ...]) -> None:
        if signature is None:
            return
        previous = signature.setdefault(name, sorts)
        if previous != sorts:
            _fail(
                E_TYPE,
                path,
                f"schematic variable {name!r} is used with argument sorts {list(previous)} "
                f"and {list(sorts)}",
            )

    def go(p: Prop, d: Delta) -> None:
        node = table.nodes[p]
        tag = node[0]
        if tag == "atom":
            record(node[1], ())
        elif tag == "pvar":
            record(node[1], tuple(sort_of(env, table, a, d, path) for a in node[2]))
        elif tag == "pred":
            decl = _const(env, node[1], path)
            if decl.result != PROP_RESULT:
                _fail(E_TYPE, path, f"function {node[1]!r} is used as a predicate")
            _check_args(env, table, node[2], decl.args, d, path, node[1])
        elif tag in ("and", "or", "imp"):
            go(node[1], d)
            go(node[2], d)
        elif tag in ("forall", "exists"):
            if node[1] not in params:
                _sort_decl(env, node[1], path)
            go(node[2], (*d, node[1]))
        elif tag == "eq":
            left = sort_of(env, table, node[1], d, path)
            right = sort_of(env, table, node[2], d, path)
            if left != right:
                _fail(E_TYPE, path, f"equality between sorts {left!r} and {right!r}")
        elif tag != "false":
            _fail(E_TYPE, path, f"expected a proposition, got {table.show(p)}")

    go(prop, delta)


def check_statement(
    env: Environment,
    table: PropTable,
    prop: Prop,
    path: str,
    params: frozenset[str] = frozenset(),
) -> dict[str, tuple[str, ...]]:
    """A declared statement must be closed with unique schematic variable names; it may
    use the declaration's sort parameters as sorts (kernel-spec §16)."""
    signature: dict[str, tuple[str, ...]] = {}
    check_prop(env, table, prop, (), path, signature, params)
    return signature


# --- definitions (kernel-spec §18.3) ---------------------------------------------

_NAT = "arith.Nat"


def check_definition(
    env: Environment,
    table: PropTable,
    name: str,
    args: tuple[str, ...],
    statement: Prop,
    path: str,
) -> frozenset[str]:
    """The shape checks of kernel-spec §18.3 (step 3 and 4) for a definition whose
    statement is already well formed; returns the axioms a reference depends on."""
    nodes = table.nodes
    k = len(args)

    def fail(message: str) -> NoReturn:
        _fail(E_DEFINITION, path, message)

    def strip(prop: Prop, sorts: tuple[str, ...]) -> Prop:
        for sort in sorts:
            node = nodes[prop]
            if node[0] != "forall" or node[1] != sort:
                fail(f"expected a binder of sort {sort!r} for each parameter in order")
            prop = node[2]
        return prop

    def equation(prop: Prop) -> tuple[Prop, Prop]:
        node = nodes[prop]
        if node[0] != "eq":
            fail("a defining equation must be an equality")
        return node[1], node[2]

    def var(index: int) -> Prop:
        return table.make(("var", index))

    def mentions(term: Prop, allowed: Prop | None = None) -> bool:
        """True if `name` occurs in term other than as the term `allowed`."""
        if term == allowed:
            return False
        node = nodes[term]
        if node[0] != "app":
            return False
        return node[1] == name or any(mentions(a, allowed) for a in node[2])

    if nodes[statement][0] != "and":  # explicit definition: ∀x̄. f(x̄) = t
        left, right = equation(strip(statement, args))
        if left != table.make(("app", name, tuple(var(i) for i in reversed(range(k))))):
            fail(f"the left side must be {name}(x1, …, xk) of the parameters in order")
        if mentions(right):
            fail(f"the defining term mentions {name!r}")
        return frozenset()

    # primitive recursion: (∀x̄. f(x̄, 0) = g) ∧ (∀x̄ ∀n. f(x̄, S(n)) = h)
    if not args or args[-1] != _NAT:
        fail(f"a recursive definition recurses on a last argument of sort {_NAT!r}")
    for const, signature in (("arith.zero", ((), _NAT)), ("arith.succ", ((_NAT,), _NAT))):
        decl = env.get(const)
        if decl is None or decl.kind != "const" or (decl.args, decl.result) != signature:
            fail(f"a recursive definition needs the constant {const!r} of standard arithmetic")
    for axiom, expected in STANDARD_AXIOMS.items():
        if not axiom.startswith("arith."):
            continue
        decl = env.get(axiom)
        if decl is None or decl.kind != "axiom" or decl.hash != expected:
            fail(f"a recursive definition needs the standard axiom {axiom!r}")
    zero = table.make(("app", "arith.zero", ()))
    base, step = nodes[statement][1], nodes[statement][2]
    left, g = equation(strip(base, args[:-1]))
    if left != table.make(("app", name, (*(var(i) for i in reversed(range(k - 1))), zero))):
        fail(f"the base equation must have the left side {name}(x1, …, x(k-1), zero)")
    if mentions(g):
        fail(f"the base case mentions {name!r}")
    left, h = equation(strip(step, args))
    succ_n = table.make(("app", "arith.succ", (var(0),)))
    if left != table.make(("app", name, (*(var(i) for i in reversed(range(1, k))), succ_n))):
        fail(f"the step equation must have the left side {name}(x1, …, x(k-1), succ(n))")
    call = table.make(("app", name, tuple(var(i) for i in reversed(range(k)))))
    if mentions(h, call):
        fail(f"the step case may apply {name!r} only as the recursive call {name}(x1, …, n)")
    return frozenset(a for a in STANDARD_AXIOMS if a.startswith("arith."))


# --- conclusion recomputation (kernel-spec §8.4, §13.8) --------------------------


def _expect(table: PropTable, prop: Prop, tag: str, path: str, rule: str) -> tuple[Prop, Prop]:
    node = table.nodes[prop]
    if node[0] != tag:
        _fail(E_RULE_MISMATCH, path, f"{rule} needs a '{tag}' premise, got {table.show(prop)}")
    return node[1], node[2]


def _expect_quantifier(
    table: PropTable, prop: Prop, tag: str, path: str, rule: str
) -> tuple[str, Prop]:
    sort, body = _expect(table, prop, tag, path, rule)
    return str(sort), body


def _fresh(gamma: Context, name: str, path: str) -> None:
    if name in gamma:
        _fail(E_HYP_NOT_FRESH, path, f"hypothesis name {name!r} is already in the context")


class Checker:
    """Recomputes conclusions. `typed` enables the L1 well-formedness checks of the
    propositions and terms written in derivation nodes (always true for L1 bundles)."""

    def __init__(
        self,
        env: Environment,
        table: PropTable,
        typed: bool,
        params: frozenset[str] = frozenset(),
    ) -> None:
        self.env = env
        self.table = table
        self.typed = typed
        self.params = params  # sort parameters of the declaration being checked

    def _wf(self, prop: Prop, delta: Delta, path: str) -> Prop:
        if self.typed:
            check_prop(self.env, self.table, prop, delta, path, params=self.params)
        return prop

    def _sort(self, name: str, path: str) -> None:
        if name not in self.params:
            _sort_decl(self.env, name, path)

    def infer(self, delta: Delta, gamma: Context, node: Node) -> Result:
        table = self.table
        rule, path = node[0], node[1]

        if rule == "hyp":
            name = node[2]
            if name not in gamma:
                _fail(E_HYP_UNKNOWN, path, f"hypothesis {name!r} is not in the context")
            prop, depth = gamma[name]
            return table.shift(prop, len(delta) - depth), frozenset()

        if rule == "and_i":
            left, ax1 = self.infer(delta, gamma, node[2])
            right, ax2 = self.infer(delta, gamma, node[3])
            return table.make(("and", left, right)), ax1 | ax2

        if rule in ("and_e1", "and_e2"):
            premise, axioms = self.infer(delta, gamma, node[2])
            left, right = _expect(table, premise, "and", path, rule)
            return (left if rule == "and_e1" else right), axioms

        if rule == "or_i1":
            left, axioms = self.infer(delta, gamma, node[2])
            right = self._wf(node[3], delta, f"{path}.right")
            return table.make(("or", left, right)), axioms

        if rule == "or_i2":
            left = self._wf(node[2], delta, f"{path}.left")
            right, axioms = self.infer(delta, gamma, node[3])
            return table.make(("or", left, right)), axioms

        if rule == "or_e":
            _, _, of, left_name, left, right_name, right = node
            premise, ax0 = self.infer(delta, gamma, of)
            a, b = _expect(table, premise, "or", path, rule)
            _fresh(gamma, left_name, f"{path}.left_name")
            _fresh(gamma, right_name, f"{path}.right_name")
            depth = len(delta)
            c1, ax1 = self.infer(delta, {**gamma, left_name: (a, depth)}, left)
            c2, ax2 = self.infer(delta, {**gamma, right_name: (b, depth)}, right)
            if c1 != c2:
                _fail(
                    E_RULE_MISMATCH,
                    path,
                    f"or_e branches conclude {table.show(c1)} and {table.show(c2)}",
                )
            return c1, ax0 | ax1 | ax2

        if rule == "imp_i":
            _, _, name, hyp, body = node
            _fresh(gamma, name, f"{path}.name")
            self._wf(hyp, delta, f"{path}.hyp")
            conclusion, axioms = self.infer(delta, {**gamma, name: (hyp, len(delta))}, body)
            return table.make(("imp", hyp, conclusion)), axioms

        if rule == "imp_e":
            fn, ax1 = self.infer(delta, gamma, node[2])
            arg, ax2 = self.infer(delta, gamma, node[3])
            antecedent, consequent = _expect(table, fn, "imp", path, rule)
            if arg != antecedent:
                _fail(
                    E_RULE_MISMATCH,
                    path,
                    f"imp_e argument is {table.show(arg)}, expected {table.show(antecedent)}",
                )
            return consequent, ax1 | ax2

        if rule == "false_e":
            premise, axioms = self.infer(delta, gamma, node[2])
            if table.nodes[premise][0] != "false":
                _fail(E_RULE_MISMATCH, path, f"false_e needs ⊥, got {table.show(premise)}")
            return self._wf(node[3], delta, f"{path}.goal"), axioms

        if rule == "all_i":
            _, _, sort, body = node
            self._sort(sort, f"{path}.sort")
            conclusion, axioms = self.infer((*delta, sort), gamma, body)
            return table.make(("forall", sort, conclusion)), axioms

        if rule == "all_e":
            premise, axioms = self.infer(delta, gamma, node[2])
            sort, body = _expect_quantifier(table, premise, "forall", path, rule)
            actual = sort_of(self.env, table, node[3], delta, f"{path}.term")
            if actual != sort:
                _fail(E_TYPE, f"{path}.term", f"term has sort {actual!r}, expected {sort!r}")
            return table.instantiate(body, (node[3],)), axioms

        if rule == "ex_i":
            _, _, prop, witness, of = node
            sort = sort_of(self.env, table, witness, delta, f"{path}.witness")
            self._wf(prop, (*delta, sort), f"{path}.prop")
            premise, axioms = self.infer(delta, gamma, of)
            expected = table.instantiate(prop, (witness,))
            if premise != expected:
                _fail(
                    E_RULE_MISMATCH,
                    path,
                    f"ex_i premise is {table.show(premise)}, expected {table.show(expected)}",
                )
            return table.make(("exists", sort, prop)), axioms

        if rule == "ex_e":
            _, _, of, name, body = node
            premise, ax0 = self.infer(delta, gamma, of)
            sort, prop = _expect_quantifier(table, premise, "exists", path, rule)
            _fresh(gamma, name, f"{path}.name")
            inner = (*delta, sort)
            conclusion, ax1 = self.infer(inner, {**gamma, name: (prop, len(inner))}, body)
            return table.lower(conclusion, f"{path}.body"), ax0 | ax1

        if rule == "eq_refl":
            term = node[2]
            sort_of(self.env, table, term, delta, f"{path}.term")
            return table.make(("eq", term, term)), frozenset()

        if rule == "eq_e":
            _, _, eq, motive, of = node
            premise, ax1 = self.infer(delta, gamma, eq)
            left, right = _expect(table, premise, "eq", path, rule)
            sort = sort_of(self.env, table, left, delta, f"{path}.eq")
            self._wf(motive, (*delta, sort), f"{path}.motive")
            instance, ax2 = self.infer(delta, gamma, of)
            expected = table.instantiate(motive, (left,))
            if instance != expected:
                _fail(
                    E_RULE_MISMATCH,
                    path,
                    f"eq_e premise is {table.show(instance)}, expected {table.show(expected)}",
                )
            return table.instantiate(motive, (right,)), ax1 | ax2

        if rule in ("thm", "ax"):
            return self._instance(delta, node)

        if rule == "def":  # kernel-spec §18.4
            _, _, name, ref_hash = node
            decl = self.env.get(name)
            if decl is None or decl.kind != "definition":
                _fail(E_UNKNOWN_DECL, path, f"no accepted definition named {name!r}")
            if ref_hash != decl.hash:
                _fail(E_HASH_MISMATCH, f"{path}.hash", f"reference hash does not match {name!r}")
            assert decl.statement is not None
            return decl.statement, decl.axioms

        raise AssertionError(f"unhandled rule {rule!r}")  # decoding admits only known rules

    def _instance(self, delta: Delta, node: Node) -> Result:
        rule, path, name, ref_hash, subst, sorts = node
        table = self.table
        kind = "theorem" if rule == "thm" else "axiom"
        decl = self.env.get(name)
        if decl is None or decl.kind != kind:
            _fail(E_UNKNOWN_DECL, path, f"no accepted {kind} named {name!r} before this point")
        if ref_hash != decl.hash:
            _fail(E_HASH_MISMATCH, f"{path}.hash", f"reference hash does not match {name!r}")
        assert decl.statement is not None
        statement, signature = decl.statement, decl.signature
        if set(sorts) != set(decl.sort_params):
            _fail(
                E_TYPE,
                f"{path}.sorts",
                f"{name!r} has sort parameters {list(decl.sort_params)}, got {sorted(sorts)}",
            )
        if sorts:  # instantiate the sort parameters first (kernel-spec §16.4)
            for key, value in sorts.items():
                self._sort(value, f"{path}.sorts.{key}")
            statement = table.rename_sorts(statement, sorts)
            signature = {
                k: tuple(sorts.get(s, s) for s in params) for k, params in signature.items()
            }
        extra = sorted(set(subst) - table.atoms(statement))
        if extra:
            _fail(E_SUBST_DOMAIN, f"{path}.subst", f"atoms {extra} do not occur in {name!r}")
        for key, (params, body) in subst.items():
            sub = f"{path}.subst.{key}"
            expected = signature.get(key, ())
            if params != expected:
                _fail(
                    E_TYPE,
                    sub,
                    f"{key!r} takes argument sorts {list(expected)}, value has {list(params)}",
                )
            self._wf(body, (*delta, *params), sub)
        conclusion = table.substitute(statement, subst)
        axioms = frozenset({name}) if rule == "ax" else decl.axioms
        return conclusion, axioms
