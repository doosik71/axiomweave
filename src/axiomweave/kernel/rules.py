"""Type checking and conclusion recomputation (kernel-spec §8.4, §13.7–13.8, §14, §18,
§19; logic-spec §8, §12–13, §17–18).

Individual variables are de Bruijn indices. `delta` is the tuple of sorts of
the variables in scope; index i refers to delta[-1 - i]. A hypothesis records
the depth len(delta) at which it was introduced and is shifted on lookup.
"""

from dataclasses import dataclass, field
from typing import NoReturn

from axiomweave.kernel.axioms import STANDARD_AXIOMS
from axiomweave.kernel.certificate import (
    PROP_RESULT,
    PROP_TYPE,
    Node,
    Prop,
    PropTable,
    Type,
    rename_type,
    show_type,
)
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

    # "axiom", "theorem", "sort", "const", "definition", and in L4T "typedef" (a sort)
    # and "spec" (a constant)
    kind: str
    hash: str
    statement: Prop | None = None  # for a spec its law (kernel-spec §20.3)
    axioms: frozenset[str] = frozenset()
    # Argument sorts (types in L4) of each schematic variable of the statement.
    signature: dict[str, tuple[Type, ...]] = field(default_factory=dict)
    args: tuple[str, ...] = ()  # const, definition and spec argument sorts
    result: str = ""  # const, definition and spec result sort, or PROP_RESULT
    sort_params: tuple[str, ...] = ()  # sort parameters of an L2S axiom or theorem
    # L4T (kernel-spec §20): whether the declaration is an extension symbol (logic-spec
    # §19.6), the declaration index of a sort, and the underlying type and predicate of
    # a typedef.
    extension: bool = False
    rank: int = 0
    over: Type = None
    pred: Prop | None = None


Environment = dict[str, Accepted]
Delta = tuple[Type, ...]  # sorts of the variables in scope (types in L4)
Context = dict[str, tuple[Prop, int]]  # hypothesis name -> (proposition, depth)
Result = tuple[Prop, frozenset[str]]  # conclusion, axiom dependencies


def _fail(code: str, path: str, message: str) -> NoReturn:
    raise KernelError(code, path, message)


# --- type checking (kernel-spec §13.7) -----------------------------------------


def _sort_decl(env: Environment, name: str, path: str) -> None:
    decl = env.get(name)
    if decl is None or decl.kind not in SORT_KINDS:
        _fail(E_UNKNOWN_DECL, path, f"no accepted sort named {name!r} before this point")


SORT_KINDS = ("sort", "typedef")  # a typedef is a sort (kernel-spec §20.2)
CONST_KINDS = ("const", "definition", "spec")  # definitions and specs are constants


def _const(env: Environment, name: str, path: str) -> Accepted:
    decl = env.get(name)
    if decl is None or decl.kind not in CONST_KINDS:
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
    higher_order: bool = False,
) -> dict[str, tuple[Type, ...]]:
    """A declared statement must be closed with unique schematic variable names; it may
    use the declaration's sort parameters as sorts (kernel-spec §16)."""
    signature: dict[str, tuple[Type, ...]] = {}
    if higher_order:
        expect_prop(env, table, prop, (), path, params, signature)
    else:
        check_prop(env, table, prop, (), path, signature, params)
    return signature


# --- higher-order type checking (kernel-spec §19.6) -------------------------------


def check_type(env: Environment, ty: Type, path: str, params: frozenset[str]) -> None:
    """A type is Prop, a declared sort, a sort parameter or a function type of types."""
    if isinstance(ty, tuple):
        check_type(env, ty[1], path, params)
        check_type(env, ty[2], path, params)
    elif ty != PROP_TYPE and ty not in params:
        _sort_decl(env, ty, path)


def type_of(
    env: Environment,
    table: PropTable,
    term: Prop,
    delta: Delta,
    path: str,
    params: frozenset[str] = frozenset(),
    signature: dict[str, tuple[Type, ...]] | None = None,
) -> Type:
    """The type of an L4 term in variable context delta. With `signature`, also record
    the argument types of each schematic variable and require them to be unique."""

    def record(name: str, types: tuple[Type, ...]) -> None:
        if signature is None:
            return
        previous = signature.setdefault(name, types)
        if previous != types:
            shown = ", ".join(show_type(t) for t in previous)
            _fail(
                E_TYPE,
                path,
                f"schematic variable {name!r} is used with argument types [{shown}] "
                f"and [{', '.join(show_type(t) for t in types)}]",
            )

    def prop(p: Prop, d: Delta) -> None:
        actual = go(p, d)
        if actual != PROP_TYPE:
            _fail(E_TYPE, path, f"{table.show(p)} has type {show_type(actual)}, expected Prop")

    def go(t: Prop, d: Delta) -> Type:
        node = table.nodes[t]
        tag = node[0]
        if tag in ("var", "call"):
            index = node[1]
            if index >= len(d):
                _fail(E_TYPE, path, f"variable index {index} is not bound ({len(d)} in scope)")
            ty = d[-1 - index]
            if tag == "call":
                for i, arg in enumerate(node[2]):
                    if not isinstance(ty, tuple):
                        _fail(E_TYPE, path, f"{table.show(t)} applies a non-function")
                    actual = go(arg, d)
                    if actual != ty[1]:
                        _fail(
                            E_TYPE,
                            path,
                            f"argument {i} of {table.show(t)} has type {show_type(actual)}, "
                            f"expected {show_type(ty[1])}",
                        )
                    ty = ty[2]
            return ty
        if tag == "lam":
            check_type(env, node[1], path, params)
            return ("fun", node[1], go(node[2], (*d, node[1])))
        if tag in ("app", "pred"):
            decl = _const(env, node[1], path)
            if (decl.result == PROP_RESULT) != (tag == "pred"):
                kind = "predicate" if tag == "app" else "function"
                _fail(
                    E_TYPE,
                    path,
                    f"{kind} {node[1]!r} is used as a {'term' if tag == 'app' else 'predicate'}",
                )
            if len(node[2]) != len(decl.args):
                _fail(
                    E_TYPE,
                    path,
                    f"{node[1]!r} takes {len(decl.args)} arguments, got {len(node[2])}",
                )
            for i, (arg, sort) in enumerate(zip(node[2], decl.args, strict=True)):
                actual = go(arg, d)
                if actual != sort:
                    _fail(
                        E_TYPE,
                        path,
                        f"argument {i} of {node[1]!r} has type {show_type(actual)}, expected {sort!r}",
                    )
            return PROP_TYPE if tag == "pred" else decl.result
        if tag == "atom":
            record(node[1], ())
        elif tag == "pvar":
            record(node[1], tuple(go(a, d) for a in node[2]))
        elif tag in ("and", "or", "imp"):
            prop(node[1], d)
            prop(node[2], d)
        elif tag in ("forall", "exists"):
            check_type(env, node[1], path, params)
            prop(node[2], (*d, node[1]))
        elif tag == "eq":
            left, right = go(node[1], d), go(node[2], d)
            if left != right:
                _fail(
                    E_TYPE,
                    path,
                    f"equality between types {show_type(left)} and {show_type(right)}",
                )
        # "false" and the cases above are propositions
        return PROP_TYPE

    return go(term, delta)


def expect_prop(
    env: Environment,
    table: PropTable,
    prop: Prop,
    delta: Delta,
    path: str,
    params: frozenset[str] = frozenset(),
    signature: dict[str, tuple[Type, ...]] | None = None,
) -> None:
    """An L4 term in a proposition position must have type Prop."""
    actual = type_of(env, table, prop, delta, path, params, signature)
    if actual != PROP_TYPE:
        _fail(E_TYPE, path, f"{table.show(prop)} has type {show_type(actual)}, expected Prop")


def first_order_definition(table: PropTable, prop: Prop, path: str) -> None:
    """A definition stays first order in L4 bundles (kernel-spec §19.4)."""
    seen: set[Prop] = set()
    stack = [prop]
    while stack:
        p = stack.pop()
        if p in seen:
            continue
        seen.add(p)
        node = table.nodes[p]
        tag = node[0]
        if tag in ("lam", "call") or (
            tag in ("forall", "exists") and (isinstance(node[1], tuple) or node[1] == PROP_TYPE)
        ):
            _fail(E_DEFINITION, path, f"a definition must be first order: {table.show(p)}")
        if tag in ("and", "or", "imp", "eq"):
            stack += [node[1], node[2]]
        elif tag in ("forall", "exists"):
            stack.append(node[2])
        elif tag in ("app", "pred", "pvar"):
            stack += list(node[2])


# --- type definitions (kernel-spec §20, logic-spec §19.3) ----------------------------

HOL_AXIOMS = frozenset({"hol.funext", "hol.propext"})  # what the typedef laws depend on


def split_over(over: Type) -> tuple[tuple[Type, ...], Type]:
    """S1 → … → Sn → ρ as ((S1, …, Sn), ρ)."""
    domain: list[Type] = []
    while isinstance(over, tuple):
        domain.append(over[1])
        over = over[2]
    return tuple(domain), over


def curried(args: tuple[Type, ...], result: Type) -> Type:
    for arg in reversed(args):
        result = ("fun", arg, result)
    return result


def typedef_law(
    table: PropTable, name: str, decl: Accepted, rule: str, sigmas: tuple[Type, ...] = ()
) -> Prop:
    """The conclusion T1 (`typedef_pred`), T2 (`typedef_inj`) or T4 (`typedef_lift`, for
    the types σ1, …, σk) of a typedef (logic-spec §19.3), β-normal."""
    assert decl.pred is not None
    domain, rho = split_over(decl.over)
    n = len(domain)
    tag = "pred" if rho == PROP_TYPE else "app"

    def var(i: int) -> Prop:
        return table.make(("var", i))

    def hat(t: Prop) -> Prop:
        """λx1 … xn. rep(t, x1, …, xn), or rep(t) when n = 0."""
        inner = table.make(
            (tag, name + ".rep", (table.shift(t, n), *(var(i) for i in reversed(range(n)))))
        )
        for sort in reversed(domain):
            inner = table.make(("lam", sort, inner))
        return inner

    pred = decl.pred

    def holds(t: Prop) -> Prop:
        return table.apply(pred, (t,))  # P t, β-reduced

    if rule == "typedef_pred":  # ∀t. P (rep t)
        return table.make(("forall", name, holds(hat(var(0)))))
    if rule == "typedef_inj":  # ∀t u. rep t = rep u → t = u
        premise = table.make(("eq", hat(var(1)), hat(var(0))))
        body = table.make(("imp", premise, table.make(("eq", var(1), var(0)))))
        return table.make(("forall", name, table.make(("forall", name, body))))
    # T4: ∀F. (∀s̄. P (F s̄)) → ∃g. ∀s̄. rep (g s̄) = F s̄
    k = len(sigmas)
    s_bar = tuple(var(i) for i in reversed(range(k)))

    def foralls(body: Prop) -> Prop:
        for sigma in reversed(sigmas):
            body = table.make(("forall", sigma, body))
        return body

    hypothesis = foralls(holds(table.apply(var(k), s_bar)))
    equation = table.make(("eq", hat(table.apply(var(k), s_bar)), table.apply(var(k + 1), s_bar)))
    conclusion = table.make(("exists", curried(sigmas, name), foralls(equation)))
    implication = table.make(("imp", hypothesis, conclusion))
    return table.make(("forall", curried(sigmas, decl.over), implication))


def check_lift_args(env: Environment, decl: Accepted, sigmas: tuple[Type, ...], path: str) -> None:
    """(D11) The types of a T4 instance contain no sort parameter, and each of their sorts
    was accepted no later than the typedef (kernel-spec §20.3)."""

    def go(ty: Type) -> None:
        if isinstance(ty, tuple):
            go(ty[1])
            go(ty[2])
            return
        if ty == PROP_TYPE:
            return
        if "." not in ty:  # declared sorts have dotted names (kernel-spec §19.2)
            _fail(E_DEFINITION, path, f"typedef_lift may not use the sort parameter {ty!r}")
        _sort_decl(env, ty, path)
        if env[ty].rank > decl.rank:
            _fail(
                E_DEFINITION,
                path,
                f"typedef_lift may use only sorts accepted before its typedef, not {ty!r}",
            )

    for sigma in sigmas:
        go(sigma)


def mentions_extension(
    env: Environment, table: PropTable, sorts: tuple[str, ...], statement: Prop
) -> bool:
    """True if a first-order definition depends on an extension symbol (logic-spec
    §19.6): through its argument or result sorts, a binder sort or a constant."""

    def extension(name: str) -> bool:
        decl = env.get(name)
        return decl is not None and decl.extension

    if any(extension(s) for s in sorts):
        return True
    seen: set[Prop] = set()
    stack = [statement]
    while stack:
        p = stack.pop()
        if p in seen:
            continue
        seen.add(p)
        node = table.nodes[p]
        tag = node[0]
        if tag in ("and", "or", "imp", "eq"):
            stack += [node[1], node[2]]
        elif tag in ("forall", "exists"):
            if extension(node[1]):
                return True
            stack.append(node[2])
        elif tag in ("app", "pred"):
            if extension(node[1]):
                return True
            stack += list(node[2])
    return False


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
) -> tuple[Type, Prop]:
    return _expect(table, prop, tag, path, rule)


def _fresh(gamma: Context, name: str, path: str) -> None:
    if name in gamma:
        _fail(E_HYP_NOT_FRESH, path, f"hypothesis name {name!r} is already in the context")


class Checker:
    """Recomputes conclusions. `typed` enables the L1 well-formedness checks of the
    propositions and terms written in derivation nodes (always true for L1 bundles);
    `higher_order` replaces them by the L4 type checks (kernel-spec §19.6)."""

    def __init__(
        self,
        env: Environment,
        table: PropTable,
        typed: bool,
        params: frozenset[str] = frozenset(),
        higher_order: bool = False,
    ) -> None:
        self.env = env
        self.table = table
        self.typed = typed
        self.params = params  # sort parameters of the declaration being checked
        self.higher_order = higher_order

    def _wf(self, prop: Prop, delta: Delta, path: str) -> Prop:
        if self.higher_order:
            expect_prop(self.env, self.table, prop, delta, path, self.params)
        elif self.typed:
            check_prop(self.env, self.table, prop, delta, path, params=self.params)
        return prop

    def _sort(self, name: Type, path: str) -> None:
        if self.higher_order:
            check_type(self.env, name, path, self.params)
        elif name not in self.params:
            _sort_decl(self.env, name, path)

    def _type_of(self, term: Prop, delta: Delta, path: str) -> Type:
        if self.higher_order:
            return type_of(self.env, self.table, term, delta, path, self.params)
        return sort_of(self.env, self.table, term, delta, path)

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
            actual = self._type_of(node[3], delta, f"{path}.term")
            if actual != sort:
                _fail(
                    E_TYPE,
                    f"{path}.term",
                    f"term has sort {show_type(actual)!r}, expected {show_type(sort)!r}",
                )
            return table.instantiate(body, (node[3],)), axioms

        if rule == "ex_i":
            _, _, prop, witness, of = node
            sort = self._type_of(witness, delta, f"{path}.witness")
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
            self._type_of(term, delta, f"{path}.term")
            return table.make(("eq", term, term)), frozenset()

        if rule == "eq_e":
            _, _, eq, motive, of = node
            premise, ax1 = self.infer(delta, gamma, eq)
            left, right = _expect(table, premise, "eq", path, rule)
            sort = self._type_of(left, delta, f"{path}.eq")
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

        if rule in ("typedef_pred", "typedef_inj", "typedef_lift"):  # kernel-spec §20.3
            name, ref_hash = node[2], node[3]
            decl = self.env.get(name)
            if decl is None or decl.kind != "typedef":
                _fail(E_UNKNOWN_DECL, path, f"no accepted typedef named {name!r}")
            if ref_hash != decl.hash:
                _fail(E_HASH_MISMATCH, f"{path}.hash", f"reference hash does not match {name!r}")
            sigmas: tuple[Type, ...] = ()
            if rule == "typedef_lift":
                sigmas = node[4]
                check_lift_args(self.env, decl, sigmas, f"{path}.args")
            return typedef_law(table, name, decl, rule, sigmas), HOL_AXIOMS

        if rule == "spec":
            name, ref_hash = node[2], node[3]
            decl = self.env.get(name)
            if decl is None or decl.kind != "spec":
                _fail(E_UNKNOWN_DECL, path, f"no accepted constant specification named {name!r}")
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
                k: tuple(rename_type(s, sorts) for s in params) for k, params in signature.items()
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
                    f"{key!r} takes argument sorts {[show_type(t) for t in expected]}, "
                    f"value has {[show_type(t) for t in params]}",
                )
            self._wf(body, (*delta, *params), sub)
        conclusion = table.substitute(statement, subst)
        axioms = frozenset({name}) if rule == "ax" else decl.axioms
        return conclusion, axioms
