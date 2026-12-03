"""Algebraic structures as predicates with explicit operations (M13, language-spec §24).

A structure is a predicate on its operations, whose carrier is the sort of their
arguments: `is_group(mul, one, inv)` is the conjunction of the group laws. The
predicates are meta-level abbreviations (Python functions building propositions, like
`hol.set` and `num.analysis.tends`): kernel definitions take no sort parameters, and an
abbreviation adds nothing to a certificate. A bigger structure has the smaller one as
the leftmost conjunct, so `ctx.and_left` takes a monoid out of a group.

A bundle (`Group(A, mul, one, inv)`, `Group.over(A)`) groups a carrier and its
operations. It builds propositions and proof steps only.
"""

from collections.abc import Callable
from typing import TYPE_CHECKING, Any, ClassVar

from axiomweave import Eq, ForAll, Fun, Lam, Not, Prop, Term, Var
from axiomweave.core.expressions import Sort, _fresh_name, _rename_bound
from axiomweave.errors import AxwTypeError
from axiomweave.lib.arithmetic.peano import Nat, succ, zero
from axiomweave.lib.hol.set import mem

if TYPE_CHECKING:
    from axiomweave.language.proof import Fact, ProofContext

# --- sorts of operations -------------------------------------------------------------

#: kind of an operation ↦ its type over a carrier
_KINDS: dict[str, Callable[[Sort], Sort]] = {
    "bin": lambda a: Fun(a, a, a),
    "un": lambda a: Fun(a, a),
    "const": lambda a: a,
    "rel": lambda a: Fun(a, a, Prop),
    "set": lambda a: Fun(a, Prop),
    "pow": lambda a: Fun(Nat, a, a),
}


def _carrier(*ops: tuple[str, object]) -> Sort:
    """The common carrier of operations given as (kind, term)."""
    carrier: Sort | None = None
    for kind, op in ops:
        if not isinstance(op, Term):
            raise AxwTypeError(f"expected a term for an operation, got {op!r}")
        sort = op.sort
        found = _carrier_of(kind, sort)
        if found is None:
            raise AxwTypeError(f"{op} : {sort} is not a {_DESCRIPTION[kind]}")
        if carrier is not None and found != carrier:
            raise AxwTypeError(f"{op} is an operation on {found}, expected {carrier}")
        carrier = found
    assert carrier is not None
    return carrier


_DESCRIPTION = {
    "bin": "binary operation A → A → A",
    "un": "unary operation A → A",
    "const": "constant",
    "rel": "relation A → A → Prop",
    "set": "set A → Prop",
    "pow": "power function Nat → A → A",
}


def _carrier_of(kind: str, sort: Sort) -> Sort | None:
    if kind == "const":
        return sort
    if not isinstance(sort, Fun):
        return None
    if kind == "pow":
        if sort.domain != Nat or not isinstance(sort.codomain, Fun):
            return None
        a = sort.codomain.domain
    else:
        a = sort.domain
    return a if _KINDS[kind](a) == sort else None


def _relation(le: Term) -> Callable[[Any, Any], Prop]:
    """`le` as a function building propositions (for the type checker)."""

    def build(x: Any, y: Any) -> Prop:
        result = le(x, y)
        assert isinstance(result, Prop)
        return result

    return build


def _vars(sort: Sort, avoid: tuple[object, ...], *bases: str) -> list[Term]:
    """Variables named after `bases`, free in none of the terms in `avoid`."""
    taken = {name for t in avoid if isinstance(t, Term) for name in (t._names or ())}
    result: list[Term] = []
    for base in bases:
        name = base if base not in taken else _fresh_name(base, taken)
        taken.add(name)
        result.append(Var(name, sort))
    return result


# --- laws ------------------------------------------------------------------------------


def is_assoc(op: Term) -> Prop:
    """∀x y z. op (op x y) z = op x (op y z)."""
    x, y, z = _vars(_carrier(("bin", op)), (op,), "x", "y", "z")
    return ForAll([x, y, z], Eq(op(op(x, y), z), op(x, op(y, z))))


def is_comm(op: Term) -> Prop:
    """∀x y. op x y = op y x."""
    x, y = _vars(_carrier(("bin", op)), (op,), "x", "y")
    return ForAll([x, y], Eq(op(x, y), op(y, x)))


def left_distrib(add: Term, mul: Term) -> Prop:
    """∀x y z. mul x (add y z) = add (mul x y) (mul x z)."""
    x, y, z = _vars(_carrier(("bin", add), ("bin", mul)), (add, mul), "x", "y", "z")
    return ForAll([x, y, z], Eq(mul(x, add(y, z)), add(mul(x, y), mul(x, z))))


def is_monoid(mul: Term, one: Term) -> Prop:
    """(assoc ∧ ∀x. mul one x = x) ∧ ∀x. mul x one = x."""
    (x,) = _vars(_carrier(("bin", mul), ("const", one)), (mul, one), "x")
    return (is_assoc(mul) & ForAll(x, Eq(mul(one, x), x))) & ForAll(x, Eq(mul(x, one), x))


def is_comm_monoid(mul: Term, one: Term) -> Prop:
    return is_monoid(mul, one) & is_comm(mul)


def is_group(mul: Term, one: Term, inv: Term) -> Prop:
    """(monoid ∧ ∀x. mul (inv x) x = one) ∧ ∀x. mul x (inv x) = one."""
    carrier = _carrier(("bin", mul), ("const", one), ("un", inv))
    (x,) = _vars(carrier, (mul, one, inv), "x")
    left = ForAll(x, Eq(mul(inv(x), x), one))
    right = ForAll(x, Eq(mul(x, inv(x)), one))
    return (is_monoid(mul, one) & left) & right


def is_comm_group(mul: Term, one: Term, inv: Term) -> Prop:
    return is_group(mul, one, inv) & is_comm(mul)


def is_comm_semiring(add: Term, mul: Term, zero_: Term, one: Term) -> Prop:
    """((comm monoid (add, 0) ∧ comm monoid (mul, 1)) ∧ distributivity) ∧ ∀x. 0·x = 0."""
    carrier = _carrier(("bin", add), ("bin", mul), ("const", zero_), ("const", one))
    (x,) = _vars(carrier, (add, mul, zero_, one), "x")
    monoids = is_comm_monoid(add, zero_) & is_comm_monoid(mul, one)
    return (monoids & left_distrib(add, mul)) & ForAll(x, Eq(mul(zero_, x), zero_))


def is_comm_ring(add: Term, mul: Term, zero_: Term, one: Term, neg: Term) -> Prop:
    """(comm group (add, 0, neg) ∧ comm monoid (mul, 1)) ∧ distributivity."""
    _carrier(("bin", add), ("bin", mul), ("const", zero_), ("const", one), ("un", neg))
    groups = is_comm_group(add, zero_, neg) & is_comm_monoid(mul, one)
    return groups & left_distrib(add, mul)


def field_axioms(mul: Term, zero_: Term, one: Term, inv: Term) -> Prop:
    """¬ 0 = 1 ∧ ∀x. ¬ x = 0 → mul x (inv x) = 1."""
    carrier = _carrier(("bin", mul), ("const", zero_), ("const", one), ("un", inv))
    (x,) = _vars(carrier, (mul, zero_, one, inv), "x")
    return Not(Eq(zero_, one)) & ForAll(x, Not(Eq(x, zero_)) >> Eq(mul(x, inv(x)), one))


def is_field(add: Term, mul: Term, zero_: Term, one: Term, neg: Term, inv: Term) -> Prop:
    return is_comm_ring(add, mul, zero_, one, neg) & field_axioms(mul, zero_, one, inv)


def is_total_order(le: Term) -> Prop:
    """((reflexive ∧ antisymmetric) ∧ transitive) ∧ total."""
    x, y, z = _vars(_carrier(("rel", le)), (le,), "x", "y", "z")
    rel = _relation(le)
    refl = ForAll(x, rel(x, x))
    antisymm = ForAll([x, y], rel(x, y) >> (rel(y, x) >> Eq(x, y)))
    trans = ForAll([x, y, z], rel(x, y) >> (rel(y, z) >> rel(x, z)))
    total = ForAll([x, y], rel(x, y) | rel(y, x))
    return ((refl & antisymm) & trans) & total


def order_axioms(add: Term, mul: Term, zero_: Term, le: Term) -> Prop:
    """(total order ∧ ∀x y z. x ≤ y → x + z ≤ y + z) ∧ ∀x y. 0 ≤ x → 0 ≤ y → 0 ≤ x·y."""
    carrier = _carrier(("bin", add), ("bin", mul), ("const", zero_), ("rel", le))
    x, y, z = _vars(carrier, (add, mul, zero_, le), "x", "y", "z")
    rel = _relation(le)
    monotone = ForAll([x, y, z], rel(x, y) >> rel(add(x, z), add(y, z)))
    nonneg = ForAll([x, y], rel(zero_, x) >> (rel(zero_, y) >> rel(zero_, mul(x, y))))
    return (is_total_order(le) & monotone) & nonneg


def is_ordered_ring(add: Term, mul: Term, zero_: Term, one: Term, neg: Term, le: Term) -> Prop:
    return is_comm_ring(add, mul, zero_, one, neg) & order_axioms(add, mul, zero_, le)


def is_ordered_field(
    add: Term, mul: Term, zero_: Term, one: Term, neg: Term, inv: Term, le: Term
) -> Prop:
    return is_field(add, mul, zero_, one, neg, inv) & order_axioms(add, mul, zero_, le)


def sub(add: Any, neg: Any, x: Term, y: Term) -> Any:
    """x − y = add x (neg y)."""
    return add(x, neg(y))


def div(mul: Any, inv: Any, x: Term, y: Term) -> Any:
    """x / y = mul x (inv y)."""
    return mul(x, inv(y))


def lt(le: Term, x: Term, y: Term) -> Prop:
    """x < y = x ≤ y ∧ ¬ x = y."""
    return _relation(le)(x, y) & Not(Eq(x, y))


# --- substructures and maps ------------------------------------------------------------


def is_subgroup(mul: Term, one: Term, inv: Term, s: Term) -> Prop:
    """(one ∈ s ∧ closed under mul) ∧ closed under inv."""
    carrier = _carrier(("bin", mul), ("const", one), ("un", inv), ("set", s))
    x, y = _vars(carrier, (mul, one, inv, s), "x", "y")
    closed_mul = ForAll([x, y], mem(x, s) >> (mem(y, s) >> mem(mul(x, y), s)))
    closed_inv = ForAll(x, mem(x, s) >> mem(inv(x), s))
    return (mem(one, s) & closed_mul) & closed_inv


def is_normal(mul: Term, one: Term, inv: Term, s: Term) -> Prop:
    """subgroup ∧ ∀g x. x ∈ s → mul (mul g x) (inv g) ∈ s."""
    carrier = _carrier(("bin", mul), ("const", one), ("un", inv), ("set", s))
    g, x = _vars(carrier, (mul, one, inv, s), "g", "x")
    conj = ForAll([g, x], mem(x, s) >> mem(mul(mul(g, x), inv(g)), s))
    return is_subgroup(mul, one, inv, s) & conj


def _map(fn: object, source: Sort, target: Sort) -> None:
    if not isinstance(fn, Term) or fn.sort != Fun(source, target):
        raise AxwTypeError(f"expected a map {source} → {target}, got {fn!r}")


def _after(fn: Term, *bases: str) -> tuple[str, ...]:
    """Binder names over a map's domain, named after the map when it is a variable (as in
    `hol.function`): one name may not have two sorts in a proposition, and maps between
    different carriers often meet in one statement."""
    return tuple(f"{base}_{fn.name}" for base in bases) if fn.is_var else bases


def is_group_hom(mul1: Term, mul2: Term, fn: Term) -> Prop:
    """∀x y. fn (mul1 x y) = mul2 (fn x) (fn y)."""
    a, b = _carrier(("bin", mul1)), _carrier(("bin", mul2))
    _map(fn, a, b)
    x, y = _vars(a, (mul1, mul2, fn), *_after(fn, "x", "y"))
    return ForAll([x, y], Eq(fn(mul1(x, y)), mul2(fn(x), fn(y))))


def kernel(fn: Term, one2: Term) -> Term:
    """The set λx. fn x = one2."""
    if not isinstance(fn, Term) or not isinstance(fn.sort, Fun):
        raise AxwTypeError(f"kernel expects a map, got {fn!r}")
    _map(fn, fn.sort.domain, _carrier(("const", one2)))
    (x,) = _vars(fn.sort.domain, (fn, one2), *_after(fn, "x"))
    return Lam(x, Eq(fn(x), one2))


def is_ideal(add: Term, mul: Term, zero_: Term, neg: Term, s: Term) -> Prop:
    """((0 ∈ s ∧ closed under add) ∧ closed under neg) ∧ ∀r x. x ∈ s → mul r x ∈ s."""
    carrier = _carrier(("bin", add), ("bin", mul), ("const", zero_), ("un", neg), ("set", s))
    r, x, y = _vars(carrier, (add, mul, zero_, neg, s), "r", "x", "y")
    closed_add = ForAll([x, y], mem(x, s) >> (mem(y, s) >> mem(add(x, y), s)))
    closed_neg = ForAll(x, mem(x, s) >> mem(neg(x), s))
    absorbs = ForAll([r, x], mem(x, s) >> mem(mul(r, x), s))
    return ((mem(zero_, s) & closed_add) & closed_neg) & absorbs


def is_ring_hom(
    add1: Term, mul1: Term, one1: Term, add2: Term, mul2: Term, one2: Term, fn: Term
) -> Prop:
    """(fn preserves add ∧ fn preserves mul) ∧ fn one1 = one2."""
    a = _carrier(("bin", add1), ("bin", mul1), ("const", one1))
    b = _carrier(("bin", add2), ("bin", mul2), ("const", one2))
    _map(fn, a, b)
    return (is_group_hom(add1, add2, fn) & is_group_hom(mul1, mul2, fn)) & Eq(fn(one1), one2)


def is_npow(mul: Term, one: Term, pw: Term) -> Prop:
    """(∀x. pw 0 x = one) ∧ ∀n x. pw (S n) x = mul (pw n x) x."""
    carrier = _carrier(("bin", mul), ("const", one), ("pow", pw))
    (x,) = _vars(carrier, (mul, one, pw), "x")
    (n,) = _vars(Nat, (mul, one, pw), "n")
    base = ForAll(x, Eq(pw(zero, x), one))
    step = ForAll([n, x], Eq(pw(succ(n), x), mul(pw(n, x), x)))
    return base & step


# --- bundles ---------------------------------------------------------------------------


def _operation(op: object, kind: str, carrier: Sort) -> Term:
    """`op` as a term of the kind's type: a term is checked, a constant or a Python
    function is wrapped in λ."""
    expected = _KINDS[kind](carrier)
    if isinstance(op, Term):
        if op.sort != expected:
            raise AxwTypeError(f"{op} : {op.sort} is not a {_DESCRIPTION[kind]} on {carrier}")
        return op
    if kind == "const" or not callable(op):
        raise AxwTypeError(f"expected a {_DESCRIPTION[kind]} on {carrier}, got {op!r}")
    arity = {"bin": 2, "rel": 2, "un": 1, "set": 1}.get(kind)
    if arity is None:
        raise AxwTypeError(f"give the {_DESCRIPTION[kind]} as a term, got {op!r}")
    variables = _vars(carrier, (), *("x", "y")[:arity])
    try:
        term = Lam(variables, op(*variables))
    except (AxwTypeError, TypeError) as exc:
        raise AxwTypeError(f"{op!r} is not a {_DESCRIPTION[kind]} on {carrier}: {exc}") from None
    if term.sort != expected:
        raise AxwTypeError(f"{op!r} is not a {_DESCRIPTION[kind]} on {carrier}")
    return term


_Parents = dict[str, tuple[type["Structure"], tuple[int, ...], str]]


class Structure:
    """A carrier and its operations. Subclasses set `names`, `kinds`, `predicate` and the
    parent structures `parents` (name ↦ (class, operation indices, path of and_left
    "l" and and_right "r" steps))."""

    names: ClassVar[tuple[str, ...]] = ()
    kinds: ClassVar[tuple[str, ...]] = ()
    predicate: ClassVar[Callable[..., Prop]]
    parents: ClassVar["_Parents"] = {}

    def __init__(self, carrier: Sort, *ops: object) -> None:
        if not isinstance(carrier, Sort):
            raise AxwTypeError(
                f"{type(self).__name__}: the carrier must be a sort, got {carrier!r}"
            )
        if len(ops) != len(self.names):
            raise AxwTypeError(
                f"{type(self).__name__} takes the carrier and {len(self.names)} operations "
                f"({', '.join(self.names)}), got {len(ops)}"
            )
        self.carrier = carrier
        self.ops = tuple(_operation(op, k, carrier) for op, k in zip(ops, self.kinds, strict=True))

    @classmethod
    def over(cls, carrier: Sort, names: tuple[str, ...] | None = None) -> Any:
        """The structure whose operations are variables (default names: `cls.names`)."""
        names = cls.names if names is None else tuple(names)
        if len(names) != len(cls.names):
            raise AxwTypeError(f"{cls.__name__}.over needs {len(cls.names)} names, got {names}")
        return cls(
            carrier, *(Var(n, _KINDS[k](carrier)) for n, k in zip(names, cls.kinds, strict=True))
        )

    def __getattr__(self, name: str) -> Any:
        if name in type(self).names:
            return self.ops[type(self).names.index(name)]
        parent = type(self).parents.get(name)
        if parent is not None:
            cls, indices, _ = parent
            return cls(self.carrier, *(self.ops[i] for i in indices))
        raise AttributeError(f"{type(self).__name__} has no attribute {name!r}")

    @property
    def holds(self) -> Prop:
        return type(self).predicate(*self.ops)

    def forall(self, body: Prop) -> Prop:
        """∀ops. holds → body (the operations must be variables)."""
        if not all(op.is_var for op in self.ops):
            raise AxwTypeError(f"{type(self).__name__}.forall needs variables as operations")
        holds = self.holds
        # A name has one sort in a whole proposition: rename the bound variables of the
        # structure that the body uses with another sort (e.g. two carriers of a map).
        names, own = body._names or {}, holds._names or {}
        clash = {name for name, sort in own.items() if name in names and names[name] != sort}
        if clash:
            renamed = _rename_bound(holds, clash, set(names) | set(own))
            assert isinstance(renamed, Prop)
            holds = renamed
        return ForAll(list(self.ops), holds >> body)

    def use(self, ctx: "ProofContext", theorem: object, h: "Fact", *terms: Term) -> "Fact":
        """theorem (∀ops. holds → P) at this structure, its premise discharged by h, and
        applied to `terms`."""
        fact = ctx.spec(ctx.thm(theorem, sorts={"A": self.carrier}), *self.ops)
        fact = ctx.mp(fact, h)
        return ctx.spec(fact, *terms) if terms else fact

    def part(self, ctx: "ProofContext", h: "Fact", name: str) -> "Fact":
        """From h : holds, the fact that the parent structure `name` holds."""
        if name not in type(self).parents:
            raise AxwTypeError(f"{type(self).__name__} has no parent structure {name!r}")
        for step in type(self).parents[name][2]:
            h = ctx.and_left(h) if step == "l" else ctx.and_right(h)
        return h


class Monoid(Structure):
    names = ("mul", "one")
    kinds = ("bin", "const")
    predicate = staticmethod(is_monoid)


class CommMonoid(Structure):
    names = ("mul", "one")
    kinds = ("bin", "const")
    predicate = staticmethod(is_comm_monoid)
    parents: ClassVar[_Parents] = {"monoid": (Monoid, (0, 1), "l")}


class Group(Structure):
    names = ("mul", "one", "inv")
    kinds = ("bin", "const", "un")
    predicate = staticmethod(is_group)
    parents: ClassVar[_Parents] = {"monoid": (Monoid, (0, 1), "ll")}


class CommGroup(Structure):
    names = ("mul", "one", "inv")
    kinds = ("bin", "const", "un")
    predicate = staticmethod(is_comm_group)
    parents: ClassVar[_Parents] = {
        "group": (Group, (0, 1, 2), "l"),
        "monoid": (Monoid, (0, 1), "lll"),
    }


class CommSemiring(Structure):
    names = ("add", "mul", "zero", "one")
    kinds = ("bin", "bin", "const", "const")
    predicate = staticmethod(is_comm_semiring)
    parents: ClassVar[_Parents] = {
        "additive": (CommMonoid, (0, 2), "lll"),
        "multiplicative": (CommMonoid, (1, 3), "llr"),
    }


class CommRing(Structure):
    names = ("add", "mul", "zero", "one", "neg")
    kinds = ("bin", "bin", "const", "const", "un")
    predicate = staticmethod(is_comm_ring)
    parents: ClassVar[_Parents] = {
        "additive": (CommGroup, (0, 2, 4), "ll"),
        "multiplicative": (CommMonoid, (1, 3), "lr"),
    }


class Field(Structure):
    names = ("add", "mul", "zero", "one", "neg", "inv")
    kinds = ("bin", "bin", "const", "const", "un", "un")
    predicate = staticmethod(is_field)
    parents: ClassVar[_Parents] = {"ring": (CommRing, (0, 1, 2, 3, 4), "l")}


class OrderedRing(Structure):
    names = ("add", "mul", "zero", "one", "neg", "le")
    kinds = ("bin", "bin", "const", "const", "un", "rel")
    predicate = staticmethod(is_ordered_ring)
    parents: ClassVar[_Parents] = {"ring": (CommRing, (0, 1, 2, 3, 4), "l")}


class OrderedField(Structure):
    names = ("add", "mul", "zero", "one", "neg", "inv", "le")
    kinds = ("bin", "bin", "const", "const", "un", "un", "rel")
    predicate = staticmethod(is_ordered_field)
    parents: ClassVar[_Parents] = {
        "field": (Field, (0, 1, 2, 3, 4, 5), "l"),
        "ring": (CommRing, (0, 1, 2, 3, 4), "ll"),
    }
