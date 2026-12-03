"""`ctx.ring(using=h)`: ring identities in a commutative (semi)ring given by a structure
hypothesis (M13, language-spec §24.6).

The operations are read from the hypothesis `h : is_comm_ring(add, mul, zero, one, neg)`
(or `is_comm_semiring`, or a field or an ordered structure whose left conjunct is a
commutative ring). The proof is the one of `num.int.ring_eq`: both sides are split as
t⁺ + (−t⁻) with the decomposition laws, the semiring identity t⁺ + u⁻ = u⁺ + t⁻ is proved
by the normalizer of `axiomweave.language.ring`, and `dec_eq` concludes. Every law is a
theorem of `alg.ring` instantiated at the carrier and the operations, its premise
discharged by the hypothesis (each law once per proof).
"""

from typing import TYPE_CHECKING, Any

from axiomweave import Lam, Prop, Term
from axiomweave.core.expressions import Sort, term_var
from axiomweave.errors import AxwTypeError, TacticError
from axiomweave.language.ring import Algebra, prove_equal
from axiomweave.lib.algebra.structures import CommRing, CommSemiring
from axiomweave.lib.numbers.quotient import chain, congr_args

if TYPE_CHECKING:
    from axiomweave.language.proof import Fact, ProofContext

THEORY = "alg.ring"
#: the laws of the normalizer (stated for a commutative semiring)
SEMIRING_LAWS = frozenset(
    {
        "add_zero",
        "zero_add",
        "add_comm",
        "add_assoc",
        "add_right_comm",
        "mul_zero",
        "zero_mul",
        "one_mul",
        "mul_one",
        "mul_comm",
        "mul_assoc",
        "mul_right_comm",
        "mul_add",
        "add_mul",
    }
)

Split = tuple[Term, Term | None, "Fact"]  # (t⁺, t⁻ or None, t = t⁺ + −t⁻ or t = t⁺)


# --- reading the operations from a hypothesis --------------------------------------------


def _part(prop: Prop, path: str) -> Prop:
    """The conjunct of `prop` at `path` ("l" left, "r" right)."""
    for step in path:
        if prop.tag != "and":
            raise ValueError(path)
        prop = prop.left if step == "l" else prop.right
    return prop


def _equation(law: Prop, binders: int) -> tuple[list[Term], Term, Term]:
    """The bound variables and the sides of ∀x₁…xₖ. lhs = rhs."""
    variables: list[Term] = []
    for _ in range(binders):
        if law.tag != "forall":
            raise ValueError(law)
        variables.append(law.var)
        law = law.body
    if law.tag != "eq":
        raise ValueError(law)
    lhs, rhs = law.sides
    return variables, lhs, rhs


def _args(term: Term) -> tuple[Term, ...]:
    node = term._node
    if node[0] not in ("app", "call"):
        raise ValueError(term)
    return tuple(node[2])


def _binary(law: Prop) -> Term:
    """op from the commutativity law ∀x y. op x y = op y x."""
    (x, y), lhs, _ = _equation(law, 2)
    return Lam([x, y], lhs)


def _read_ring(prop: Prop) -> CommRing | None:
    try:
        add = _binary(_part(prop, "llr"))
        (x,), lhs, zero = _equation(_part(prop, "lllr"), 1)  # add x (neg x) = zero
        neg = Lam(x, _args(lhs)[1])
        mul = _binary(_part(prop, "lrr"))
        _, lhs, _ = _equation(_part(prop, "lrlr"), 1)  # mul x one = x
        one = _args(lhs)[1]
        structure = CommRing(zero.sort, add, mul, zero, one, neg)
    except (ValueError, IndexError, AxwTypeError):
        return None
    return structure if structure.holds == prop else None


def _read_semiring(prop: Prop) -> CommSemiring | None:
    try:
        add = _binary(_part(prop, "lllr"))
        _, lhs, _ = _equation(_part(prop, "llllr"), 1)  # add x zero = x
        zero = _args(lhs)[1]
        mul = _binary(_part(prop, "llrr"))
        _, lhs, _ = _equation(_part(prop, "llrlr"), 1)  # mul x one = x
        one = _args(lhs)[1]
        structure = CommSemiring(zero.sort, add, mul, zero, one)
    except (ValueError, IndexError, AxwTypeError):
        return None
    return structure if structure.holds == prop else None


# --- the prover ----------------------------------------------------------------------------


class StructureRing:
    """Ring identities in the structure of a hypothesis (CommRing or CommSemiring)."""

    def __init__(
        self, ctx: "ProofContext", structure: CommRing | CommSemiring, fact: "Fact"
    ) -> None:
        self.ctx = ctx
        self.structure = structure
        self.carrier: Sort = structure.carrier
        # operations are called like functions (Term.__call__ is typed Term | Prop)
        self.add: Any = structure.ops[0]
        self.mul: Any = structure.ops[1]
        self.zero: Term = structure.ops[2]
        self.one: Term = structure.ops[3]
        self.neg: Any = structure.ops[4] if isinstance(structure, CommRing) else None
        self._facts: dict[str, Fact] = {}
        if isinstance(structure, CommRing):
            self.ring_fact: Fact | None = fact
            self.semiring_fact = self._instance("comm_semiring_of_comm_ring", structure.ops, fact)
        else:
            self.ring_fact = None
            self.semiring_fact = fact
        self.algebra = Algebra(
            THEORY, self._semiring_kind, self.zero, self.one, self.add, self.mul, lemmas=self.law
        )
        self._p, self._q = term_var("_ring_p", self.carrier), term_var("_ring_q", self.carrier)

    def _instance(self, name: str, ops: tuple[Term, ...], premise: "Fact") -> "Fact":
        ref = self.ctx._resolve(f"{THEORY}.{name}")
        fact = self.ctx._instance(ref, None, {"A": self.carrier})
        return self.ctx.mp(self.ctx.spec(fact, *ops), premise)

    def law(self, name: str) -> "Fact":
        """The law `alg.ring.<name>` of this structure (instantiated once)."""
        fact = self._facts.get(name)
        if fact is None:
            if name in SEMIRING_LAWS:
                ops, premise = self.structure.ops[:4], self.semiring_fact
            else:
                assert self.ring_fact is not None
                ops, premise = self.structure.ops, self.ring_fact
            fact = self._facts[name] = self._instance(name, ops, premise)
        return fact

    def _lemma(self, name: str, *terms: Term) -> "Fact":
        return self.ctx.spec(self.law(name), *terms)

    # reading terms

    def _match(self, op: Term, term: Term, arity: int) -> tuple[Term, ...] | None:
        """The arguments if `term` is op applied to `arity` arguments."""
        from axiomweave.language.proof import _match_term

        holes = (self._p, self._q)[:arity]
        pattern = op(*holes)
        if not isinstance(pattern, Term) or pattern.tag != term.tag:
            return None
        solution: dict[Any, Term] = {}
        if not _match_term(pattern, term, {h.key for h in holes}, {}, solution):
            return None
        if any(h.key not in solution for h in holes):
            return None
        args = tuple(solution[h.key] for h in holes)
        return args if op(*args) == term else None

    def kind(self, term: Term) -> tuple[str, tuple[Term, ...]]:
        """("zero" | "one" | "add" | "mul" | "neg" | "atom", arguments)."""
        if term == self.zero:
            return "zero", ()
        if term == self.one:
            return "one", ()
        for name, op, arity in (("add", self.add, 2), ("mul", self.mul, 2), ("neg", self.neg, 1)):
            if op is None:
                continue
            args = self._match(op, term, arity)
            if args is not None:
                return name, args
        return "atom", ()

    def _semiring_kind(self, term: Term) -> tuple[str, tuple[Term, ...]]:
        kind, args = self.kind(term)
        return ("atom", ()) if kind == "neg" else (kind, args)

    # decomposition t = t⁺ + −t⁻ (as quotient.Ring)

    def _signed(self, part: Split) -> tuple[Term, Term, "Fact"]:
        plus, minus, fact = part
        if minus is not None:
            return plus, minus, fact
        return plus, self.zero, chain(self.ctx, fact, self._lemma("dec_atom", plus))

    def split(self, t: Term) -> Split:
        ctx = self.ctx
        kind, args = self.kind(t)
        if kind in ("add", "mul"):
            op = self.add if kind == "add" else self.mul
            a, b = args
            left, right = self.split(a), self.split(b)
            if left[1] is None and right[1] is None:
                plus = op(left[0], right[0])
                return plus, None, congr_args(ctx, op, (a, b), (left[2], right[2]))
            pa, na, fa = self._signed(left)
            pb, nb, fb = self._signed(right)
            moved = congr_args(ctx, op, (a, b), (fa, fb))
            add, mul = self.add, self.mul
            if kind == "add":
                law = self._lemma("dec_add", pa, na, pb, nb)
                plus, minus = add(pa, pb), add(na, nb)
            else:
                law = self._lemma("dec_mul", pa, na, pb, nb)
                plus = add(mul(pa, pb), mul(na, nb))
                minus = add(mul(pa, nb), mul(na, pb))
            return plus, minus, chain(ctx, moved, law)
        if kind == "neg":
            assert self.neg is not None
            (a,) = args
            pa, na, fa = self._signed(self.split(a))
            moved = congr_args(ctx, self.neg, (a,), (fa,))
            return na, pa, chain(ctx, moved, self._lemma("dec_neg", pa, na))
        return t, None, ctx.refl(t)

    def ring_eq(self, t: Term, u: Term) -> "Fact":
        ctx = self.ctx
        try:
            if self.neg is None:
                return prove_equal(ctx, t, u, self.algebra)
            left, right = self.split(t), self.split(u)
            if left[1] is None and right[1] is None:
                semiring = prove_equal(ctx, left[0], right[0], self.algebra)
                return chain(ctx, left[2], semiring, ctx.symm(right[2]))
            pt, nt, ft = self._signed(left)
            pu, nu, fu = self._signed(right)
            semiring = prove_equal(ctx, self.add(pt, nu), self.add(pu, nt), self.algebra)
        except TacticError as exc:
            what = "ring" if self.neg is not None else "semiring"
            # the normalizer's message names SymPy, which this prover does not use
            reason = "the normal forms differ" if "normal forms differ" in str(exc) else str(exc)
            raise TacticError(
                f"ring: {t} = {u} is not an identity of the commutative {what} "
                f"over {self.carrier} ({reason})"
            ) from None
        middle = ctx.mp(self._lemma("dec_eq", pt, nt, pu, nu), semiring)
        return chain(ctx, ft, middle, ctx.symm(fu))


def structure_ring(ctx: "ProofContext", fact: "Fact", sort: Sort) -> StructureRing:
    """The prover of the commutative (semi)ring that `fact` states over `sort`: the fact
    itself, or its left conjuncts (fields and ordered structures)."""
    current = fact
    for _ in range(3):
        prop = current.prop
        structure: CommRing | CommSemiring | None = _read_ring(prop) or _read_semiring(prop)
        if structure is not None:
            if structure.carrier != sort:
                raise TacticError(
                    f"ring: the structure is over {structure.carrier}, the goal over {sort}"
                )
            return StructureRing(ctx, structure, current)
        if prop.tag != "and":
            break
        current = ctx.and_left(current)
    raise TacticError(
        f"ring: using= expects a fact is_comm_ring(…), is_comm_semiring(…), is_field(…), "
        f"is_ordered_ring(…) or is_ordered_field(…), got {fact.prop}"
    )
