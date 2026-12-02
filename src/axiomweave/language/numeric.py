"""Proof-producing computation on closed natural-number terms (language-spec §14.9).

A closed term is built from `zero`, `succ`, `add` and `mul` of `arith` only. Its
value is computed in Python and then proved with the standard `arith` axioms
(`add_zero`, `add_succ`, `mul_zero`, `mul_succ`, `succ_inj`, `succ_ne_zero`,
`induction`) and the `arith` theorems `zero_add` and `succ_add` through the
ordinary tactics, so the kernel checks every step.
`interval_cases` also uses four theorems of `arith.order`.
"""

from collections.abc import Callable
from typing import TYPE_CHECKING, Any

from axiomweave.core.expressions import Eq, Falsehood, ForAll, Not, Or, Prop, Term, Var
from axiomweave.errors import AxwError, TacticError
from axiomweave.language.ring import NAT, classify

if TYPE_CHECKING:
    from axiomweave.language.proof import Fact, ProofContext

MAX_NUMERAL = 32  # every value met while computing (language-spec §14.9)
MAX_CASES = 16  # interval_cases: the proof of the case split grows cubically


class _Undecidable(Exception):
    """The proposition is not in the decidable fragment D."""


class Numeric:
    """Builds facts about closed Nat terms inside a proof context."""

    def __init__(self, ctx: "ProofContext", what: str) -> None:
        self.ctx = ctx
        self.what = what
        self._axioms: dict[str, Fact] = {}
        self._consts: dict[str, Any] = {}

    # --- environment -----------------------------------------------------------------

    def _decl(self, name: str) -> "Fact":
        fact = self._axioms.get(name)
        if fact is None:
            try:
                ref = self.ctx._resolve(name)
            except AxwError as exc:
                raise TacticError(f"{self.what} needs {name}: {exc}") from None
            fact = self._axioms[name] = self.ctx._instance(ref, None)
        return fact

    def axiom(self, name: str, *terms: Term) -> "Fact":
        fact = self._decl(f"arith.{name}")
        return self.ctx.spec(fact, *terms) if terms else fact

    def require(self, order: bool = False) -> None:
        """Resolve every declaration a proof may use before the goal is changed, so a
        missing theory fails without changing the proof state."""
        for name in ("add_zero", "add_succ", "mul_zero", "mul_succ", "succ_inj"):
            self.axiom(name)
        for name in ("succ_ne_zero", "induction", "zero_add", "succ_add"):
            self.axiom(name)
        if order:
            for name in ("le_lt_or_eq", "le_of_succ_le_succ", "le_antisymm", "le_zero"):
                self.order(name)
            self.order("not_succ_le_zero")

    def order(self, name: str, *terms: Term) -> "Fact":
        fact = self._decl(f"arith.order.{name}")
        return self.ctx.spec(fact, *terms) if terms else fact

    def _const(self, kind: str) -> Any:
        if not self._consts:
            # add_succ mentions add and succ, mul_succ mentions mul, add_zero mentions zero
            for name in ("add_zero", "add_succ", "mul_succ"):
                stack: list[Any] = [self.axiom(name).prop]
                while stack:
                    item = stack.pop()
                    if isinstance(item, Term):
                        found, args = classify(item)
                        if found != "atom":
                            self._consts.setdefault(found, item._node[1])
                        stack.extend(args)
                    elif item.tag == "forall":
                        stack.append(item.body)
                    elif item.tag == "eq":
                        stack.extend(item.sides)
        return self._consts[kind]

    def zero(self) -> Term:
        result: Term = self._const("zero")()
        return result

    def succ(self, t: Term) -> Term:
        result: Term = self._const("succ")(t)
        return result

    def add(self, a: Term, b: Term) -> Term:
        result: Term = self._const("add")(a, b)
        return result

    def mul(self, a: Term, b: Term) -> Term:
        result: Term = self._const("mul")(a, b)
        return result

    def numeral(self, n: int) -> Term:
        term = self.zero()
        for _ in range(n):
            term = self.succ(term)
        return term

    # --- values ----------------------------------------------------------------------

    def value(self, term: Term) -> int | None:
        """v(t) for a closed term, None for any other term; TacticError above the limit."""
        if term.sort.name != NAT:
            return None
        kind, args = classify(term)
        if kind == "atom":
            return None
        values: list[int | None] = []
        too_large: TacticError | None = None
        for a in args:  # an atom in any argument makes the term open, whatever the others
            try:
                values.append(self.value(a))
            except TacticError as exc:
                values.append(0)
                too_large = too_large or exc
        if any(v is None for v in values):
            return None
        if too_large is not None:
            raise too_large
        known = [v for v in values if v is not None]
        if kind == "zero":
            result = 0
        elif kind == "succ":
            result = known[0] + 1
        elif kind == "add":
            result = known[0] + known[1]
        else:
            result = known[0] * known[1]
        if result > MAX_NUMERAL:
            raise TacticError(f"{self.what}: value {result} exceeds the limit {MAX_NUMERAL}")
        return result

    def _closed(self, term: Term) -> int:
        v = self.value(term)
        if v is None:
            raise _Undecidable
        return v

    # --- equations -------------------------------------------------------------------

    def _trans(self, *facts: "Fact") -> "Fact":
        result = facts[0]
        for fact in facts[1:]:
            left, right = fact.prop.sides
            if left == right:
                continue
            first, second = result.prop.sides
            result = fact if first == second else self.ctx.trans(result, fact)
        return result

    def _congr(self, fact: "Fact", build: Callable[[Term], Term]) -> "Fact":
        left, right = fact.prop.sides
        if left == right:
            return self.ctx.refl(build(left))
        taken = {name for t in (build(left), right) for name in (t._names or ())}
        i = 0
        while f"_n{i}" in taken:
            i += 1
        z = Var(f"_n{i}", left.sort)
        return self.ctx.congr(fact, (z, build(z)))

    def add_right(self, x: Term, n: int) -> "Fact":
        """x + n̲ = Sⁿ(x)."""
        result = self.axiom("add_zero", x)
        for i in range(1, n + 1):
            # x + S(i-1) = S(x + (i-1)) = S(S^(i-1)(x))
            step = self.axiom("add_succ", x, self.numeral(i - 1))
            result = self._trans(step, self._congr(result, self.succ))
        return result

    def mul_values(self, a: int, b: int) -> "Fact":
        """a̲ · b̲ = (a·b)̲."""
        na = self.numeral(a)
        result = self.axiom("mul_zero", na)
        for i in range(1, b + 1):
            # a·S(i-1) = a·(i-1) + a = a(i-1) + a = a·i
            step = self.axiom("mul_succ", na, self.numeral(i - 1))
            inner = self._congr(result, lambda z: self.add(z, na))
            result = self._trans(step, inner, self.add_right(self.numeral(a * (i - 1)), a))
        return result

    def eval(self, term: Term) -> "Fact":
        """t = v(t)̲ for a closed term t."""
        kind, args = classify(term)
        if kind == "zero":
            return self.ctx.refl(term)
        if kind == "succ":
            return self._congr(self.eval(args[0]), self.succ)
        if kind in ("add", "mul"):
            a, b = args
            fa, fb = self.eval(a), self.eval(b)
            na = fa.prop.sides[1]
            op = self.add if kind == "add" else self.mul
            both = self._trans(
                self._congr(fa, lambda z: op(z, b)), self._congr(fb, lambda z: op(na, z))
            )
            va, vb = self._closed(a), self._closed(b)
            last = self.add_right(na, vb) if kind == "add" else self.mul_values(va, vb)
            return self._trans(both, last)
        raise TacticError(f"{self.what}: {term} is not a closed natural-number term")

    def prove_eq(self, t: Term, u: Term) -> "Fact":
        """t = u for closed terms of equal value."""
        if t == u:
            return self.ctx.refl(t)
        return self._trans(self.eval(t), self.ctx.symm(self.eval(u)))

    def peel(self, fact: "Fact", count: int) -> "Fact":
        """From Sᶜ(p) = Sᶜ(q) derive p = q (count applications of succ_inj)."""
        for _ in range(count):
            left, right = fact.prop.sides
            fact = self.ctx.mp(
                self.axiom("succ_inj", classify(left)[1][0], classify(right)[1][0]), fact
            )
        return fact

    def refute_numerals(self, fact: "Fact") -> "Fact":
        """⊥ from Sᵃ(p) = Sᵇ(q) where one side ends in zero after peeling."""
        while True:
            left, right = fact.prop.sides
            kl, kr = classify(left)[0], classify(right)[0]
            if kl == "succ" and kr == "succ":
                fact = self.peel(fact, 1)
            elif kl == "succ":
                return self.ctx.mp(self.axiom("succ_ne_zero", classify(left)[1][0]), fact)
            elif kr == "succ":
                symm = self.ctx.symm(fact)
                return self.ctx.mp(self.axiom("succ_ne_zero", classify(right)[1][0]), symm)
            else:  # pragma: no cover - callers check the values first
                raise AssertionError(fact.prop)

    def refute_eq(self, fact: "Fact") -> "Fact":
        """⊥ from t = u for closed terms of different values."""
        t, u = fact.prop.sides
        numerals = self._trans(self.ctx.symm(self.eval(t)), fact, self.eval(u))
        return self.refute_numerals(numerals)

    # --- the decidable fragment D ------------------------------------------------------

    def _bounded(self, prop: Prop) -> tuple[str, Term, Term]:
        """("le" | "dvd", a, b) for ∃k. a + k = b or ∃k. a · k = b with a, b closed."""
        if prop.var.sort.name != NAT or prop.body.tag != "eq":
            raise _Undecidable
        left, b = prop.body.sides
        kind, args = classify(left)
        if kind not in ("add", "mul") or args[1] != prop.var:
            raise _Undecidable
        a = args[0]
        self._closed(a)
        self._closed(b)
        return ("le" if kind == "add" else "dvd"), a, b

    def truth(self, prop: Prop) -> bool:
        tag = prop.tag
        if tag == "false":
            return False
        if tag == "eq":
            t, u = prop.sides
            return self._closed(t) == self._closed(u)
        if tag == "and":
            return self.truth(prop.left) and self.truth(prop.right)
        if tag == "or":
            return self.truth(prop.left) or self.truth(prop.right)
        if tag == "imp":
            return not self.truth(prop.left) or self.truth(prop.right)
        if tag == "exists":
            kind, a, b = self._bounded(prop)
            va, vb = self._closed(a), self._closed(b)
            if kind == "le":
                return va <= vb
            return vb == 0 if va == 0 else vb % va == 0
        raise _Undecidable

    def decidable(self, prop: Prop) -> bool | None:
        """The truth value of a closed proposition in D, or None outside D."""
        if prop.free_vars():
            return None
        try:
            return self.truth(prop)
        except _Undecidable:
            return None

    def prove_goal(self) -> None:
        """Close the current goal, a true proposition in D."""
        ctx = self.ctx
        target = ctx.goals[0].target
        tag = target.tag
        if tag == "eq":
            ctx.exact(self.prove_eq(*target.sides))
        elif tag == "and":
            ctx.split()
            for _ in range(2):
                with ctx.focus():
                    self.prove_goal()
        elif tag == "or":
            if self.truth(target.left):
                ctx.left()
            else:
                ctx.right()
            self.prove_goal()
        elif tag == "imp":
            premise = target.left
            h = ctx.intro()
            if self.truth(premise):
                self.prove_goal()
            else:
                self.refute_goal(h)
        elif tag == "exists":
            kind, a, b = self._bounded(target)
            va, vb = self._closed(a), self._closed(b)
            if kind == "le":
                witness = vb - va
            else:
                witness = 0 if va == 0 else vb // va
            ctx.exists(self.numeral(witness))
            self.prove_goal()
        else:  # pragma: no cover - ⊥ is never true
            raise AssertionError(target)

    def refute_goal(self, fact: "Fact") -> None:
        """Close the current goal from a proof of a false proposition in D."""
        ctx = self.ctx
        prop = fact.prop
        tag = prop.tag
        if tag == "false":
            self._close_with(fact)
        elif tag == "eq":
            self._close_with(self.refute_eq(fact))
        elif tag == "and":
            part = ctx.and_left(fact) if not self.truth(prop.left) else ctx.and_right(fact)
            self.refute_goal(part)
        elif tag == "or":
            left, right = ctx.cases(fact)
            with ctx.focus():
                self.refute_goal(left)
            with ctx.focus():
                self.refute_goal(right)
        elif tag == "imp":  # A true and B false
            premise = ctx.have(prop.left)
            with ctx.focus():
                self.prove_goal()
            self.refute_goal(ctx.mp(fact, premise))
        elif tag == "exists":
            kind, a, b = self._bounded(prop)
            va, vb = self._closed(a), self._closed(b)
            k, hk = ctx.obtain(fact)
            # a ∘ k = b  ⟶  a̲ ∘ k = b̲
            op = self.add if kind == "le" else self.mul
            ea = self._congr(self.eval(a), lambda z: op(z, k))
            hk = self._trans(self.ctx.symm(ea), hk, self.eval(b))
            if kind == "le":  # a̲ + k = Sᵃ(k), and a > b
                shifted = self._trans(self.ctx.symm(self.shift(va, k)), hk)
                self._close_with(self.refute_numerals(shifted))
                return
            lemma = ctx.have(self._never(va, vb))
            with ctx.focus():
                self._prove_never(va, vb)
            self._close_with(ctx.mp(ctx.spec(lemma, k), hk))
        else:  # pragma: no cover
            raise _Undecidable

    def _close_with(self, bottom: "Fact") -> None:
        ctx = self.ctx
        target = ctx.goals[0].target
        ctx.exact(bottom if target == Falsehood else ctx.absurd(bottom, target))

    def shift(self, a: int, k: Term) -> "Fact":
        """a̲ + k = Sᵃ(k), by zero_add and a uses of succ_add."""
        result = self.axiom("zero_add", k)
        for i in range(1, a + 1):
            # S(i-1) + k = S((i-1) + k) = S(S^(i-1)(k))
            step = self.axiom("succ_add", self.numeral(i - 1), k)
            result = self._trans(step, self._congr(result, self.succ))
        return result

    def _never(self, a: int, b: int) -> Prop:
        """∀k. ¬(a̲ · k = b̲)."""
        k = Var("k", self.zero().sort)
        return ForAll(k, Not(Eq(self.mul(self.numeral(a), k), self.numeral(b))))

    def _prove_never(self, a: int, b: int) -> None:
        """Prove the current goal _never(a, b), a ∤ b, by induction on k, recursing on b."""
        ctx = self.ctx
        na = self.numeral(a)
        ctx.induction()
        with ctx.focus():  # a ∘ 0 = b is a false closed equation
            h = ctx.intro()
            ctx.exact(self.refute_eq(h))
        with ctx.focus():
            k = ctx.intro()
            ih = ctx.intro()
            h = ctx.intro()
            # a · S(k) = a · k + a = Sᵃ(a · k)
            x = self.mul(na, k)
            expanded = self._trans(self.axiom("mul_succ", na, k), self.add_right(x, a))
            grown = a
            equation = self._trans(self.ctx.symm(expanded), h)  # Sᵃ(x) = b̲
            if grown > b:
                ctx.exact(self.refute_numerals(equation))
                return
            rest = self.peel(equation, grown)  # x = (b - grown)̲
            if grown == 0:  # a = 0 in a · k: the induction hypothesis refutes it
                ctx.exact(ctx.mp(ih, rest))
                return
            lemma = ctx.have(self._never(a, b - grown))
            with ctx.focus():
                self._prove_never(a, b - grown)
            ctx.exact(ctx.mp(ctx.spec(lemma, k), rest))

    # --- interval_cases -------------------------------------------------------------

    def interval_cases(self, fact: "Fact") -> int:
        ctx = self.ctx
        goal = ctx._current()
        shape = self._interval_shape(fact.prop)
        if shape is None:
            raise TacticError(f"interval_cases needs le(x, t) or lt(x, t), got {fact.prop}")
        strict, x, bound = shape
        if x.key not in {v.key for v in goal.variables}:
            raise TacticError(f"interval_cases: {x} is not a variable of the current goal")
        n = self.value(bound)
        if n is None:
            raise TacticError(f"interval_cases: the bound {bound} is not a closed term")
        if n - strict + 1 > MAX_CASES:
            raise TacticError(
                f"interval_cases: {n - strict + 1} cases exceed the limit {MAX_CASES}"
            )
        original = len(goal.context)
        if bound != self.numeral(n):  # write the bound as a numeral
            fact = ctx.subst(self.eval(bound), fact)
        if strict:  # S(x) ≤ n̲
            if n == 0:
                self._close_with(ctx.mp(self.order("not_succ_le_zero", x), fact))
                return 0
            fact = ctx.mp(self.order("le_of_succ_le_succ", x, self.numeral(n - 1)), fact)
            n -= 1
        cases = ctx.have(self._disjunction(x, n))
        with ctx.focus():
            self._prove_disjunction(fact, x, n)
        # On a private level, split x = 0 ∨ … ∨ x = n (nested to the left) into the
        # goals for x = 0, 1, …, n in this order; each case hypothesis comes last.
        current = ctx._current()
        ctx._stack[-1].pop(0)
        ctx._stack.append([current])
        for _ in range(n):
            cases, _ = ctx.cases(cases)
        equations = [self._last_hypothesis(g) for g in ctx._stack[-1]]
        for equation in equations:
            self._substitute(equation, x, original)
            ctx._stack[-1].append(ctx._stack[-1].pop(0))
        produced = ctx._stack.pop()
        ctx._stack[-1][0:0] = produced
        return n + 1

    @staticmethod
    def _interval_shape(prop: Prop) -> tuple[bool, Term, Term] | None:
        """(strict, x, t) for le(x, t) or lt(x, t) with x a variable."""
        if prop.tag != "exists" or prop.var.sort.name != NAT or prop.body.tag != "eq":
            return None
        left, bound = prop.body.sides
        kind, args = classify(left)
        if kind != "add" or args[1] != prop.var:
            return None
        lhs = args[0]
        if prop.var.key in lhs.free_vars() or prop.var.key in bound.free_vars():
            return None  # e.g. ∃k. k + k = 2 is not le(k, 2)
        if lhs.is_var:
            return False, lhs, bound
        inner_kind, inner = classify(lhs)
        if inner_kind == "succ" and inner[0].is_var:
            return True, inner[0], bound
        return None

    @staticmethod
    def _last_hypothesis(goal: Any) -> "Fact":
        from axiomweave.language.proof import Fact, _hyp

        name, prop = goal.context[-1]
        return Fact(prop, _hyp(name), goal.names)

    def _substitute(self, equation: "Fact", x: Term, original: int) -> None:
        """In the current goal, add a copy of each of the first `original` hypotheses
        that mentions x, with x replaced by the value; then replace x in the target."""
        from axiomweave.language.proof import Fact, _hyp

        ctx = self.ctx
        goal = ctx._current()
        for name, prop in goal.context[:original]:
            if x.key not in prop.free_vars():
                continue
            copy = ctx.subst(equation, Fact(prop, _hyp(name), ctx._current().names))
            ctx.have(copy.prop)
            with ctx.focus():
                ctx.exact(copy)
        if x.key in ctx.goals[0].target.free_vars():
            ctx.rewrite(equation)

    def _disjunction(self, x: Term, n: int) -> Prop:
        """x = 0 ∨ x = 1 ∨ … ∨ x = n, nested to the left."""
        result = Eq(x, self.numeral(0))
        for i in range(1, n + 1):
            result = Or(result, Eq(x, self.numeral(i)))
        return result

    def _prove_disjunction(self, fact: "Fact", x: Term, n: int) -> None:
        """Close the current goal _disjunction(x, n) from fact : le(x, n̲)."""
        ctx = self.ctx
        if n == 0:  # x ≤ 0 and 0 ≤ x
            antisymm = ctx.mp(self.order("le_antisymm", x, self.zero()), fact)
            ctx.exact(ctx.mp(antisymm, self.order("le_zero", x)))
            return
        split = ctx.mp(self.order("le_lt_or_eq", x, self.numeral(n)), fact)
        below, at = ctx.cases(split)
        with ctx.focus():  # S(x) ≤ S(n - 1) gives x ≤ n - 1
            ctx.left()
            smaller = ctx.mp(self.order("le_of_succ_le_succ", x, self.numeral(n - 1)), below)
            self._prove_disjunction(smaller, x, n - 1)
        with ctx.focus():
            ctx.right()
            ctx.exact(at)
