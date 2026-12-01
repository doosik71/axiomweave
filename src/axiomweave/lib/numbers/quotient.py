"""Number types as classes of representatives (logic-spec §19.8, language-spec §20).

`Int` and `Rat` are type definitions whose elements are written `mk(r̄)` for
representatives r̄: every element is one (`surj`), and `mk(r̄) = mk(s̄)` is decided by a
relation on representatives (`mk_eq`). A `Quotient` records these and builds the rest
from them:

- `lift` defines an operation from a function on representatives that respects the
  relation, without choosing representatives: the class of the result is described by
  an existential over the representatives of the arguments, the lifting law T4 makes
  it a function, and a constant specification names it. The theorem `<op>_mk` then
  says op(mk r̄, …) = mk(f(r̄, …)).
- `reduce_eq` proves an equation by writing every atom as mk(r̄), pushing mk through
  the operations, and proving the relation between the representatives.
- `ring_eq` proves a commutative ring identity with the semiring normalizer of
  `axiomweave.language.ring` and the decomposition t = t⁺ + (−t⁻) into terms without
  negation.

Everything here is a proof-building helper: the kernel checks each step.
"""

from collections.abc import Callable, Sequence
from typing import Any

from axiomweave import Eq, Exists, ForAll, Fun, Lam, Prop, Term, Theory, Var
from axiomweave.core.expressions import Sort
from axiomweave.errors import TacticError
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.language.ring import Algebra, prove_equal
from axiomweave.language.theory import Specification, Theorem
from axiomweave.language.typedef import TypeDef


def as_term(value: object) -> Term:
    """`value` as a Term (constants applied to terms return Term | Prop)."""
    assert isinstance(value, Term)
    return value


def as_prop(value: object) -> Prop:
    """`value` as a Prop (relations applied to terms return Term | Prop)."""
    assert isinstance(value, Prop)
    return value


def app_of(term: Term, const: Any) -> tuple[Term, ...] | None:
    """The arguments of `term` if it is const(…), else None."""
    node = term._node
    if node[0] == "app" and node[1].name == const.name:
        return tuple(node[2])
    return None


def conj(parts: Sequence[Prop]) -> Prop:
    """A₁ ∧ (A₂ ∧ (… ∧ Aₙ))."""
    result = parts[-1]
    for part in reversed(parts[:-1]):
        result = part & result
    return result


def split_conj(ctx: ProofContext, fact: Fact, count: int) -> list[Fact]:
    """The `count` parts of a right-nested conjunction."""
    parts = []
    for _ in range(count - 1):
        parts.append(ctx.and_left(fact))
        fact = ctx.and_right(fact)
    parts.append(fact)
    return parts


class Fresh:
    """The first of `_q0`, `_q1`, … free in none of the given terms, for congruence
    contexts (chosen from the terms only, so certificates are reproducible)."""

    def __call__(self, sort: Sort, *terms: Term) -> Term:
        taken = {name for t in terms for name, _ in t.free_vars()}
        i = 0
        while f"_q{i}" in taken:
            i += 1
        return Var(f"_q{i}", sort)


_fresh = Fresh()


def congr_args(ctx: ProofContext, head: Any, args: Sequence[Term], facts: Sequence[Fact]) -> Fact:
    """head(a₁, …, aₙ) = head(b₁, …, bₙ) from facts aᵢ = bᵢ."""
    current = list(args)
    result = ctx.refl(head(*current))
    for i, fact in enumerate(facts):
        left, right = fact.prop.sides
        if left == right:
            continue
        z = _fresh(left.sort, *current, right)
        context = head(*current[:i], z, *current[i + 1 :])
        result = ctx.trans(result, ctx.congr(fact, (z, context)))
        current[i] = right
    return result


def chain(ctx: ProofContext, *facts: Fact) -> Fact:
    """t₀ = tₙ from t₀ = t₁, …, tₙ₋₁ = tₙ (skipping reflexive steps)."""
    result = facts[0]
    for fact in facts[1:]:
        left, right = fact.prop.sides
        if left == right:
            continue
        first, second = result.prop.sides
        result = fact if first == second else ctx.trans(result, fact)
    return result


class Quotient:
    """A type definition T with mk : S₁ → … → Sₘ → T, `surj` (∀x. ∃r̄. x = mk r̄) and
    `mk_eq` (∀r̄ s̄. mk r̄ = mk s̄ ↔ R(r̄, s̄)); `base` proves R(r̄, s̄) for given
    representatives (it may fail). `direct`, if given, may prove mk r̄ = mk s̄ more
    cheaply (or return None), e.g. componentwise when the representatives are equal."""

    def __init__(
        self,
        thy: Theory,
        typedef: TypeDef,
        mk: Any,
        params: Sequence[Sort],
        surj: Theorem,
        mk_eq: Theorem,
        base: Callable[[ProofContext, Sequence[Term], Sequence[Term]], Fact],
        direct: Callable[[ProofContext, Sequence[Term], Sequence[Term]], Fact | None] | None = None,
    ) -> None:
        self.thy = thy
        self.typedef = typedef
        self.mk = mk
        self.params = tuple(params)
        self.surj = surj
        self.mk_eq = mk_eq
        self.base = base
        self.direct = direct
        self.ops: dict[str, tuple[Any, Theorem, Callable[..., tuple[Term, ...]]]] = {}

    # --- representatives -------------------------------------------------------------

    def reps(self, prefix: str) -> list[Term]:
        return [Var(f"{prefix}{i + 1}", sort) for i, sort in enumerate(self.params)]

    def obtain(self, ctx: ProofContext, t: Term) -> tuple[list[Term], Fact]:
        """Representatives r̄ and a fact t = mk r̄ (adds them to the current goal)."""
        fact = ctx.spec(ctx.thm(self.surj), t)
        found = []
        for _ in self.params:
            r, fact = ctx.obtain(fact)
            found.append(r)
        return found, fact

    def mk_iff(self, ctx: ProofContext, r: Sequence[Term], s: Sequence[Term]) -> Fact:
        return ctx.spec(ctx.thm(self.mk_eq), *r, *s)

    def mk_eq_of(self, ctx: ProofContext, r: Sequence[Term], s: Sequence[Term], rel: Fact) -> Fact:
        """mk r̄ = mk s̄ from R(r̄, s̄)."""
        return ctx.mp(ctx.and_right(self.mk_iff(ctx, r, s)), rel)

    def rel_of(self, ctx: ProofContext, r: Sequence[Term], s: Sequence[Term], eq: Fact) -> Fact:
        """R(r̄, s̄) from mk r̄ = mk s̄."""
        return ctx.mp(ctx.and_left(self.mk_iff(ctx, r, s)), eq)

    # --- lifting operations ------------------------------------------------------------

    def respects(self, arity: int, f: Callable[..., tuple[Term, ...]]) -> Prop:
        """∀r̄₁ … r̄ₖ s̄₁ … s̄ₖ. mk r̄₁ = mk s̄₁ → … → mk f(r̄) = mk f(s̄)."""
        rs = [self.reps(f"r{i + 1}_") for i in range(arity)]
        ss = [self.reps(f"s{i + 1}_") for i in range(arity)]
        body: Prop = Eq(self.mk(*f(*rs)), self.mk(*f(*ss)))
        for r, s in reversed(list(zip(rs, ss, strict=True))):
            body = Eq(self.mk(*r), self.mk(*s)) >> body
        return ForAll([v for r in rs for v in r] + [v for s in ss for v in s], body)

    def _class(self, f: Callable[..., tuple[Term, ...]], xs: Sequence[Term]) -> Term:
        """λē. ∃w̄. x₁ = mk w̄₁ ∧ … ∧ rep(mk f(w̄))(ē), the class of op(x̄)."""
        domain = _domain(self.typedef)
        es = [Var(f"e{i + 1}", sort) for i, sort in enumerate(domain)]
        ws = [self.reps(f"w{i + 1}_") for i in range(len(xs))]
        parts: list[Prop] = [Eq(x, self.mk(*w)) for x, w in zip(xs, ws, strict=True)]
        inner = self.typedef.rep(self.mk(*f(*ws)))(*es)
        parts.append(inner)
        return Lam(es, Exists([v for w in ws for v in w], conj(parts)))

    def lift(
        self, name: str, arity: int, f: Callable[..., tuple[Term, ...]], respects: Theorem
    ) -> tuple[Any, Theorem]:
        """Define the operation `name` from f (with its respect theorem); return the
        constant and the theorem `<name>_mk`: name(mk r̄₁, …) = mk f(r̄₁, …)."""
        thy, T, q = self.thy, self.typedef, self
        sort = Fun(*([T] * arity), T)
        xs = [Var(f"x{i + 1}", T) for i in range(arity)]
        rs = [self.reps(f"r{i + 1}_") for i in range(arity)]
        flat = [v for r in rs for v in r]

        def class_statement() -> Prop:
            return ForAll(flat, Eq(q._class(f, [q.mk(*r) for r in rs]), T.rep(q.mk(*f(*rs)))))

        class_statement.__name__ = f"{name}_class"
        class_thm = thy.theorem(class_statement)

        @thy.proof(class_thm)
        def _prove_class(ctx: ProofContext) -> None:
            r0 = [[ctx.intro() for _ in q.params] for _ in range(arity)]
            for i in range(len(_domain(T))):
                ctx.funext(f"e{i + 1}")
            ctx.propext()
            with ctx.focus():
                rest = ctx.intro()
                ws: list[list[Term]] = []
                for _ in range(arity):
                    w = []
                    for _ in q.params:
                        v, rest = ctx.obtain(rest)
                        w.append(v)
                    ws.append(w)
                parts = split_conj(ctx, rest, arity + 1)
                same = ctx.spec(
                    ctx.thm(respects), *[v for r in r0 for v in r], *[v for w in ws for v in w]
                )
                for part in parts[:-1]:
                    same = ctx.mp(same, part)
                ctx.exact(ctx.subst(ctx.symm(same), parts[-1]))
            with ctx.focus():
                given = ctx.intro()
                for r in r0:
                    for v in r:
                        ctx.exists(v)
                for r in r0:
                    ctx.split()
                    ctx.exact(ctx.refl(q.mk(*r)))
                ctx.exact(given)

        def exists_statement() -> Prop:
            g = Var("g", sort)
            return Exists(g, ForAll(xs, Eq(T.rep(g(*xs)), q._class(f, xs))))

        exists_statement.__name__ = f"{name}_exists"
        exists_thm = thy.theorem(exists_statement)

        @thy.proof(exists_thm)
        def _prove_exists(ctx: ProofContext) -> None:
            lift = ctx.lift(T, Lam(xs, q._class(f, xs)))
            closed = ctx.have(lift.prop.left)
            with ctx.focus():
                x0 = [ctx.intro() for _ in range(arity)]
                found = []
                for x in x0:
                    r, eq = q.obtain(ctx, x)
                    found.append(r)
                    ctx.rewrite(eq)
                law = ctx.spec(ctx.thm(class_thm), *[v for r in found for v in r])
                value = q.mk(*f(*found))
                pred = ctx.spec(ctx.thm(T.pred_law), value)
                z = Var("_c", T.over)
                ctx.exact(ctx.subst(ctx.symm(law), pred, (z, T.holds(z))))
            ctx.exact(ctx.mp(lift, closed))

        const: Specification = thy.specify(name, exists_thm)

        def mk_statement() -> Prop:
            return ForAll(flat, Eq(const(*[q.mk(*r) for r in rs]), q.mk(*f(*rs))))

        mk_statement.__name__ = f"{name}_mk"
        mk_thm = thy.theorem(mk_statement)

        @thy.proof(mk_thm)
        def _prove_mk(ctx: ProofContext) -> None:
            r0 = [[ctx.intro() for _ in q.params] for _ in range(arity)]
            args = [q.mk(*r) for r in r0]
            ctx.apply(ctx.spec(ctx.thm(T.inj_law), as_term(const(*args)), q.mk(*f(*r0))))
            law = ctx.spec(ctx.thm(const), *args)
            ctx.exact(ctx.trans(law, ctx.spec(ctx.thm(class_thm), *[v for r in r0 for v in r])))

        self.ops[const.name] = (const, mk_thm, f)
        return const, mk_thm

    # --- equations by representatives ---------------------------------------------------

    def mk_form(
        self, ctx: ProofContext, t: Term, cache: dict[Term, tuple[Fact, tuple[Term, ...]]]
    ) -> tuple[Fact, tuple[Term, ...]]:
        """A fact t = mk r̄ and r̄: atoms get representatives from `surj`."""
        if t in cache:
            return cache[t]
        args = app_of(t, self.mk)
        if args is not None:
            result: tuple[Fact, tuple[Term, ...]] = (ctx.refl(t), args)
        else:
            node = t._node
            op = self.ops.get(node[1].name) if node[0] == "app" else None
            if op is None:
                found, fact = self.obtain(ctx, t)
                result = (fact, tuple(found))
            else:
                const, mk_thm, _ = op
                parts = [self.mk_form(ctx, a, cache) for a in node[2]]
                moved = congr_args(ctx, const, node[2], [p[0] for p in parts])
                reps = [v for p in parts for v in p[1]]
                law = ctx.spec(ctx.thm(mk_thm), *reps)
                result = (chain(ctx, moved, law), tuple(law.prop.sides[1]._node[2]))
        cache[t] = result
        return result

    def reduce_eq(
        self,
        ctx: ProofContext,
        lhs: Term,
        rhs: Term,
        base: Callable[[ProofContext, Sequence[Term], Sequence[Term]], Fact] | None = None,
    ) -> Fact:
        """lhs = rhs by representatives: both sides as mk r̄ and mk s̄, then R(r̄, s̄) by
        `base` (the quotient's own by default)."""
        cache: dict[Term, tuple[Fact, tuple[Term, ...]]] = {}
        fl, r = self.mk_form(ctx, lhs, cache)
        fr, s = self.mk_form(ctx, rhs, cache)
        middle = None
        if base is None and self.direct is not None:
            middle = self.direct(ctx, r, s)
        if middle is None:
            prove = self.base if base is None else base
            middle = self.mk_eq_of(ctx, r, s, prove(ctx, r, s))
        return chain(ctx, fl, middle, ctx.symm(fr))


def _domain(typedef: TypeDef) -> tuple[Sort, ...]:
    sort = typedef.over
    domain = []
    while isinstance(sort, Fun):
        domain.append(sort.domain)
        sort = sort.codomain
    return tuple(domain)


Split = tuple[Term, Term | None, Fact]  # (t⁺, t⁻ or None, fact)


class Ring:
    """Commutative ring identities over a number type (`ring_eq`).

    A term t is decomposed as t = t⁺ + (−t⁻) with t⁺, t⁻ free of negation, using the
    theorems `dec_atom`, `dec_add`, `dec_neg`, `dec_mul` of the theory and an
    `expand` function for terms the type treats specially (an embedding of another
    number type). Then t = u follows from the semiring identity t⁺ + u⁻ = u⁺ + t⁻ and
    `dec_eq`. Subterms without negation are not decomposed (t⁻ is absent, written
    None), and when neither side has one, t = u is the semiring identity t⁺ = u⁺.
    Several `expands` are tried in order until the normal forms agree."""

    def __init__(
        self,
        prefix: str,
        algebra: Algebra,
        add: Any,
        neg: Any,
        mul: Any,
        expands: Sequence[Callable[[ProofContext, Term], Split | None]] = (),
    ) -> None:
        self.prefix = prefix
        self.algebra = algebra
        self.add, self.neg, self.mul = add, neg, mul
        self.expands = tuple(expands)
        self.expand: Callable[[ProofContext, Term], Split | None] | None = None

    def lemma(self, ctx: ProofContext, name: str, *terms: Term) -> Fact:
        fact = ctx._instance(ctx._resolve(f"{self.prefix}.{name}"), None)
        return ctx.spec(fact, *terms) if terms else fact

    def _signed(self, ctx: ProofContext, part: Split) -> tuple[Term, Term, Fact]:
        """(t⁺, t⁻, t = t⁺ + −t⁻), adding t⁻ = 0 to a part without negation."""
        plus, minus, fact = part
        if minus is not None:
            return plus, minus, fact
        return plus, self.algebra.zero, chain(ctx, fact, self.lemma(ctx, "dec_atom", plus))

    def split(self, ctx: ProofContext, t: Term) -> Split:
        """(t⁺, t⁻, fact): t = t⁺ + −t⁻, or t = t⁺ when t⁻ is None."""
        if t == self.algebra.zero or t == self.algebra.one:
            return t, None, ctx.refl(t)
        if self.expand is not None:
            expanded = self.expand(ctx, t)
            if expanded is not None:
                return expanded
        node = t._node
        if node[0] == "app" and node[1].name in (self.add.name, self.mul.name):
            a, b = node[2]
            left, right = self.split(ctx, a), self.split(ctx, b)
            if left[1] is None and right[1] is None:
                plus = node[1](left[0], right[0])
                return plus, None, congr_args(ctx, node[1], (a, b), (left[2], right[2]))
            pa, na, fa = self._signed(ctx, left)
            pb, nb, fb = self._signed(ctx, right)
            moved = congr_args(ctx, node[1], (a, b), (fa, fb))
            name = "dec_add" if node[1].name == self.add.name else "dec_mul"
            law = self.lemma(ctx, name, pa, na, pb, nb)
            plus, minus = law.prop.sides[1]._node[2]
            return plus, minus._node[2][0], chain(ctx, moved, law)
        if node[0] == "app" and node[1].name == self.neg.name:
            (a,) = node[2]
            pa, na, fa = self._signed(ctx, self.split(ctx, a))
            moved = congr_args(ctx, self.neg, (a,), (fa,))
            law = self.lemma(ctx, "dec_neg", pa, na)  # −(a + −b) = b + −a
            return na, pa, chain(ctx, moved, law)
        return t, None, ctx.refl(t)

    def ring_eq(self, ctx: ProofContext, t: Term, u: Term) -> Fact:
        """t = u for a commutative ring identity."""
        error: TacticError | None = None
        for expand in self.expands or (None,):
            self.expand = expand
            try:
                left, right = self.split(ctx, t), self.split(ctx, u)
                if left[1] is None and right[1] is None:
                    semiring = prove_equal(ctx, left[0], right[0], self.algebra)
                    return chain(ctx, left[2], semiring, ctx.symm(right[2]))
                pt, nt, ft = self._signed(ctx, left)
                pu, nu, fu = self._signed(ctx, right)
                semiring = prove_equal(ctx, self.add(pt, nu), self.add(pu, nt), self.algebra)
            except TacticError as exc:
                error = exc
                continue
            finally:
                self.expand = None
            middle = ctx.mp(self.lemma(ctx, "dec_eq", pt, nt, pu, nu), semiring)
            return chain(ctx, ft, middle, ctx.symm(fu))
        raise TacticError(f"ring_eq: {t} = {u} is not a ring identity ({error})")

    def linear(
        self, ctx: ProofContext, lhs: Term, rhs: Term, facts: Sequence[tuple[Fact, Term]]
    ) -> Fact:
        """lhs = rhs from facts sₖ = tₖ when lhs − rhs = Σ cₖ·(sₖ − tₖ) is a ring identity:
        lhs + Σcₖtₖ = rhs + Σcₖsₖ by `ring_eq`, then `add_right_cancel` of the theory."""
        scaled: list[Fact] = []
        for fact, coeff in facts:
            s, t = fact.prop.sides
            z = _fresh(s.sort, coeff, s, t)
            scaled.append(ctx.congr(fact, (z, self.mul(coeff, z))))
        sums = scaled[0]
        for fact in scaled[1:]:
            (s0, _), (s1, _) = sums.prop.sides, fact.prop.sides
            sums = congr_args(ctx, self.add, (s0, s1), (sums, fact))
        s_sum, t_sum = sums.prop.sides
        identity = self.ring_eq(ctx, self.add(lhs, t_sum), self.add(rhs, s_sum))
        z = _fresh(lhs.sort, rhs, s_sum, t_sum)
        both = ctx.trans(identity, ctx.congr(sums, (z, self.add(rhs, z))))
        return ctx.mp(self.lemma(ctx, "add_right_cancel", t_sum, lhs, rhs), both)
