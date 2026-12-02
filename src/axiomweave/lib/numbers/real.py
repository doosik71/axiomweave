"""The real numbers `num.real` (M12d, logic-spec §19.8, language-spec §21).

`Real` is the type of Dedekind cuts: lower sets of rational numbers C : Rat → Prop that
are non-empty, not everything, closed downwards and without a largest element. The
elements are their cuts, so operations are defined directly by the lifting law T4 and
constant specifications (no representatives and no respect lemmas). The theory imports
`classical`: totality of the order and x + (−x) = 0 use `classical.em`, and the axiom
dependencies show where.

- `mem(x, q)` is "q is in the cut of x", i.e. q < x.
- `le(x, y)` is ∀q. mem(x, q) → mem(y, q); `lt(x, y)` is ∃q. mem(y, q) ∧ ¬mem(x, q).
- `of_rat(a)` is the cut {q | q < a}; `zero`, `one` are of_rat(0), of_rat(1).
- `lub_exists`: a non-empty set of reals bounded above has a least upper bound (the union
  of the cuts). It is a theorem; no supremum function is defined (language-spec §21).
"""

from collections.abc import Callable, Sequence
from fractions import Fraction
from typing import Any

from axiomweave import Eq, Exists, ForAll, Fun, Iff, Lam, Prop, Term, Theory, Var
from axiomweave.errors import AxwTypeError, TacticError
from axiomweave.language.notation import register, typeset, view_of
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.language.ring import Algebra, prove_equal
from axiomweave.lib.arithmetic.peano import Nat
from axiomweave.lib.arithmetic.peano import zero as nzero
from axiomweave.lib.logic.classical import P as EM_P
from axiomweave.lib.logic.classical import classical, em
from axiomweave.lib.numbers import rational as R
from axiomweave.lib.numbers.quotient import (
    Fresh,
    Ring,
    app_of,
    as_prop,
    as_term,
    chain,
    congr_args,
    conj,
    split_conj,
)
from axiomweave.lib.numbers.rational import Rat

real = Theory("num.real", imports=[R.rational, classical])

Cut = Fun(Rat, Prop)
C = Var("C", Cut)
q, r = Var("q", Rat), Var("r", Rat)


def is_cut(c: Term) -> Prop:
    nonempty = Exists(q, as_prop(c(q)))
    proper = Exists(q, ~as_prop(c(q)))
    down = ForAll([q, r], as_prop(c(r)) >> (R.lt(q, r) >> as_prop(c(q))))
    open_ = ForAll(q, as_prop(c(q)) >> Exists(r, as_prop(c(r)) & R.lt(q, r)))
    return nonempty & (proper & (down & open_))


Real = real.typedef("Real", Cut, Lam(C, is_cut(C)))
x, y, z = (Var(name, Real) for name in "xyz")
a, b, c = (Var(name, Rat) for name in "abc")


def mem(t: Term, value: Term) -> Prop:
    """value is in the cut of t (value < t)."""
    return as_prop(Real.rep(t)(value))


def _check(*terms: Term) -> None:
    for t in terms:
        if not isinstance(t, Term) or t.sort != Real:
            raise AxwTypeError(f"expected terms of sort Real, got {t!r}")


def _rat_var(base: str, *avoid: Term) -> Term:
    taken = {name for t in avoid for name, _ in t.free_vars()}
    name, i = base, 0
    while name in taken:
        i += 1
        name = f"{base}{i}"
    return Var(name, Rat)


def le(s: Term, t: Term) -> Prop:
    """s ≤ t: the cut of s is contained in the cut of t."""
    _check(s, t)
    v = _rat_var("q", s, t)
    return ForAll(v, mem(s, v) >> mem(t, v))


def lt(s: Term, t: Term) -> Prop:
    """s < t: some rational is in the cut of t but not in that of s."""
    _check(s, t)
    v = _rat_var("q", s, t)
    return Exists(v, mem(t, v) & ~mem(s, v))


def em_cases(ctx: ProofContext, prop: Prop) -> tuple[Fact, Fact]:
    """Split the goal on prop ∨ ¬prop (classical.em)."""
    return ctx.cases(ctx.thm(em, {EM_P: prop}))


def _lt_rewrite(ctx: ProofContext, fact: Fact, left: Term, right: Term) -> Fact:
    """R.lt(left, right) from fact : R.lt(l, r) when left = l and right = r are ring
    identities."""
    w = Var("_w", Rat)
    old_left, old_right = _lt_sides(fact.prop)
    moved = fact
    if old_left != left:
        moved = ctx.subst(R.ring_eq(ctx, old_left, left), moved, (w, R.lt(w, old_right)))
    if old_right != right:
        moved = ctx.subst(R.ring_eq(ctx, old_right, right), moved, (w, R.lt(left, w)))
    return moved


def _lt_sides(prop: Prop) -> tuple[Term, Term]:
    """(a, b) of R.lt(a, b) = ∃m n. a + mk(S m, n) = b."""
    body = prop
    while body.tag == "exists":
        body = body.body
    lhs, rhs = body.sides
    return lhs._node[2][0], rhs


def _rlt(ctx: ProofContext, handle: Any, *terms: Term) -> Fact:
    return ctx.spec(ctx.thm(handle), *terms)


def _mp(ctx: ProofContext, fact: Fact, *args: Fact) -> Fact:
    for arg in args:
        fact = ctx.mp(fact, arg)
    return fact


# --- the cut properties ---------------------------------------------------------------


def _cut_part(index: int) -> Callable[[ProofContext, Term], Fact]:
    def part(ctx: ProofContext, t: Term) -> Fact:
        return split_conj(ctx, ctx.spec(ctx.thm(Real.pred_law), t), 4)[index]

    return part


@real.theorem
def cut_nonempty() -> Prop:
    return ForAll(x, Exists(q, mem(x, q)))


@real.theorem
def cut_proper() -> Prop:
    return ForAll(x, Exists(q, ~mem(x, q)))


@real.theorem
def cut_down() -> Prop:
    return ForAll([x, q, r], mem(x, r) >> (R.lt(q, r) >> mem(x, q)))


@real.theorem
def cut_open() -> Prop:
    return ForAll([x, q], mem(x, q) >> Exists(r, mem(x, r) & R.lt(q, r)))


for _index, _handle in enumerate((cut_nonempty, cut_proper, cut_down, cut_open)):

    def _prove_part(ctx: ProofContext, index: int = _index) -> None:
        t = ctx.intro()
        fact = _cut_part(index)(ctx, t)
        if index >= 2:
            fact_vars = [ctx.intro() for _ in range(2 if index == 2 else 1)]
            ctx.exact(ctx.spec(fact, *fact_vars))
        else:
            ctx.exact(fact)

    real.proof(_handle)(_prove_part)


@real.theorem
def below_of_out() -> Prop:
    """Every element of a cut is below every rational outside it."""
    return ForAll([x, a, b], mem(x, a) >> (~mem(x, b) >> R.lt(a, b)))


@real.proof(below_of_out)
def _prove_below_of_out(ctx: ProofContext) -> None:
    x0, a0, b0 = ctx.intro(), ctx.intro(), ctx.intro()
    inside, outside = ctx.intro(), ctx.intro()
    below, above = ctx.cases(_rlt(ctx, R.lt_or_le, a0, b0))
    with ctx.focus():
        ctx.exact(below)
    with ctx.focus():
        ctx.exfalso()
        smaller, same = ctx.cases(ctx.mp(_rlt(ctx, R.le_lt_or_eq, b0, a0), above))
        with ctx.focus():
            ctx.exact(ctx.mp(outside, _mp(ctx, _rlt(ctx, cut_down, x0, b0, a0), inside, smaller)))
        with ctx.focus():
            ctx.exact(ctx.mp(outside, ctx.subst(ctx.symm(same), inside)))


@real.theorem
def ext() -> Prop:
    """Reals with the same cut are equal."""
    return ForAll([x, y], ForAll(q, Iff(mem(x, q), mem(y, q))) >> Eq(x, y))


@real.proof(ext)
def _prove_ext(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    same = ctx.intro()
    ctx.apply(ctx.spec(ctx.thm(Real.inj_law), x0, y0))
    q0 = ctx.funext("q")
    ctx.propext()
    ctx.exact(ctx.and_left(ctx.spec(same, q0)))
    ctx.exact(ctx.and_right(ctx.spec(same, q0)))


def _by_ext(ctx: ProofContext, s: Term, t: Term) -> tuple[Term, None]:
    """Reduce the goal s = t to ∀q. mem(s, q) ↔ mem(t, q); intro q and split."""
    ctx.apply(ctx.spec(ctx.thm(ext), s, t))
    q0 = ctx.intro()
    ctx.split()
    return q0, None


# --- operations by T4 ---------------------------------------------------------------------


def _define(
    name: str,
    count: int,
    cut: Callable[..., Term],
    closure: Callable[..., None],
) -> tuple[Any, Any]:
    """The operation `name` with cut(x̄) as the cut of its value; `closure(ctx, *xs)` proves
    that cut(xs) is a cut. Returns the constant and ∀x̄ q. mem(op x̄, q) ↔ cut(x̄)(q)."""
    xs = [Var(n, Rat if name == "of_rat" else Real) for n in "xyz"[:count]]
    domain = [v.sort for v in xs]
    sort = Fun(*domain, Real)

    def exists_statement() -> Prop:
        g = Var("g", sort)
        return Exists(g, ForAll(xs, Eq(Real.rep(g(*xs)), cut(*xs))))

    exists_statement.__name__ = f"{name}_exists"
    handle = real.theorem(exists_statement)

    @real.proof(handle)
    def _prove_exists(ctx: ProofContext) -> None:
        lift = ctx.lift(Real, Lam(xs, cut(*xs)))
        closed = ctx.have(lift.prop.left)
        with ctx.focus():
            values = [ctx.intro() for _ in xs]
            ctx.split()  # the closure splits the rest after each part
            closure(ctx, *values)
        ctx.exact(ctx.mp(lift, closed))

    const = real.specify(name, handle)

    def mem_statement() -> Prop:
        return ForAll([*xs, q], Iff(mem(as_term(const(*xs)), q), as_prop(cut(*xs)(q))))

    mem_statement.__name__ = f"mem_{name}"
    mem_thm = real.theorem(mem_statement)

    @real.proof(mem_thm)
    def _prove_mem(ctx: ProofContext) -> None:
        values = [ctx.intro() for _ in xs]
        q0 = ctx.intro()
        law = ctx.spec(ctx.thm(const), *values)
        w = Var("_c", Cut)
        ctx.split()
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(ctx.subst(law, h, (w, as_prop(w(q0)))))
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(ctx.subst(ctx.symm(law), h, (w, as_prop(w(q0)))))

    return const, mem_thm


def _iff(ctx: ProofContext, handle: Any, *terms: Term) -> tuple[Fact, Fact]:
    both = ctx.spec(ctx.thm(handle), *terms)
    return ctx.and_left(both), ctx.and_right(both)


def _into(ctx: ProofContext, handle: Any, *terms: Term) -> Fact:
    """The ← half of a membership lemma: cut(…)(q) → mem(op …, q)."""
    return _iff(ctx, handle, *terms)[1]


def _out(ctx: ProofContext, handle: Any, *terms: Term) -> Fact:
    """The → half of a membership lemma."""
    return _iff(ctx, handle, *terms)[0]


# the embedding of the rationals: the cut {q | q < a}


def _of_rat_cut(t: Term) -> Term:
    v = _rat_var("q", t)
    return Lam(v, R.lt(v, t))


def _below(ctx: ProofContext, t: Term) -> Fact:
    """t − 1 < t."""
    return ctx.mp(_rlt(ctx, R.sub_lt_self, t, R.one), ctx.thm(R.zero_lt_one))


def _of_rat_closure(ctx: ProofContext, a0: Term) -> None:
    ctx.exists(R.sub(a0, R.one))
    ctx.exact(_below(ctx, a0))
    ctx.split()
    ctx.exists(a0)
    ctx.exact(_rlt(ctx, R.lt_irrefl, a0))
    ctx.split()
    q0, r0 = ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    ctx.exact(_mp(ctx, _rlt(ctx, R.lt_trans, q0, r0, a0), h2, h1))
    q0 = ctx.intro()
    h = ctx.intro()
    ctx.exists(R.mid(q0, a0))
    ctx.split()
    ctx.exact(ctx.mp(_rlt(ctx, R.mid_lt, q0, a0), h))
    ctx.exact(ctx.mp(_rlt(ctx, R.mid_gt, q0, a0), h))


of_rat, mem_of_rat = _define("of_rat", 1, _of_rat_cut, _of_rat_closure)

zero: Term = of_rat(R.zero)
one: Term = of_rat(R.one)


# addition: {q | ∃a b. a ∈ x ∧ b ∈ y ∧ q < a + b}


def _add_cut(s: Term, t: Term) -> Term:
    v = _rat_var("q", s, t)
    a0, b0 = _rat_var("a", s, t, v), _rat_var("b", s, t, v)
    return Lam(v, Exists([a0, b0], mem(s, a0) & (mem(t, b0) & R.lt(v, R.add(a0, b0)))))


def _add_closure(ctx: ProofContext, x0: Term, y0: Term) -> None:
    a0, ha = ctx.obtain(ctx.spec(ctx.thm(cut_nonempty), x0))
    b0, hb = ctx.obtain(ctx.spec(ctx.thm(cut_nonempty), y0))
    total = R.add(a0, b0)
    ctx.exists(R.sub(total, R.one))
    ctx.exists(a0)
    ctx.exists(b0)
    ctx.exact(ctx.and_intro(ha, ctx.and_intro(hb, _below(ctx, total))))
    ctx.split()
    u0, hu = ctx.obtain(ctx.spec(ctx.thm(cut_proper), x0))
    v0, hv = ctx.obtain(ctx.spec(ctx.thm(cut_proper), y0))
    ctx.exists(R.add(u0, v0))
    h = ctx.intro()
    a1, rest = ctx.obtain(h)
    b1, rest = ctx.obtain(rest)
    in_x, rest = ctx.and_left(rest), ctx.and_right(rest)
    in_y, above = ctx.and_left(rest), ctx.and_right(rest)
    below_u = _mp(ctx, _rlt(ctx, below_of_out, x0, a1, u0), in_x, hu)
    below_v = _mp(ctx, _rlt(ctx, below_of_out, y0, b1, v0), in_y, hv)
    sums = _mp(ctx, _rlt(ctx, R.add_lt_add, a1, u0, b1, v0), below_u, below_v)
    loop = _mp(ctx, _rlt(ctx, R.lt_trans, R.add(u0, v0), R.add(a1, b1), R.add(u0, v0)), above, sums)
    ctx.exact(ctx.mp(_rlt(ctx, R.lt_irrefl, R.add(u0, v0)), loop))
    ctx.split()
    q0, r0 = ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    a1, rest = ctx.obtain(h1)
    b1, rest = ctx.obtain(rest)
    ctx.exists(a1)
    ctx.exists(b1)
    tail = ctx.and_right(rest)
    above = _mp(ctx, _rlt(ctx, R.lt_trans, q0, r0, R.add(a1, b1)), h2, ctx.and_right(tail))
    ctx.exact(ctx.and_intro(ctx.and_left(rest), ctx.and_intro(ctx.and_left(tail), above)))
    q0 = ctx.intro()
    h = ctx.intro()
    a1, rest = ctx.obtain(h)
    b1, rest = ctx.obtain(rest)
    tail = ctx.and_right(rest)
    total = R.add(a1, b1)
    below = ctx.and_right(tail)
    ctx.exists(R.mid(q0, total))
    ctx.split()
    with ctx.focus():
        ctx.exists(a1)
        ctx.exists(b1)
        upper = ctx.mp(_rlt(ctx, R.mid_lt, q0, total), below)
        ctx.exact(ctx.and_intro(ctx.and_left(rest), ctx.and_intro(ctx.and_left(tail), upper)))
    ctx.exact(ctx.mp(_rlt(ctx, R.mid_gt, q0, total), below))


add, mem_add = _define("add", 2, _add_cut, _add_closure)


# negation: {q | ∃r. 0 < r ∧ −q − r ∉ x}


def _neg_cut(s: Term) -> Term:
    v = _rat_var("q", s)
    r0 = _rat_var("r", s, v)
    return Lam(v, Exists(r0, R.lt(R.zero, r0) & ~mem(s, R.sub(R.neg(v), r0))))


def _not_mem_moved(ctx: ProofContext, s: Term, fact: Fact, old: Term, new: Term) -> Fact:
    """¬mem(s, new) from ¬mem(s, old) when old = new is a ring identity."""
    w = Var("_w", Rat)
    return ctx.subst(R.ring_eq(ctx, old, new), fact, (w, ~mem(s, w)))


def _neg_closure(ctx: ProofContext, x0: Term) -> None:
    u0, hu = ctx.obtain(ctx.spec(ctx.thm(cut_proper), x0))
    point = R.sub(R.neg(u0), R.one)
    ctx.exists(point)
    ctx.exists(R.one)
    moved = _not_mem_moved(ctx, x0, hu, u0, R.sub(R.neg(point), R.one))
    ctx.exact(ctx.and_intro(ctx.thm(R.zero_lt_one), moved))
    ctx.split()
    a0, ha = ctx.obtain(ctx.spec(ctx.thm(cut_nonempty), x0))
    ctx.exists(R.neg(a0))
    h = ctx.intro()
    r0, hr = ctx.obtain(h)
    lower = R.sub(R.neg(R.neg(a0)), r0)
    below = _lt_rewrite(ctx, ctx.mp(_rlt(ctx, R.sub_lt_self, a0, r0), ctx.and_left(hr)), lower, a0)
    ctx.exact(ctx.mp(ctx.and_right(hr), _mp(ctx, _rlt(ctx, cut_down, x0, lower, a0), ha, below)))
    ctx.split()
    q0, p0 = ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    r0, hr = ctx.obtain(h1)
    gap = R.sub(p0, q0)
    ctx.exists(R.add(r0, gap))
    positive = _mp(
        ctx,
        _rlt(ctx, R.add_pos, r0, gap),
        ctx.and_left(hr),
        ctx.mp(_out(ctx, R.sub_pos, q0, p0), h2),
    )
    old = R.sub(R.neg(p0), r0)
    moved = _not_mem_moved(ctx, x0, ctx.and_right(hr), old, R.sub(R.neg(q0), R.add(r0, gap)))
    ctx.exact(ctx.and_intro(positive, moved))
    q0 = ctx.intro()
    h = ctx.intro()
    r0, hr = ctx.obtain(h)
    small = R.half(r0)
    small_pos = ctx.mp(_rlt(ctx, R.half_pos, r0), ctx.and_left(hr))
    ctx.exists(R.add(q0, small))
    ctx.split()
    with ctx.focus():
        ctx.exists(small)
        w = Var("_w", Rat)
        halves = ctx.symm(ctx.spec(ctx.thm(R.half_add_half), r0))  # r = r/2 + r/2
        new = R.sub(R.neg(R.add(q0, small)), small)
        same = chain(
            ctx,
            ctx.congr(halves, (w, R.sub(R.neg(q0), w))),
            R.ring_eq(ctx, R.sub(R.neg(q0), R.add(small, small)), new),
        )
        moved = ctx.subst(same, ctx.and_right(hr), (w, ~mem(x0, w)))
        ctx.exact(ctx.and_intro(small_pos, moved))
    ctx.exact(ctx.mp(_rlt(ctx, R.lt_add_pos, q0, small), small_pos))


neg, mem_neg = _define("neg", 1, _neg_cut, _neg_closure)


def sub(s: Term, t: Term) -> Term:
    return add(s, neg(t))


# --- order ------------------------------------------------------------------------------


@real.theorem
def le_refl() -> Prop:
    return ForAll(x, le(x, x))


@real.proof(le_refl)
def _prove_le_refl(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.exact(ctx.intro())


@real.theorem
def le_trans() -> Prop:
    return ForAll([x, y, z], le(x, y) >> (le(y, z) >> le(x, z)))


@real.proof(le_trans)
def _prove_le_trans(ctx: ProofContext) -> None:
    for _ in range(3):
        ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    q0 = ctx.intro()
    ctx.exact(ctx.mp(ctx.spec(h2, q0), ctx.mp(ctx.spec(h1, q0), ctx.intro())))


@real.theorem
def le_antisymm() -> Prop:
    return ForAll([x, y], le(x, y) >> (le(y, x) >> Eq(x, y)))


@real.proof(le_antisymm)
def _prove_le_antisymm(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    q0, _ = _by_ext(ctx, x0, y0)
    ctx.exact(ctx.spec(h1, q0))
    ctx.exact(ctx.spec(h2, q0))


@real.theorem
def le_total() -> Prop:
    """x ≤ y or y ≤ x (uses classical.em)."""
    return ForAll([x, y], le(x, y) | le(y, x))


@real.proof(le_total)
def _prove_le_total(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    yes, no = em_cases(ctx, le(x0, y0))
    with ctx.focus():
        ctx.left()
        ctx.exact(yes)
    with ctx.focus():
        ctx.right()
        q0 = ctx.intro()
        in_y = ctx.intro()
        inside, outside = em_cases(ctx, mem(x0, q0))
        with ctx.focus():
            ctx.exact(inside)
        with ctx.focus():
            ctx.exfalso()
            below = ctx.have(le(x0, y0))
            with ctx.focus():
                p0 = ctx.intro()
                in_x = ctx.intro()
                smaller = _mp(ctx, _rlt(ctx, below_of_out, x0, p0, q0), in_x, outside)
                ctx.exact(_mp(ctx, _rlt(ctx, cut_down, y0, p0, q0), in_y, smaller))
            ctx.exact(ctx.mp(no, below))


@real.theorem
def lt_irrefl() -> Prop:
    return ForAll(x, ~lt(x, x))


@real.proof(lt_irrefl)
def _prove_lt_irrefl(ctx: ProofContext) -> None:
    ctx.intro()
    _, h = ctx.obtain(ctx.intro())
    ctx.exact(ctx.mp(ctx.and_right(h), ctx.and_left(h)))


@real.theorem
def le_of_lt() -> Prop:
    return ForAll([x, y], lt(x, y) >> le(x, y))


@real.proof(le_of_lt)
def _prove_le_of_lt(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    q0, h = ctx.obtain(ctx.intro())
    p0 = ctx.intro()
    in_x = ctx.intro()
    smaller = _mp(ctx, _rlt(ctx, below_of_out, x0, p0, q0), in_x, ctx.and_right(h))
    ctx.exact(_mp(ctx, _rlt(ctx, cut_down, y0, p0, q0), ctx.and_left(h), smaller))


@real.theorem
def lt_iff_le_ne() -> Prop:
    """x < y ↔ x ≤ y ∧ x ≠ y (the direction ← uses classical.em)."""
    return ForAll([x, y], Iff(lt(x, y), le(x, y) & ~Eq(x, y)))


@real.proof(lt_iff_le_ne)
def _prove_lt_iff_le_ne(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    ctx.split()
    with ctx.focus():
        h = ctx.intro()
        ctx.split()
        ctx.exact(ctx.mp(_rlt(ctx, le_of_lt, x0, y0), h))
        same = ctx.intro()
        ctx.exact(ctx.mp(_rlt(ctx, lt_irrefl, y0), ctx.subst(same, h)))
    with ctx.focus():
        h = ctx.intro()
        yes, no = em_cases(ctx, lt(x0, y0))
        with ctx.focus():
            ctx.exact(yes)
        with ctx.focus():
            ctx.exfalso()
            above = ctx.have(le(y0, x0))
            with ctx.focus():
                q0 = ctx.intro()
                in_y = ctx.intro()
                inside, outside = em_cases(ctx, mem(x0, q0))
                with ctx.focus():
                    ctx.exact(inside)
                with ctx.focus():
                    ctx.exfalso()
                    witness = ctx.have(lt(x0, y0))
                    with ctx.focus():
                        ctx.exists(q0)
                        ctx.exact(ctx.and_intro(in_y, outside))
                    ctx.exact(ctx.mp(no, witness))
            same = _mp(ctx, _rlt(ctx, le_antisymm, x0, y0), ctx.and_left(h), above)
            ctx.exact(ctx.mp(ctx.and_right(h), same))


@real.theorem
def add_le_add_left() -> Prop:
    return ForAll([x, y, z], le(x, y) >> le(add(z, x), add(z, y)))


@real.proof(add_le_add_left)
def _prove_add_le_add_left(ctx: ProofContext) -> None:
    x0, y0, z0 = ctx.intro(), ctx.intro(), ctx.intro()
    h = ctx.intro()
    q0 = ctx.intro()
    inside = ctx.mp(_out(ctx, mem_add, z0, x0, q0), ctx.intro())
    a0, rest = ctx.obtain(inside)
    b0, rest = ctx.obtain(rest)
    tail = ctx.and_right(rest)
    moved = ctx.mp(ctx.spec(h, b0), ctx.and_left(tail))
    ctx.apply(_into(ctx, mem_add, z0, y0, q0))
    ctx.exists(a0)
    ctx.exists(b0)
    ctx.exact(ctx.and_intro(ctx.and_left(rest), ctx.and_intro(moved, ctx.and_right(tail))))


# --- addition ---------------------------------------------------------------------------


def _shift_left(ctx: ProofContext, fact: Fact, t: Term, left: Term, right: Term) -> Fact:
    """R.lt(left, right) from fact : R.lt(l, r) by adding t on the left (t + l < t + r) and
    rewriting both sides by ring identities."""
    old_left, old_right = _lt_sides(fact.prop)
    moved = ctx.mp(_rlt(ctx, R.add_lt_add_left, old_left, old_right, t), fact)
    return _lt_rewrite(ctx, moved, left, right)


def _parts(ctx: ProofContext, fact: Fact) -> tuple[Term, Term, Fact, Fact, Fact]:
    """a, b and the three facts of ∃a b. A ∧ (B ∧ C)."""
    a0, rest = ctx.obtain(fact)
    b0, rest = ctx.obtain(rest)
    tail = ctx.and_right(rest)
    return a0, b0, ctx.and_left(rest), ctx.and_left(tail), ctx.and_right(tail)


def _into_add(
    ctx: ProofContext, s: Term, t: Term, q0: Term, a0: Term, b0: Term, facts: Sequence[Fact]
) -> None:
    """Close the goal mem(s + t, q) with witnesses a, b and their three facts."""
    ctx.apply(_into(ctx, mem_add, s, t, q0))
    ctx.exists(a0)
    ctx.exists(b0)
    first, second, third = facts
    ctx.exact(ctx.and_intro(first, ctx.and_intro(second, third)))


@real.theorem
def add_comm() -> Prop:
    return ForAll([x, y], Eq(add(x, y), add(y, x)))


@real.proof(add_comm)
def _prove_add_comm(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    q0, _ = _by_ext(ctx, add(x0, y0), add(y0, x0))
    for s, t in ((x0, y0), (y0, x0)):
        with ctx.focus():
            inside = ctx.mp(_out(ctx, mem_add, s, t, q0), ctx.intro())
            a0, b0, ha, hb, below = _parts(ctx, inside)
            swapped = _lt_rewrite(ctx, below, q0, R.add(b0, a0))
            _into_add(ctx, t, s, q0, b0, a0, (hb, ha, swapped))


@real.theorem
def add_assoc() -> Prop:
    return ForAll([x, y, z], Eq(add(add(x, y), z), add(x, add(y, z))))


@real.proof(add_assoc)
def _prove_add_assoc(ctx: ProofContext) -> None:
    x0, y0, z0 = ctx.intro(), ctx.intro(), ctx.intro()
    q0, _ = _by_ext(ctx, add(add(x0, y0), z0), add(x0, add(y0, z0)))
    with ctx.focus():
        inside = ctx.mp(_out(ctx, mem_add, add(x0, y0), z0, q0), ctx.intro())
        s0, c0, hs, hc, below = _parts(ctx, inside)  # q < s + c
        a0, b0, ha, hb, small = _parts(ctx, ctx.mp(_out(ctx, mem_add, x0, y0, s0), hs))
        bc = R.add(b0, c0)
        raised = _shift_left(ctx, small, c0, R.add(s0, c0), R.add(R.add(a0, b0), c0))
        total = _mp(
            ctx, _rlt(ctx, R.lt_trans, q0, R.add(s0, c0), R.add(R.add(a0, b0), c0)), below, raised
        )
        rest = _shift_left(ctx, total, R.neg(a0), R.sub(q0, a0), bc)  # q − a < b + c
        t0 = R.mid(R.sub(q0, a0), bc)
        in_yz = ctx.have(mem(add(y0, z0), t0))
        with ctx.focus():
            _into_add(
                ctx,
                y0,
                z0,
                t0,
                b0,
                c0,
                (hb, hc, ctx.mp(_rlt(ctx, R.mid_lt, R.sub(q0, a0), bc), rest)),
            )
        above = ctx.mp(_rlt(ctx, R.mid_gt, R.sub(q0, a0), bc), rest)
        _into_add(
            ctx,
            x0,
            add(y0, z0),
            q0,
            a0,
            t0,
            (ha, in_yz, _shift_left(ctx, above, a0, q0, R.add(a0, t0))),
        )
    with ctx.focus():
        inside = ctx.mp(_out(ctx, mem_add, x0, add(y0, z0), q0), ctx.intro())
        a0, t0, ha, ht, below = _parts(ctx, inside)  # q < a + t
        b0, c0, hb, hc, small = _parts(ctx, ctx.mp(_out(ctx, mem_add, y0, z0, t0), ht))
        ab = R.add(a0, b0)
        raised = _shift_left(ctx, small, a0, R.add(a0, t0), R.add(a0, R.add(b0, c0)))
        total = _mp(
            ctx, _rlt(ctx, R.lt_trans, q0, R.add(a0, t0), R.add(a0, R.add(b0, c0))), below, raised
        )
        rest = _shift_left(ctx, total, R.neg(c0), R.sub(q0, c0), ab)  # q − c < a + b
        s0 = R.mid(R.sub(q0, c0), ab)
        in_xy = ctx.have(mem(add(x0, y0), s0))
        with ctx.focus():
            _into_add(
                ctx,
                x0,
                y0,
                s0,
                a0,
                b0,
                (ha, hb, ctx.mp(_rlt(ctx, R.mid_lt, R.sub(q0, c0), ab), rest)),
            )
        above = ctx.mp(_rlt(ctx, R.mid_gt, R.sub(q0, c0), ab), rest)
        _into_add(
            ctx,
            add(x0, y0),
            z0,
            q0,
            s0,
            c0,
            (in_xy, hc, _shift_left(ctx, above, c0, q0, R.add(s0, c0))),
        )


@real.theorem
def add_zero() -> Prop:
    return ForAll(x, Eq(add(x, zero), x))


@real.proof(add_zero)
def _prove_add_zero(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    q0, _ = _by_ext(ctx, add(x0, zero), x0)
    with ctx.focus():
        inside = ctx.mp(_out(ctx, mem_add, x0, zero, q0), ctx.intro())
        a0, b0, ha, hb, below = _parts(ctx, inside)
        negative = ctx.mp(_out(ctx, mem_of_rat, R.zero, b0), hb)  # b < 0
        lower = _shift_left(ctx, negative, a0, R.add(a0, b0), a0)  # a + b < a
        smaller = _mp(ctx, _rlt(ctx, R.lt_trans, q0, R.add(a0, b0), a0), below, lower)
        ctx.exact(_mp(ctx, _rlt(ctx, cut_down, x0, q0, a0), ha, smaller))
    with ctx.focus():
        h = ctx.intro()
        a0, rest = ctx.obtain(_mp(ctx, _rlt(ctx, cut_open, x0, q0), h))
        ha, below = ctx.and_left(rest), ctx.and_right(rest)
        gap = _shift_left(ctx, below, R.neg(a0), R.sub(q0, a0), R.zero)  # q − a < 0
        b0 = R.mid(R.sub(q0, a0), R.zero)
        hb = ctx.mp(
            _into(ctx, mem_of_rat, R.zero, b0),
            ctx.mp(_rlt(ctx, R.mid_lt, R.sub(q0, a0), R.zero), gap),
        )
        above = ctx.mp(_rlt(ctx, R.mid_gt, R.sub(q0, a0), R.zero), gap)
        _into_add(
            ctx, x0, zero, q0, a0, b0, (ha, hb, _shift_left(ctx, above, a0, q0, R.add(a0, b0)))
        )


@real.theorem
def approx() -> Prop:
    """For e > 0 some a is in the cut and a + e is not (uses classical.em)."""
    e = Var("e", Rat)
    return ForAll([x, e], R.lt(R.zero, e) >> Exists(a, mem(x, a) & ~mem(x, R.add(a, e))))


@real.proof(approx)
def _prove_approx(ctx: ProofContext) -> None:
    x0, e0 = ctx.intro(), ctx.intro()
    pos = ctx.intro()
    wanted = Exists(a, mem(x0, a) & ~mem(x0, R.add(a, e0)))
    yes, no = em_cases(ctx, wanted)
    with ctx.focus():
        ctx.exact(yes)
    with ctx.focus():
        ctx.exfalso()
        a0, ha = ctx.obtain(ctx.spec(ctx.thm(cut_nonempty), x0))
        u0, hu = ctx.obtain(ctx.spec(ctx.thm(cut_proper), x0))
        k = Var("k", Nat)
        w = Var("_w", Rat)

        def point(t: Term) -> Term:
            return R.add(a0, R.mul(R.of_nat(t), e0))

        steps = ctx.have(ForAll(k, mem(x0, point(k))))
        with ctx.focus():
            ctx.induction()
            with ctx.focus():
                ctx.exact(ctx.subst(R.ring_eq(ctx, a0, point(nzero)), ha, (w, mem(x0, w))))
            with ctx.focus():
                k0 = ctx.intro()
                here = ctx.intro()
                inside, outside = em_cases(ctx, mem(x0, R.add(point(k0), e0)))
                with ctx.focus():
                    one_more = R.add(R.of_nat(k0), R.one)
                    same = chain(
                        ctx,
                        R.ring_eq(ctx, R.add(point(k0), e0), R.add(a0, R.mul(one_more, e0))),
                        ctx.congr(
                            ctx.symm(ctx.spec(ctx.thm(R.of_nat_succ), k0)),
                            (w, R.add(a0, R.mul(w, e0))),
                        ),
                    )
                    ctx.exact(ctx.subst(same, inside, (w, mem(x0, w))))
                with ctx.focus():
                    ctx.exfalso()
                    found = ctx.have(wanted)
                    with ctx.focus():
                        ctx.exists(point(k0))
                        ctx.exact(ctx.and_intro(here, outside))
                    ctx.exact(ctx.mp(no, found))
        ratio = R.mul(R.sub(u0, a0), R.inv(e0))
        k0, hk = ctx.obtain(ctx.spec(ctx.thm(R.archimedean), ratio))  # ratio < k
        scaled = _mp(ctx, _rlt(ctx, R.mul_lt_mul_pos, ratio, R.of_nat(k0), e0), hk, pos)
        nonzero = ctx.have(~Eq(e0, R.zero))
        with ctx.focus():
            same = ctx.intro()
            ctx.exact(ctx.mp(ctx.mp(_rlt(ctx, R.ne_of_lt, R.zero, e0), pos), ctx.symm(same)))
        diff = R.sub(u0, a0)
        cancel = chain(
            ctx,
            R.ring_eq(ctx, R.mul(ratio, e0), R.mul(diff, R.mul(e0, R.inv(e0)))),
            ctx.congr(ctx.mp(ctx.spec(ctx.thm(R.mul_inv), e0), nonzero), (w, R.mul(diff, w))),
            R.ring_eq(ctx, R.mul(diff, R.one), diff),
        )
        bound = ctx.subst(cancel, scaled, (w, R.lt(w, R.mul(R.of_nat(k0), e0))))  # u − a < k·e
        beyond = _shift_left(ctx, bound, a0, u0, point(k0))
        reached = _mp(ctx, _rlt(ctx, cut_down, x0, u0, point(k0)), ctx.spec(steps, k0), beyond)
        ctx.exact(ctx.mp(hu, reached))


@real.theorem
def gap_neg() -> Prop:
    """A ring identity used for add_neg: (a + (−a − (e + h))) − q = −q − (e + h)."""
    e, h = Var("e", Rat), Var("h", Rat)
    lhs = R.sub(R.add(a, R.sub(R.neg(a), R.add(e, h))), c)
    return ForAll([a, c, e, h], Eq(lhs, R.sub(R.neg(c), R.add(e, h))))


@real.proof(gap_neg)
def _prove_gap_neg(ctx: ProofContext) -> None:
    a0, c0, e0, h0 = (ctx.intro() for _ in range(4))
    lhs = R.sub(R.add(a0, R.sub(R.neg(a0), R.add(e0, h0))), c0)
    ctx.exact(R.ring_eq(ctx, lhs, R.sub(R.neg(c0), R.add(e0, h0))))


@real.theorem
def add_neg() -> Prop:
    """x + (−x) = 0 (uses classical.em through `approx`)."""
    return ForAll(x, Eq(add(x, neg(x)), zero))


@real.proof(add_neg)
def _prove_add_neg(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    q0, _ = _by_ext(ctx, add(x0, neg(x0)), zero)
    with ctx.focus():
        inside = ctx.mp(_out(ctx, mem_add, x0, neg(x0), q0), ctx.intro())
        a0, p0, ha, hp, below = _parts(ctx, inside)
        r0, hr = ctx.obtain(ctx.mp(_out(ctx, mem_neg, x0, p0), hp))
        edge = R.sub(R.neg(p0), r0)
        smaller = _mp(ctx, _rlt(ctx, below_of_out, x0, a0, edge), ha, ctx.and_right(hr))
        sums = _shift_left(ctx, smaller, p0, R.add(a0, p0), R.neg(r0))  # a + p < −r
        negative = _lt_rewrite(
            ctx, ctx.mp(_rlt(ctx, R.neg_lt_neg, R.zero, r0), ctx.and_left(hr)), R.neg(r0), R.zero
        )
        total = _mp(ctx, _rlt(ctx, R.lt_trans, q0, R.add(a0, p0), R.neg(r0)), below, sums)
        last = _mp(ctx, _rlt(ctx, R.lt_trans, q0, R.neg(r0), R.zero), total, negative)
        ctx.exact(ctx.mp(_into(ctx, mem_of_rat, R.zero, q0), last))
    with ctx.focus():
        negative = ctx.mp(_out(ctx, mem_of_rat, R.zero, q0), ctx.intro())  # q < 0
        eps = R.neg(q0)
        eps_pos = _lt_rewrite(ctx, ctx.mp(_out(ctx, R.sub_pos, q0, R.zero), negative), R.zero, eps)
        e0 = R.half(eps)
        e_pos = ctx.mp(_rlt(ctx, R.half_pos, eps), eps_pos)
        h0 = R.half(e0)
        h_pos = ctx.mp(_rlt(ctx, R.half_pos, e0), e_pos)
        a0, rest = ctx.obtain(ctx.mp(_rlt(ctx, approx, x0, e0), e_pos))
        ha, outside = ctx.and_left(rest), ctx.and_right(rest)
        p0 = R.sub(R.neg(a0), R.add(e0, h0))
        w = Var("_w", Rat)
        hp = ctx.have(mem(neg(x0), p0))
        with ctx.focus():
            ctx.apply(_into(ctx, mem_neg, x0, p0))
            ctx.exists(h0)
            moved = ctx.subst(
                R.ring_eq(ctx, R.add(a0, e0), R.sub(R.neg(p0), h0)), outside, (w, ~mem(x0, w))
            )
            ctx.exact(ctx.and_intro(h_pos, moved))
        same = ctx.symm(
            ctx.trans(
                ctx.spec(ctx.thm(gap_neg), a0, q0, e0, h0),  # (a + p) − q = −q − (e + h)
                ctx.spec(ctx.thm(R.half_quarter), eps),  # = h
            )
        )
        gap = ctx.subst(same, h_pos, (w, R.lt(R.zero, w)))
        above = ctx.mp(_into(ctx, R.sub_pos, q0, R.add(a0, p0)), gap)
        _into_add(ctx, x0, neg(x0), q0, a0, p0, (ha, hp, above))


@real.theorem
def gap_two() -> Prop:
    """A ring identity used for of_rat_add (stated once so that its instances are small)."""
    r1 = Var("r1", Rat)
    lhs = R.sub(R.add(R.sub(a, r1), R.sub(b, r1)), c)
    return ForAll([a, b, c, r1], Eq(lhs, R.sub(R.sub(R.add(a, b), c), R.add(r1, r1))))


@real.proof(gap_two)
def _prove_gap_two(ctx: ProofContext) -> None:
    a0, b0, c0, r0 = (ctx.intro() for _ in range(4))
    lhs = R.sub(R.add(R.sub(a0, r0), R.sub(b0, r0)), c0)
    ctx.exact(R.ring_eq(ctx, lhs, R.sub(R.sub(R.add(a0, b0), c0), R.add(r0, r0))))


# --- the rationals inside the reals -------------------------------------------------------


@real.theorem
def of_rat_lt() -> Prop:
    return ForAll([a, b], Iff(R.lt(a, b), lt(of_rat(a), of_rat(b))))


@real.proof(of_rat_lt)
def _prove_of_rat_lt(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    ctx.split()
    with ctx.focus():
        h = ctx.intro()
        ctx.exists(a0)
        own = ctx.have(~mem(of_rat(a0), a0))
        with ctx.focus():
            hh = ctx.intro()
            ctx.exact(ctx.mp(_rlt(ctx, R.lt_irrefl, a0), ctx.mp(_out(ctx, mem_of_rat, a0, a0), hh)))
        ctx.exact(ctx.and_intro(ctx.mp(_into(ctx, mem_of_rat, b0, a0), h), own))
    with ctx.focus():
        q0, h = ctx.obtain(ctx.intro())
        below = ctx.mp(_out(ctx, mem_of_rat, b0, q0), ctx.and_left(h))
        smaller, above = ctx.cases(_rlt(ctx, R.lt_or_le, q0, a0))
        with ctx.focus():
            ctx.exfalso()
            ctx.exact(ctx.mp(ctx.and_right(h), ctx.mp(_into(ctx, mem_of_rat, a0, q0), smaller)))
        with ctx.focus():
            ctx.exact(_mp(ctx, _rlt(ctx, R.lt_of_le_of_lt, a0, q0, b0), above, below))


@real.theorem
def of_rat_inj() -> Prop:
    return ForAll([a, b], Eq(of_rat(a), of_rat(b)) >> Eq(a, b))


@real.proof(of_rat_inj)
def _prove_of_rat_inj(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    same, different = ctx.cases(_rlt(ctx, R.eq_dec, a0, b0))
    with ctx.focus():
        ctx.exact(same)
    with ctx.focus():
        ctx.exfalso()

        def absurd(s: Term, t: Term, fact: Fact, equal: Fact) -> Fact:
            strict = ctx.mp(_out(ctx, of_rat_lt, s, t), fact)  # of_rat s < of_rat t
            loop = ctx.subst(equal, strict, (Var("_v", Real), lt(Var("_v", Real), of_rat(t))))
            return ctx.mp(_rlt(ctx, lt_irrefl, of_rat(t)), loop)

        smaller, above = ctx.cases(_rlt(ctx, R.lt_or_le, a0, b0))
        with ctx.focus():
            ctx.exact(absurd(a0, b0, smaller, h))
        with ctx.focus():
            strictly, equal = ctx.cases(ctx.mp(_rlt(ctx, R.le_lt_or_eq, b0, a0), above))
            with ctx.focus():
                ctx.exact(absurd(b0, a0, strictly, ctx.symm(h)))
            with ctx.focus():
                ctx.exact(ctx.mp(different, ctx.symm(equal)))


@real.theorem
def of_rat_add() -> Prop:
    return ForAll([a, b], Eq(of_rat(R.add(a, b)), add(of_rat(a), of_rat(b))))


@real.proof(of_rat_add)
def _prove_of_rat_add(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    q0, _ = _by_ext(ctx, of_rat(R.add(a0, b0)), add(of_rat(a0), of_rat(b0)))
    with ctx.focus():
        below = ctx.mp(_out(ctx, mem_of_rat, R.add(a0, b0), q0), ctx.intro())
        d0 = R.sub(R.add(a0, b0), q0)
        d_pos = ctx.mp(_out(ctx, R.sub_pos, q0, R.add(a0, b0)), below)
        half_pos = ctx.mp(_rlt(ctx, R.half_pos, d0), d_pos)
        quarter = R.half(R.half(d0))
        quarter_pos = ctx.mp(_rlt(ctx, R.half_pos, R.half(d0)), half_pos)
        a1, b1 = R.sub(a0, quarter), R.sub(b0, quarter)
        ha = ctx.mp(
            _into(ctx, mem_of_rat, a0, a1),
            ctx.mp(_rlt(ctx, R.sub_lt_self, a0, quarter), quarter_pos),
        )
        hb = ctx.mp(
            _into(ctx, mem_of_rat, b0, b1),
            ctx.mp(_rlt(ctx, R.sub_lt_self, b0, quarter), quarter_pos),
        )
        same = ctx.symm(
            ctx.trans(
                ctx.spec(ctx.thm(gap_two), a0, b0, q0, quarter),  # = d − (d/4 + d/4)
                ctx.spec(ctx.thm(R.two_quarters), d0),  # = d/2
            )
        )
        w = Var("_w", Rat)
        gap = ctx.subst(same, half_pos, (w, R.lt(R.zero, w)))
        above = ctx.mp(_into(ctx, R.sub_pos, q0, R.add(a1, b1)), gap)
        _into_add(ctx, of_rat(a0), of_rat(b0), q0, a1, b1, (ha, hb, above))
    with ctx.focus():
        inside = ctx.mp(_out(ctx, mem_add, of_rat(a0), of_rat(b0), q0), ctx.intro())
        a1, b1, ha, hb, below = _parts(ctx, inside)
        sums = _mp(
            ctx,
            _rlt(ctx, R.add_lt_add, a1, a0, b1, b0),
            ctx.mp(_out(ctx, mem_of_rat, a0, a1), ha),
            ctx.mp(_out(ctx, mem_of_rat, b0, b1), hb),
        )
        total = _mp(ctx, _rlt(ctx, R.lt_trans, q0, R.add(a1, b1), R.add(a0, b0)), below, sums)
        ctx.exact(ctx.mp(_into(ctx, mem_of_rat, R.add(a0, b0), q0), total))


@real.theorem
def zero_lt_one() -> Prop:
    return lt(zero, one)


@real.proof(zero_lt_one)
def _prove_zero_lt_one(ctx: ProofContext) -> None:
    ctx.exact(ctx.mp(_out(ctx, of_rat_lt, R.zero, R.one), ctx.thm(R.zero_lt_one)))


@real.theorem
def rat_dense() -> Prop:
    """Between two reals there is a rational."""
    return ForAll([x, y], lt(x, y) >> Exists(a, lt(x, of_rat(a)) & lt(of_rat(a), y)))


@real.proof(rat_dense)
def _prove_rat_dense(ctx: ProofContext) -> None:
    _, y0 = ctx.intro(), ctx.intro()
    q0, h = ctx.obtain(ctx.intro())
    in_y, out_x = ctx.and_left(h), ctx.and_right(h)
    b0, rest = ctx.obtain(_mp(ctx, _rlt(ctx, cut_open, y0, q0), in_y))
    hb, below = ctx.and_left(rest), ctx.and_right(rest)
    ctx.exists(b0)
    ctx.split()
    with ctx.focus():
        ctx.exists(q0)
        ctx.exact(ctx.and_intro(ctx.mp(_into(ctx, mem_of_rat, b0, q0), below), out_x))
    with ctx.focus():
        c0, more = ctx.obtain(_mp(ctx, _rlt(ctx, cut_open, y0, b0), hb))
        ctx.exists(c0)
        outside = ctx.have(~mem(of_rat(b0), c0))
        with ctx.focus():
            hh = ctx.intro()
            smaller = ctx.mp(_out(ctx, mem_of_rat, b0, c0), hh)  # c < b
            loop = _mp(ctx, _rlt(ctx, R.lt_trans, b0, c0, b0), ctx.and_right(more), smaller)
            ctx.exact(ctx.mp(_rlt(ctx, R.lt_irrefl, b0), loop))
        ctx.exact(ctx.and_intro(ctx.and_left(more), outside))


@real.theorem
def archimedean() -> Prop:
    """Every real number is below a natural number."""
    k = Var("k", Nat)
    return ForAll(x, Exists(k, lt(x, of_rat(R.of_nat(k)))))


@real.proof(archimedean)
def _prove_archimedean(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    u0, hu = ctx.obtain(ctx.spec(ctx.thm(cut_proper), x0))
    k0, hk = ctx.obtain(ctx.spec(ctx.thm(R.archimedean), u0))
    ctx.exists(k0)
    ctx.exists(u0)
    ctx.exact(ctx.and_intro(ctx.mp(_into(ctx, mem_of_rat, R.of_nat(k0), u0), hk), hu))


# --- completeness ---------------------------------------------------------------------------

Set = Fun(Real, Prop)


def _union(t: Term) -> Term:
    """λq. ∃x. S x ∧ q ∈ x: the cut of the least upper bound of S."""
    v = _rat_var("q", t)
    w = Var("w", Real)
    return Lam(v, Exists(w, as_prop(t(w)) & mem(w, v)))


def is_upper(t: Term, u: Term) -> Prop:
    """u is an upper bound of the set t."""
    w = Var("w", Real)
    return ForAll(w, as_prop(t(w)) >> le(w, u))


@real.theorem
def lub_exists() -> Prop:
    """A non-empty set of reals with an upper bound has a least upper bound."""
    s, u = Var("S", Set), Var("u", Real)
    w = Var("w", Real)
    least = ForAll(u, is_upper(s, u) >> le(x, u))
    return ForAll(
        s,
        Exists(w, as_prop(s(w)))
        >> (Exists(u, is_upper(s, u)) >> Exists(x, is_upper(s, x) & least)),
    )


@real.proof(lub_exists)
def _prove_lub_exists(ctx: ProofContext) -> None:
    s0 = ctx.intro()
    w0, in_s = ctx.obtain(ctx.intro())
    u0, bound = ctx.obtain(ctx.intro())
    union = _union(s0)
    lift = ctx.lift(Real, union)
    closed = ctx.have(lift.prop.left)
    with ctx.focus():
        ctx.split()
        a0, ha = ctx.obtain(ctx.spec(ctx.thm(cut_nonempty), w0))
        ctx.exists(a0)
        ctx.exists(w0)
        ctx.exact(ctx.and_intro(in_s, ha))
        ctx.split()
        v0, hv = ctx.obtain(ctx.spec(ctx.thm(cut_proper), u0))
        ctx.exists(v0)
        h = ctx.intro()
        w1, rest = ctx.obtain(h)
        ctx.exact(
            ctx.mp(
                hv,
                ctx.mp(
                    ctx.spec(ctx.mp(ctx.spec(bound, w1), ctx.and_left(rest)), v0),
                    ctx.and_right(rest),
                ),
            )
        )
        ctx.split()
        q0, r0 = ctx.intro(), ctx.intro()
        h1, h2 = ctx.intro(), ctx.intro()
        w1, rest = ctx.obtain(h1)
        ctx.exists(w1)
        lower = _mp(ctx, _rlt(ctx, cut_down, w1, q0, r0), ctx.and_right(rest), h2)
        ctx.exact(ctx.and_intro(ctx.and_left(rest), lower))
        q0 = ctx.intro()
        h = ctx.intro()
        w1, rest = ctx.obtain(h)
        r1, more = ctx.obtain(_mp(ctx, _rlt(ctx, cut_open, w1, q0), ctx.and_right(rest)))
        ctx.exists(r1)
        ctx.split()
        with ctx.focus():
            ctx.exists(w1)
            ctx.exact(ctx.and_intro(ctx.and_left(rest), ctx.and_left(more)))
        ctx.exact(ctx.and_right(more))
    g0, law = ctx.obtain(ctx.mp(lift, closed))  # rep g = union
    w = Var("_c", Cut)
    ctx.exists(g0)
    ctx.split()
    with ctx.focus():
        w1 = ctx.intro()
        member = ctx.intro()
        q0 = ctx.intro()
        h = ctx.intro()
        found = ctx.have(as_prop(union(q0)))
        with ctx.focus():
            ctx.exists(w1)
            ctx.exact(ctx.and_intro(member, h))
        ctx.exact(ctx.subst(ctx.symm(law), found, (w, as_prop(w(q0)))))
    with ctx.focus():
        ctx.intro()
        upper = ctx.intro()
        q0 = ctx.intro()
        h = ctx.intro()
        w1, rest = ctx.obtain(ctx.subst(law, h, (w, as_prop(w(q0)))))
        ctx.exact(
            ctx.mp(
                ctx.spec(ctx.mp(ctx.spec(upper, w1), ctx.and_left(rest)), q0), ctx.and_right(rest)
            )
        )


# === step 2: multiplication, inverses, square roots =======================================
#
# The product of two reals is built from `pmul`, the product of their non-negative parts:
# the cut {q | q < 0 ∨ ∃a b. 0 < a ∈ x ∧ 0 < b ∈ y ∧ q < a·b}. Every real is the
# difference x = x⁺ − x⁻ of x⁺ = pmul(x, 1) and x⁻ = pmul(−x, 1), and
# x·y = (pmul(x, y) + pmul(−x, −y)) − (pmul(x, −y) + pmul(−x, y)), so the field laws follow
# from the semiring laws of `pmul` on non-negative reals, as for Int from Nat (`mul_rep`).

_v = Var("_v", Real)
ra, rb, rc, rd = (Var(name, Real) for name in "abcd")


def _law(ctx: ProofContext, handle: Any, *terms: Term) -> Fact:
    return ctx.spec(ctx.thm(handle), *terms) if terms else ctx.thm(handle)


def _use(ctx: ProofContext, handle: Any, terms: Sequence[Term], *facts: Fact) -> Fact:
    """Instantiate a theorem and discharge its hypotheses in order."""
    return _mp(ctx, ctx.spec(ctx.thm(handle), *terms), *facts)


def _conj(ctx: ProofContext, *facts: Fact) -> Fact:
    result = facts[-1]
    for fact in reversed(facts[:-1]):
        result = ctx.and_intro(fact, result)
    return result


_fresh = Fresh()


def _rewrite(ctx: ProofContext, t: Term, *eqs: Fact) -> Fact:
    """t = t′ where t′ replaces in t every occurrence of the left side of each equation (in
    order) by its right side."""
    result = ctx.refl(t)
    current = t
    for eq in eqs:
        old, new = eq.prop.sides
        z = _fresh(old.sort, current, old, new)
        template = Eq(current, current).abstract(old, z).sides[1]
        if template == current:
            raise TacticError(f"rewrite: {old} does not occur in {current}")
        step = ctx.congr(eq, (z, template))
        result = ctx.trans(result, step)
        current = step.prop.sides[1]
    return result


# --- the additive group ---------------------------------------------------------------


@real.theorem
def zero_add() -> Prop:
    return ForAll(x, Eq(add(zero, x), x))


@real.proof(zero_add)
def _prove_zero_add(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.exact(ctx.trans(_law(ctx, add_comm, zero, x0), _law(ctx, add_zero, x0)))


@real.theorem
def add_right_comm() -> Prop:
    return ForAll([x, y, z], Eq(add(add(x, y), z), add(add(x, z), y)))


@real.proof(add_right_comm)
def _prove_add_right_comm(ctx: ProofContext) -> None:
    x0, y0, z0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.exact(
        chain(
            ctx,
            _law(ctx, add_assoc, x0, y0, z0),
            ctx.congr(_law(ctx, add_comm, y0, z0), (_v, add(x0, _v))),
            ctx.symm(_law(ctx, add_assoc, x0, z0, y0)),
        )
    )


def _classify_add(term: Term) -> tuple[str, tuple[Term, ...]]:
    if term == zero:
        return "zero", ()
    args = app_of(term, add)
    if args is not None:
        return "add", args
    return "atom", ()


ADDITIVE = Algebra("num.real", _classify_add, zero, one, add, add)


def _ac(ctx: ProofContext, t: Term, u: Term) -> Fact:
    """t = u by commutativity and associativity of addition (negations are atoms)."""
    return prove_equal(ctx, t, u, ADDITIVE)


@real.theorem
def neg_unique() -> Prop:
    return ForAll([x, y], Eq(add(x, y), zero) >> Eq(y, neg(x)))


@real.proof(neg_unique)
def _prove_neg_unique(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    ctx.exact(
        chain(
            ctx,
            ctx.symm(_law(ctx, add_zero, y0)),
            ctx.congr(ctx.symm(_law(ctx, add_neg, x0)), (_v, add(y0, _v))),
            _ac(ctx, add(y0, add(x0, neg(x0))), add(add(x0, y0), neg(x0))),
            ctx.congr(h, (_v, add(_v, neg(x0)))),
            _law(ctx, zero_add, neg(x0)),
        )
    )


@real.theorem
def neg_neg() -> Prop:
    return ForAll(x, Eq(neg(neg(x)), x))


@real.proof(neg_neg)
def _prove_neg_neg(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    total = ctx.trans(_ac(ctx, add(neg(x0), x0), add(x0, neg(x0))), _law(ctx, add_neg, x0))
    ctx.exact(ctx.symm(_use(ctx, neg_unique, (neg(x0), x0), total)))


@real.theorem
def neg_zero() -> Prop:
    return Eq(neg(zero), zero)


@real.proof(neg_zero)
def _prove_neg_zero(ctx: ProofContext) -> None:
    ctx.exact(ctx.symm(_use(ctx, neg_unique, (zero, zero), _law(ctx, add_zero, zero))))


@real.theorem
def neg_add() -> Prop:
    return ForAll([x, y], Eq(neg(add(x, y)), add(neg(x), neg(y))))


@real.proof(neg_add)
def _prove_neg_add(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    s = add(neg(x0), neg(y0))
    first, second = add(x0, neg(x0)), add(y0, neg(y0))
    total = chain(
        ctx,
        _ac(ctx, add(add(x0, y0), s), add(first, second)),
        congr_args(ctx, add, (first, second), (_law(ctx, add_neg, x0), _law(ctx, add_neg, y0))),
        _law(ctx, add_zero, zero),
    )
    ctx.exact(ctx.symm(_use(ctx, neg_unique, (add(x0, y0), s), total)))


@real.theorem
def add_right_cancel() -> Prop:
    return ForAll([z, x, y], Eq(add(x, z), add(y, z)) >> Eq(x, y))


@real.proof(add_right_cancel)
def _prove_add_right_cancel(ctx: ProofContext) -> None:
    z0, x0, y0 = ctx.intro(), ctx.intro(), ctx.intro()
    h = ctx.intro()
    back = add(z0, neg(z0))
    first = chain(
        ctx,
        ctx.symm(_law(ctx, add_zero, x0)),
        ctx.congr(ctx.symm(_law(ctx, add_neg, z0)), (_v, add(x0, _v))),
        _ac(ctx, add(x0, back), add(add(x0, z0), neg(z0))),
    )
    last = chain(
        ctx,
        _ac(ctx, add(add(y0, z0), neg(z0)), add(y0, back)),
        ctx.congr(_law(ctx, add_neg, z0), (_v, add(y0, _v))),
        _law(ctx, add_zero, y0),
    )
    ctx.exact(chain(ctx, first, ctx.congr(h, (_v, add(_v, neg(z0)))), last))


def _identity(name: str, count: int, build: Any, prove: Any) -> Any:
    """A theorem ∀ā. lhs = rhs over reals proved by `prove(ctx, *ā)`."""
    variables = [ra, rb, rc, rd][:count]

    def statement() -> Prop:
        lhs, rhs = build(*variables)
        return ForAll(variables, Eq(lhs, rhs)) if variables else Eq(lhs, rhs)

    statement.__name__ = name
    handle = real.theorem(statement)

    @real.proof(handle)
    def _prove(ctx: ProofContext) -> None:
        ctx.exact(prove(ctx, *[ctx.intro() for _ in variables]))

    return handle


def _prove_dec_atom(ctx: ProofContext, a0: Term) -> Fact:
    zero_is = ctx.symm(_law(ctx, neg_zero))  # 0 = −0
    return ctx.trans(ctx.symm(_law(ctx, add_zero, a0)), ctx.congr(zero_is, (_v, add(a0, _v))))


def _prove_dec_add(ctx: ProofContext, a0: Term, b0: Term, c0: Term, d0: Term) -> Fact:
    left = add(add(a0, neg(b0)), add(c0, neg(d0)))
    regroup = _ac(ctx, left, add(add(a0, c0), add(neg(b0), neg(d0))))
    joined = ctx.congr(ctx.symm(_law(ctx, neg_add, b0, d0)), (_v, add(add(a0, c0), _v)))
    return ctx.trans(regroup, joined)


def _prove_dec_neg(ctx: ProofContext, a0: Term, b0: Term) -> Fact:
    spread = _law(ctx, neg_add, a0, neg(b0))  # −(a + −b) = −a + −−b
    back = ctx.congr(_law(ctx, neg_neg, b0), (_v, add(neg(a0), _v)))
    return chain(ctx, spread, back, _ac(ctx, add(neg(a0), b0), add(b0, neg(a0))))


dec_atom = _identity("dec_atom", 1, lambda a: (a, add(a, neg(zero))), _prove_dec_atom)
dec_add = _identity(
    "dec_add",
    4,
    lambda a, b, c, d: (add(add(a, neg(b)), add(c, neg(d))), add(add(a, c), neg(add(b, d)))),
    _prove_dec_add,
)
dec_neg = _identity(
    "dec_neg", 2, lambda a, b: (neg(add(a, neg(b))), add(b, neg(a))), _prove_dec_neg
)


@real.theorem
def dec_eq() -> Prop:
    return ForAll(
        [ra, rb, rc, rd],
        Eq(add(ra, rd), add(rc, rb)) >> Eq(add(ra, neg(rb)), add(rc, neg(rd))),
    )


@real.proof(dec_eq)
def _prove_dec_eq(ctx: ProofContext) -> None:
    a0, b0, c0, d0 = (ctx.intro() for _ in range(4))
    h = ctx.intro()
    rest = add(neg(b0), neg(d0))
    left = add(a0, neg(b0))
    first = chain(
        ctx,
        ctx.symm(_law(ctx, add_zero, left)),
        ctx.congr(ctx.symm(_law(ctx, add_neg, d0)), (_v, add(left, _v))),
        _ac(ctx, add(left, add(d0, neg(d0))), add(add(a0, d0), rest)),
    )
    right = add(c0, neg(d0))
    last = chain(
        ctx,
        _ac(ctx, add(add(c0, b0), rest), add(right, add(b0, neg(b0)))),
        ctx.congr(_law(ctx, add_neg, b0), (_v, add(right, _v))),
        _law(ctx, add_zero, right),
    )
    ctx.exact(chain(ctx, first, ctx.congr(h, (_v, add(_v, rest))), last))


GROUP = Ring("num.real", ADDITIVE, add, neg, add)


def group_eq(ctx: ProofContext, t: Term, u: Term) -> Fact:
    """t = u for an identity of abelian groups over Real atoms (products are atoms)."""
    return GROUP.ring_eq(ctx, t, u)


# --- order and addition ------------------------------------------------------------------


@real.theorem
def add_nonneg() -> Prop:
    return ForAll([x, y], le(zero, x) >> (le(zero, y) >> le(zero, add(x, y))))


@real.proof(add_nonneg)
def _prove_add_nonneg(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    hx, hy = ctx.intro(), ctx.intro()
    raised = _use(ctx, add_le_add_left, (zero, y0, x0), hy)  # x + 0 ≤ x + y
    raised = ctx.subst(_law(ctx, add_zero, x0), raised)
    ctx.exact(_use(ctx, le_trans, (zero, x0, add(x0, y0)), hx, raised))


@real.theorem
def le_add_of_nonneg() -> Prop:
    """0 ≤ x → y ≤ x + y."""
    return ForAll([x, y], le(zero, x) >> le(y, add(x, y)))


@real.proof(le_add_of_nonneg)
def _prove_le_add_of_nonneg(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    hx = ctx.intro()
    raised = _use(ctx, add_le_add_left, (zero, x0, y0), hx)  # y + 0 ≤ y + x
    raised = ctx.subst(_law(ctx, add_zero, y0), raised)
    ctx.exact(ctx.subst(_law(ctx, add_comm, y0, x0), raised))


@real.theorem
def neg_nonpos() -> Prop:
    return ForAll(x, le(zero, x) >> le(neg(x), zero))


@real.proof(neg_nonpos)
def _prove_neg_nonpos(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    hx = ctx.intro()
    raised = _use(ctx, add_le_add_left, (zero, x0, neg(x0)), hx)  # −x + 0 ≤ −x + x
    raised = ctx.subst(_law(ctx, add_zero, neg(x0)), raised)
    cancel = ctx.trans(_law(ctx, add_comm, neg(x0), x0), _law(ctx, add_neg, x0))
    ctx.exact(ctx.subst(cancel, raised))


@real.theorem
def neg_nonneg() -> Prop:
    return ForAll(x, le(x, zero) >> le(zero, neg(x)))


@real.proof(neg_nonneg)
def _prove_neg_nonneg(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    hx = ctx.intro()
    raised = _use(ctx, add_le_add_left, (x0, zero, neg(x0)), hx)  # −x + x ≤ −x + 0
    cancel = ctx.trans(_law(ctx, add_comm, neg(x0), x0), _law(ctx, add_neg, x0))
    raised = ctx.subst(cancel, raised)
    ctx.exact(ctx.subst(_law(ctx, add_zero, neg(x0)), raised))


def _in_zero(ctx: ProofContext, q0: Term, negative: Fact) -> Fact:
    """mem(0, q) from q < 0."""
    return ctx.mp(_into(ctx, mem_of_rat, R.zero, q0), negative)


def _of_zero(ctx: ProofContext, q0: Term, member: Fact) -> Fact:
    """q < 0 from mem(0, q)."""
    return ctx.mp(_out(ctx, mem_of_rat, R.zero, q0), member)


def _rat_absurd(ctx: ProofContext, lo: Term, hi: Term, below: Fact, above: Fact) -> Fact:
    """⊥ from lo < hi and hi < lo."""
    loop = _use(ctx, R.lt_trans, (lo, hi, lo), below, above)
    return ctx.mp(_rlt(ctx, R.lt_irrefl, lo), loop)


@real.theorem
def out_pos() -> Prop:
    """Some positive rational is not in the cut."""
    return ForAll(x, Exists(q, R.lt(R.zero, q) & ~mem(x, q)))


@real.proof(out_pos)
def _prove_out_pos(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    u0, hu = ctx.obtain(_law(ctx, cut_proper, x0))
    positive, nonpos = ctx.cases(_rlt(ctx, R.lt_or_le, R.zero, u0))
    with ctx.focus():
        ctx.exists(u0)
        ctx.exact(ctx.and_intro(positive, hu))
    with ctx.focus():
        ctx.exists(R.one)
        outside = ctx.have(~mem(x0, R.one))
        with ctx.focus():
            h = ctx.intro()
            smaller = _use(
                ctx, R.lt_of_le_of_lt, (u0, R.zero, R.one), nonpos, ctx.thm(R.zero_lt_one)
            )
            ctx.exact(ctx.mp(hu, _use(ctx, cut_down, (x0, u0, R.one), h, smaller)))
        ctx.exact(ctx.and_intro(ctx.thm(R.zero_lt_one), outside))


def _pos_elem(ctx: ProofContext, x0: Term, positive: Fact) -> tuple[Term, Fact, Fact]:
    """(p, mem(x, p), 0 < p) from 0 < x."""
    q1, h = ctx.obtain(positive)
    inside, outside = ctx.and_left(h), ctx.and_right(h)
    nonneg = ctx.have(R.le(R.zero, q1))
    with ctx.focus():
        negative, fine = ctx.cases(_rlt(ctx, R.lt_or_le, q1, R.zero))
        with ctx.focus():
            ctx.exfalso()
            ctx.exact(ctx.mp(outside, _in_zero(ctx, q1, negative)))
        with ctx.focus():
            ctx.exact(fine)
    p0, rest = ctx.obtain(_use(ctx, cut_open, (x0, q1), inside))
    member, above = ctx.and_left(rest), ctx.and_right(rest)
    return p0, member, _use(ctx, R.lt_of_le_of_lt, (R.zero, q1, p0), nonneg, above)


# --- the product of the non-negative parts -------------------------------------------------


def _pmul_cut(s: Term, t: Term) -> Term:
    v = _rat_var("q", s, t)
    a0, b0 = _rat_var("a", s, t, v), _rat_var("b", s, t, v)
    parts = conj(
        [R.lt(R.zero, a0), mem(s, a0), R.lt(R.zero, b0), mem(t, b0), R.lt(v, R.mul(a0, b0))]
    )
    return Lam(v, R.lt(v, R.zero) | Exists([a0, b0], parts))


def _pmul_parts(ctx: ProofContext, fact: Fact) -> tuple[Term, Term, list[Fact]]:
    a0, rest = ctx.obtain(fact)
    b0, rest = ctx.obtain(rest)
    return a0, b0, split_conj(ctx, rest, 5)


def _pmul_closure(ctx: ProofContext, x0: Term, y0: Term) -> None:
    ctx.exists(R.sub(R.zero, R.one))
    ctx.left()
    ctx.exact(_below(ctx, R.zero))
    ctx.split()
    u0, hu = ctx.obtain(_law(ctx, out_pos, x0))
    v0, hv = ctx.obtain(_law(ctx, out_pos, y0))
    top = R.mul(u0, v0)
    ctx.exists(top)
    h = ctx.intro()
    negative, positive = ctx.cases(h)
    with ctx.focus():
        prod = _use(ctx, R.mul_pos, (u0, v0), ctx.and_left(hu), ctx.and_left(hv))
        ctx.exact(_rat_absurd(ctx, top, R.zero, negative, prod))
    with ctx.focus():
        a0, b0, (pa, ma, pb, mb, below) = _pmul_parts(ctx, positive)
        au = _use(ctx, below_of_out, (x0, a0, u0), ma, ctx.and_right(hu))
        bv = _use(ctx, below_of_out, (y0, b0, v0), mb, ctx.and_right(hv))
        prod = _use(ctx, R.mul_lt_mul, (a0, b0, u0, v0), pa, au, pb, bv)
        ctx.exact(_rat_absurd(ctx, top, R.mul(a0, b0), below, prod))
    ctx.split()
    q0, r0 = ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    negative, positive = ctx.cases(h1)
    with ctx.focus():
        ctx.left()
        ctx.exact(_use(ctx, R.lt_trans, (q0, r0, R.zero), h2, negative))
    with ctx.focus():
        ctx.right()
        a0, b0, (pa, ma, pb, mb, below) = _pmul_parts(ctx, positive)
        ctx.exists(a0)
        ctx.exists(b0)
        lower = _use(ctx, R.lt_trans, (q0, r0, R.mul(a0, b0)), h2, below)
        ctx.exact(_conj(ctx, pa, ma, pb, mb, lower))
    q0 = ctx.intro()
    h = ctx.intro()
    negative, positive = ctx.cases(h)
    with ctx.focus():
        m0 = R.mid(q0, R.zero)
        ctx.exists(m0)
        ctx.split()
        ctx.left()
        ctx.exact(_use(ctx, R.mid_lt, (q0, R.zero), negative))
        ctx.exact(_use(ctx, R.mid_gt, (q0, R.zero), negative))
    with ctx.focus():
        a0, b0, (pa, ma, pb, mb, below) = _pmul_parts(ctx, positive)
        top = R.mul(a0, b0)
        m0 = R.mid(q0, top)
        ctx.exists(m0)
        ctx.split()
        ctx.right()
        ctx.exists(a0)
        ctx.exists(b0)
        ctx.exact(_conj(ctx, pa, ma, pb, mb, _use(ctx, R.mid_lt, (q0, top), below)))
        ctx.exact(_use(ctx, R.mid_gt, (q0, top), below))


pmul, mem_pmul = _define("pmul", 2, _pmul_cut, _pmul_closure)


def _close_pmul_neg(ctx: ProofContext, s: Term, t: Term, q0: Term, negative: Fact) -> None:
    ctx.apply(_into(ctx, mem_pmul, s, t, q0))
    ctx.left()
    ctx.exact(negative)


def _close_pmul(
    ctx: ProofContext, s: Term, t: Term, q0: Term, a0: Term, b0: Term, facts: Sequence[Fact]
) -> None:
    ctx.apply(_into(ctx, mem_pmul, s, t, q0))
    ctx.right()
    ctx.exists(a0)
    ctx.exists(b0)
    ctx.exact(_conj(ctx, *facts))


def _pmul_mem(
    ctx: ProofContext, s: Term, t: Term, q0: Term, a0: Term, b0: Term, facts: Sequence[Fact]
) -> Fact:
    fact = ctx.have(mem(pmul(s, t), q0))
    with ctx.focus():
        _close_pmul(ctx, s, t, q0, a0, b0, facts)
    return fact


def _pmul_cases(ctx: ProofContext, s: Term, t: Term, q0: Term, member: Fact) -> tuple[Fact, Fact]:
    return ctx.cases(ctx.mp(_out(ctx, mem_pmul, s, t, q0), member))


@real.theorem
def pmul_comm() -> Prop:
    return ForAll([x, y], Eq(pmul(x, y), pmul(y, x)))


@real.proof(pmul_comm)
def _prove_pmul_comm(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    q0, _ = _by_ext(ctx, pmul(x0, y0), pmul(y0, x0))
    for s, t in ((x0, y0), (y0, x0)):
        with ctx.focus():
            negative, positive = _pmul_cases(ctx, s, t, q0, ctx.intro())
            with ctx.focus():
                _close_pmul_neg(ctx, t, s, q0, negative)
            with ctx.focus():
                a0, b0, (pa, ma, pb, mb, below) = _pmul_parts(ctx, positive)
                swapped = _lt_rewrite(ctx, below, q0, R.mul(b0, a0))
                _close_pmul(ctx, t, s, q0, b0, a0, (pb, mb, pa, ma, swapped))


@real.theorem
def pmul_nonneg() -> Prop:
    return ForAll([x, y], le(zero, pmul(x, y)))


@real.proof(pmul_nonneg)
def _prove_pmul_nonneg(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    q0 = ctx.intro()
    _close_pmul_neg(ctx, x0, y0, q0, _of_zero(ctx, q0, ctx.intro()))


@real.theorem
def pmul_zero() -> Prop:
    """pmul(x, y) = 0 when x ≤ 0."""
    return ForAll([x, y], le(x, zero) >> Eq(pmul(x, y), zero))


@real.proof(pmul_zero)
def _prove_pmul_zero(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    hx = ctx.intro()
    q0, _ = _by_ext(ctx, pmul(x0, y0), zero)
    with ctx.focus():
        negative, positive = _pmul_cases(ctx, x0, y0, q0, ctx.intro())
        with ctx.focus():
            ctx.exact(_in_zero(ctx, q0, negative))
        with ctx.focus():
            ctx.exfalso()
            a0, _, (pa, ma, _, _, _) = _pmul_parts(ctx, positive)
            below = _of_zero(ctx, a0, ctx.mp(ctx.spec(hx, a0), ma))
            ctx.exact(_rat_absurd(ctx, R.zero, a0, pa, below))
    with ctx.focus():
        _close_pmul_neg(ctx, x0, y0, q0, _of_zero(ctx, q0, ctx.intro()))


@real.theorem
def pmul_mono() -> Prop:
    """x ≤ z → pmul(x, y) ≤ pmul(z, y)."""
    return ForAll([x, y, z], le(x, z) >> le(pmul(x, y), pmul(z, y)))


@real.proof(pmul_mono)
def _prove_pmul_mono(ctx: ProofContext) -> None:
    x0, y0, z0 = ctx.intro(), ctx.intro(), ctx.intro()
    h = ctx.intro()
    q0 = ctx.intro()
    negative, positive = _pmul_cases(ctx, x0, y0, q0, ctx.intro())
    with ctx.focus():
        _close_pmul_neg(ctx, z0, y0, q0, negative)
    with ctx.focus():
        a0, b0, (pa, ma, pb, mb, below) = _pmul_parts(ctx, positive)
        moved = ctx.mp(ctx.spec(h, a0), ma)
        _close_pmul(ctx, z0, y0, q0, a0, b0, (pa, moved, pb, mb, below))


@real.theorem
def pmul_assoc_le() -> Prop:
    return ForAll([x, y, z], le(pmul(pmul(x, y), z), pmul(x, pmul(y, z))))


@real.proof(pmul_assoc_le)
def _prove_pmul_assoc_le(ctx: ProofContext) -> None:
    x0, y0, z0 = ctx.intro(), ctx.intro(), ctx.intro()
    q0 = ctx.intro()
    inner = pmul(y0, z0)
    negative, positive = _pmul_cases(ctx, pmul(x0, y0), z0, q0, ctx.intro())
    with ctx.focus():
        _close_pmul_neg(ctx, x0, inner, q0, negative)
    with ctx.focus():
        s0, c0, (ps, ms, pc, mc, below) = _pmul_parts(ctx, positive)  # q < s·c
        s_negative, s_positive = _pmul_cases(ctx, x0, y0, s0, ms)
        with ctx.focus():
            ctx.exfalso()
            ctx.exact(_rat_absurd(ctx, R.zero, s0, ps, s_negative))
        with ctx.focus():
            a0, b0, (pa, ma, pb, mb, small) = _pmul_parts(ctx, s_positive)  # s < a·b
            b1, rest = ctx.obtain(_use(ctx, cut_open, (y0, b0), mb))
            mb1, bb1 = ctx.and_left(rest), ctx.and_right(rest)
            pb1 = _use(ctx, R.lt_trans, (R.zero, b0, b1), pb, bb1)
            t0 = R.mul(b0, c0)
            pt = _use(ctx, R.mul_pos, (b0, c0), pb, pc)
            tb = _use(ctx, R.mul_lt_mul_pos, (b0, b1, c0), bb1, pc)  # b·c < b′·c
            in_yz = _pmul_mem(ctx, y0, z0, t0, b1, c0, (pb1, mb1, pc, mc, tb))
            ab = R.mul(a0, b0)
            raised = _use(ctx, R.mul_lt_mul_pos, (s0, ab, c0), small, pc)
            total = _use(ctx, R.lt_trans, (q0, R.mul(s0, c0), R.mul(ab, c0)), below, raised)
            moved = _lt_rewrite(ctx, total, q0, R.mul(a0, t0))
            _close_pmul(ctx, x0, inner, q0, a0, t0, (pa, ma, pt, in_yz, moved))


@real.theorem
def pmul_assoc() -> Prop:
    return ForAll([x, y, z], Eq(pmul(pmul(x, y), z), pmul(x, pmul(y, z))))


@real.proof(pmul_assoc)
def _prove_pmul_assoc(ctx: ProofContext) -> None:
    x0, y0, z0 = ctx.intro(), ctx.intro(), ctx.intro()
    forward = _law(ctx, pmul_assoc_le, x0, y0, z0)
    first = chain(  # pmul(x, pmul(y, z)) = pmul(pmul(z, y), x)
        ctx,
        _law(ctx, pmul_comm, x0, pmul(y0, z0)),
        ctx.congr(_law(ctx, pmul_comm, y0, z0), (_v, pmul(_v, x0))),
    )
    last = chain(  # pmul(z, pmul(y, x)) = pmul(pmul(x, y), z)
        ctx,
        _law(ctx, pmul_comm, z0, pmul(y0, x0)),
        ctx.congr(_law(ctx, pmul_comm, y0, x0), (_v, pmul(_v, z0))),
    )
    backward = ctx.subst(last, ctx.subst(ctx.symm(first), _law(ctx, pmul_assoc_le, z0, y0, x0)))
    ctx.exact(
        _use(ctx, le_antisymm, (pmul(pmul(x0, y0), z0), pmul(x0, pmul(y0, z0))), forward, backward)
    )


@real.theorem
def pmul_of_lt() -> Prop:
    """a ∈ x, 0 < c ∈ y and q < a·c give q ∈ pmul(x, y) (also when a ≤ 0)."""
    return ForAll(
        [x, y, a, c, q],
        mem(x, a)
        >> (mem(y, c) >> (R.lt(R.zero, c) >> (R.lt(q, R.mul(a, c)) >> mem(pmul(x, y), q)))),
    )


@real.proof(pmul_of_lt)
def _prove_pmul_of_lt(ctx: ProofContext) -> None:
    x0, y0, a0, c0, q0 = (ctx.intro() for _ in range(5))
    ma, mc, pc, below = (ctx.intro() for _ in range(4))
    positive, nonpos = ctx.cases(_rlt(ctx, R.lt_or_le, R.zero, a0))
    with ctx.focus():
        _close_pmul(ctx, x0, y0, q0, a0, c0, (positive, ma, pc, mc, below))
    with ctx.focus():
        negative, same = ctx.cases(_use(ctx, R.le_lt_or_eq, (a0, R.zero), nonpos))
        with ctx.focus():
            prod = _use(ctx, R.mul_lt_mul_pos, (a0, R.zero, c0), negative, pc)
            prod = _lt_rewrite(ctx, prod, R.mul(a0, c0), R.zero)
            _close_pmul_neg(
                ctx, x0, y0, q0, _use(ctx, R.lt_trans, (q0, R.mul(a0, c0), R.zero), below, prod)
            )
        with ctx.focus():
            w = Var("_w", Rat)
            moved = ctx.subst(same, below, (w, R.lt(q0, R.mul(w, c0))))
            _close_pmul_neg(ctx, x0, y0, q0, _lt_rewrite(ctx, moved, q0, R.zero))


def _finish_sum(
    ctx: ProofContext,
    x0: Term,
    y0: Term,
    z0: Term,
    q0: Term,
    a1: Term,
    b1: Term,
    c1: Term,
    facts: Sequence[Fact],
) -> None:
    """Close q ∈ pmul(x + y, z) from 0 < a ∈ x, 0 < b ∈ y, 0 < c ∈ z and q < a·c + b·c."""
    pa1, ma1, pb1, mb1, pc1, mc1, total = facts
    s0 = R.add(a1, b1)
    total = _lt_rewrite(ctx, total, q0, R.mul(s0, c1))
    a2, rest = ctx.obtain(_use(ctx, cut_open, (x0, a1), ma1))
    ma2, aa2 = ctx.and_left(rest), ctx.and_right(rest)
    s_below = _shift_left(ctx, aa2, b1, s0, R.add(a2, b1))  # a + b < a′ + b
    in_sum = ctx.have(mem(add(x0, y0), s0))
    with ctx.focus():
        _into_add(ctx, x0, y0, s0, a2, b1, (ma2, mb1, s_below))
    ps = _use(ctx, R.add_pos, (a1, b1), pa1, pb1)
    _close_pmul(ctx, add(x0, y0), z0, q0, s0, c1, (ps, in_sum, pc1, mc1, total))


@real.theorem
def pmul_add() -> Prop:
    """pmul(x + y, z) = pmul(x, z) + pmul(y, z) for x, y ≥ 0."""
    return ForAll(
        [x, y, z],
        le(zero, x) >> (le(zero, y) >> Eq(pmul(add(x, y), z), add(pmul(x, z), pmul(y, z)))),
    )


@real.proof(pmul_add)
def _prove_pmul_add(ctx: ProofContext) -> None:
    x0, y0, z0 = ctx.intro(), ctx.intro(), ctx.intro()
    hx, hy = ctx.intro(), ctx.intro()
    xz, yz = pmul(x0, z0), pmul(y0, z0)
    q0, _ = _by_ext(ctx, pmul(add(x0, y0), z0), add(xz, yz))
    with ctx.focus():
        negative, positive = _pmul_cases(ctx, add(x0, y0), z0, q0, ctx.intro())
        with ctx.focus():
            nonneg = _use(
                ctx,
                add_nonneg,
                (xz, yz),
                _law(ctx, pmul_nonneg, x0, z0),
                _law(ctx, pmul_nonneg, y0, z0),
            )
            ctx.exact(ctx.mp(ctx.spec(nonneg, q0), _in_zero(ctx, q0, negative)))
        with ctx.focus():
            s0, c0, (_, ms, pc, mc, below) = _pmul_parts(ctx, positive)  # q < s·c
            a1, b1, ha, hb, small = _parts(ctx, ctx.mp(_out(ctx, mem_add, x0, y0, s0), ms))
            raised = _use(ctx, R.mul_lt_mul_pos, (s0, R.add(a1, b1), c0), small, pc)
            top = R.mul(R.add(a1, b1), c0)
            total = _use(ctx, R.lt_trans, (q0, R.mul(s0, c0), top), below, raised)
            u_top, v_top = R.mul(a1, c0), R.mul(b1, c0)
            total = _lt_rewrite(ctx, total, q0, R.add(u_top, v_top))
            d0 = R.sub(R.add(u_top, v_top), q0)
            d_pos = ctx.mp(_out(ctx, R.sub_pos, q0, R.add(u_top, v_top)), total)
            half_pos = _use(ctx, R.half_pos, (d0,), d_pos)
            quarter = R.half(R.half(d0))
            quarter_pos = _use(ctx, R.half_pos, (R.half(d0),), half_pos)
            u0, v0 = R.sub(u_top, quarter), R.sub(v_top, quarter)
            hu = _use(
                ctx,
                pmul_of_lt,
                (x0, z0, a1, c0, u0),
                ha,
                mc,
                pc,
                _use(ctx, R.sub_lt_self, (u_top, quarter), quarter_pos),
            )
            hv = _use(
                ctx,
                pmul_of_lt,
                (y0, z0, b1, c0, v0),
                hb,
                mc,
                pc,
                _use(ctx, R.sub_lt_self, (v_top, quarter), quarter_pos),
            )
            same = ctx.symm(
                ctx.trans(
                    _law(ctx, gap_two, u_top, v_top, q0, quarter),
                    _law(ctx, R.two_quarters, d0),
                )
            )
            w = Var("_w", Rat)
            gap = ctx.subst(same, half_pos, (w, R.lt(R.zero, w)))
            above = ctx.mp(_into(ctx, R.sub_pos, q0, R.add(u0, v0)), gap)
            _into_add(ctx, xz, yz, q0, u0, v0, (hu, hv, above))
    with ctx.focus():
        u0, v0, hu, hv, below = _parts(ctx, ctx.mp(_out(ctx, mem_add, xz, yz, q0), ctx.intro()))
        u_negative, u_positive = _pmul_cases(ctx, x0, z0, u0, hu)
        with ctx.focus():
            v_negative, v_positive = _pmul_cases(ctx, y0, z0, v0, hv)
            with ctx.focus():
                both = _use(ctx, R.add_lt_add, (u0, R.zero, v0, R.zero), u_negative, v_negative)
                both = _lt_rewrite(ctx, both, R.add(u0, v0), R.zero)
                _close_pmul_neg(
                    ctx,
                    add(x0, y0),
                    z0,
                    q0,
                    _use(ctx, R.lt_trans, (q0, R.add(u0, v0), R.zero), below, both),
                )
            with ctx.focus():
                less = _shift_left(ctx, u_negative, v0, R.add(u0, v0), v0)  # u + v < v
                q_v = _use(ctx, R.lt_trans, (q0, R.add(u0, v0), v0), below, less)
                in_yz = _use(ctx, cut_down, (yz, q0, v0), hv, q_v)
                bigger = _use(ctx, le_add_of_nonneg, (x0, y0), hx)  # y ≤ x + y
                ctx.exact(
                    ctx.mp(ctx.spec(_use(ctx, pmul_mono, (y0, z0, add(x0, y0)), bigger), q0), in_yz)
                )
        with ctx.focus():
            v_negative, v_positive = _pmul_cases(ctx, y0, z0, v0, hv)
            with ctx.focus():
                less = _shift_left(ctx, v_negative, u0, R.add(u0, v0), u0)  # u + v < u
                q_u = _use(ctx, R.lt_trans, (q0, R.add(u0, v0), u0), below, less)
                in_xz = _use(ctx, cut_down, (xz, q0, u0), hu, q_u)
                bigger = ctx.subst(
                    _law(ctx, add_comm, y0, x0), _use(ctx, le_add_of_nonneg, (y0, x0), hy)
                )
                ctx.exact(
                    ctx.mp(ctx.spec(_use(ctx, pmul_mono, (x0, z0, add(x0, y0)), bigger), q0), in_xz)
                )
            with ctx.focus():
                a1, c1, (pa1, ma1, pc1, mc1, ub) = _pmul_parts(ctx, u_positive)  # u < a·c
                b1, c2, (pb1, mb1, pc2, mc2, vb) = _pmul_parts(ctx, v_positive)  # v < b·c′
                smaller, larger = ctx.cases(_rlt(ctx, R.lt_or_le, c1, c2))
                for cc, pcc, mcc, case in ((c2, pc2, mc2, smaller), (c1, pc1, mc1, larger)):
                    with ctx.focus():
                        if cc is c2:
                            le_c = _use(ctx, R.le_of_lt, (c1, c2), case)
                            ub2 = _use(ctx, R.lt_mul_of_le, (u0, a1, c1, c2), ub, pa1, le_c)
                            vb2 = vb
                        else:
                            ub2 = ub
                            vb2 = _use(ctx, R.lt_mul_of_le, (v0, b1, c2, c1), vb, pb1, case)
                        sums = _use(
                            ctx, R.add_lt_add, (u0, R.mul(a1, cc), v0, R.mul(b1, cc)), ub2, vb2
                        )
                        top = R.add(R.mul(a1, cc), R.mul(b1, cc))
                        total = _use(ctx, R.lt_trans, (q0, R.add(u0, v0), top), below, sums)
                        _finish_sum(
                            ctx, x0, y0, z0, q0, a1, b1, cc, (pa1, ma1, pb1, mb1, pcc, mcc, total)
                        )


@real.theorem
def pmul_add_left() -> Prop:
    """pmul(x, y + z) = pmul(x, y) + pmul(x, z) for y, z ≥ 0."""
    return ForAll(
        [x, y, z],
        le(zero, y) >> (le(zero, z) >> Eq(pmul(x, add(y, z)), add(pmul(x, y), pmul(x, z)))),
    )


@real.proof(pmul_add_left)
def _prove_pmul_add_left(ctx: ProofContext) -> None:
    x0, y0, z0 = ctx.intro(), ctx.intro(), ctx.intro()
    hy, hz = ctx.intro(), ctx.intro()
    parts = (pmul(y0, x0), pmul(z0, x0))
    ctx.exact(
        chain(
            ctx,
            _law(ctx, pmul_comm, x0, add(y0, z0)),
            _use(ctx, pmul_add, (y0, z0, x0), hy, hz),
            congr_args(
                ctx, add, parts, (_law(ctx, pmul_comm, y0, x0), _law(ctx, pmul_comm, z0, x0))
            ),
        )
    )


@real.theorem
def pmul_one() -> Prop:
    return ForAll(x, le(zero, x) >> Eq(pmul(x, one), x))


@real.proof(pmul_one)
def _prove_pmul_one(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    hx = ctx.intro()
    q0, _ = _by_ext(ctx, pmul(x0, one), x0)
    with ctx.focus():
        negative, positive = _pmul_cases(ctx, x0, one, q0, ctx.intro())
        with ctx.focus():
            ctx.exact(ctx.mp(ctx.spec(hx, q0), _in_zero(ctx, q0, negative)))
        with ctx.focus():
            a0, b0, (pa, ma, _, mb, below) = _pmul_parts(ctx, positive)
            b_small = ctx.mp(_out(ctx, mem_of_rat, R.one, b0), mb)
            prod = _use(ctx, R.mul_lt_mul_pos, (b0, R.one, a0), b_small, pa)  # b·a < 1·a
            prod = _lt_rewrite(ctx, prod, R.mul(a0, b0), a0)
            total = _use(ctx, R.lt_trans, (q0, R.mul(a0, b0), a0), below, prod)
            ctx.exact(_use(ctx, cut_down, (x0, q0, a0), ma, total))
    with ctx.focus():
        member = ctx.intro()
        negative, nonneg = ctx.cases(_rlt(ctx, R.lt_or_le, q0, R.zero))
        with ctx.focus():
            _close_pmul_neg(ctx, x0, one, q0, negative)
        with ctx.focus():
            a0, rest = ctx.obtain(_use(ctx, cut_open, (x0, q0), member))
            ma, qa = ctx.and_left(rest), ctx.and_right(rest)
            pa = _use(ctx, R.lt_of_le_of_lt, (R.zero, q0, a0), nonneg, qa)
            qa1 = _lt_rewrite(ctx, qa, q0, R.mul(a0, R.one))
            found = _use(ctx, R.mul_approx, (q0, a0, R.one), pa, ctx.thm(R.zero_lt_one), qa1)
            c0, rest = ctx.obtain(found)
            d0, rest = ctx.obtain(rest)
            pc, ca, pd, d_small, below = split_conj(ctx, rest, 5)
            mc = _use(ctx, cut_down, (x0, c0, a0), ma, ca)
            md = ctx.mp(_into(ctx, mem_of_rat, R.one, d0), d_small)
            _close_pmul(ctx, x0, one, q0, c0, d0, (pc, mc, pd, md, below))


def plus_part(t: Term) -> Term:
    """t⁺ = pmul(t, 1), the larger of t and 0."""
    return pmul(t, one)


def minus_part(t: Term) -> Term:
    """t⁻ = pmul(−t, 1), the larger of −t and 0."""
    return pmul(neg(t), one)


@real.theorem
def decompose() -> Prop:
    """x = x⁺ − x⁻ (uses classical.em)."""
    return ForAll(x, Eq(x, sub(plus_part(x), minus_part(x))))


@real.proof(decompose)
def _prove_decompose(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    value = sub(plus_part(x0), minus_part(x0))
    nonneg, nonpos = ctx.cases(_law(ctx, le_total, zero, x0))
    with ctx.focus():
        plus = _use(ctx, pmul_one, (x0,), nonneg)
        minus = _use(ctx, pmul_zero, (neg(x0), one), _use(ctx, neg_nonpos, (x0,), nonneg))
        ctx.exact(
            ctx.trans(group_eq(ctx, x0, sub(x0, zero)), ctx.symm(_rewrite(ctx, value, plus, minus)))
        )
    with ctx.focus():
        plus = _use(ctx, pmul_zero, (x0, one), nonpos)
        minus = _use(ctx, pmul_one, (neg(x0),), _use(ctx, neg_nonneg, (x0,), nonpos))
        ctx.exact(
            ctx.trans(
                group_eq(ctx, x0, sub(zero, neg(x0))), ctx.symm(_rewrite(ctx, value, plus, minus))
            )
        )


@real.theorem
def pmul_plus_part() -> Prop:
    """pmul(x⁺, y) = pmul(x, y) (uses classical.em)."""
    return ForAll([x, y], Eq(pmul(plus_part(x), y), pmul(x, y)))


@real.proof(pmul_plus_part)
def _prove_pmul_plus_part(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    nonneg, nonpos = ctx.cases(_law(ctx, le_total, zero, x0))
    with ctx.focus():
        ctx.exact(ctx.congr(_use(ctx, pmul_one, (x0,), nonneg), (_v, pmul(_v, y0))))
    with ctx.focus():
        to_zero = ctx.trans(
            ctx.congr(_use(ctx, pmul_zero, (x0, one), nonpos), (_v, pmul(_v, y0))),
            _use(ctx, pmul_zero, (zero, y0), _law(ctx, le_refl, zero)),
        )
        ctx.exact(ctx.trans(to_zero, ctx.symm(_use(ctx, pmul_zero, (x0, y0), nonpos))))


# --- multiplication ---------------------------------------------------------------------


def _mul_value(s: Term, t: Term) -> Term:
    plus = add(pmul(s, t), pmul(neg(s), neg(t)))
    return sub(plus, add(pmul(s, neg(t)), pmul(neg(s), t)))


def _specified(name: str, count: int, value: Callable[..., Term]) -> Any:
    """A constant `name` with the law ∀x̄. name(x̄) = value(x̄) (an existence theorem and a
    constant specification)."""
    xs = [x, y][:count]
    sort = Fun(*[Real] * count, Real)

    def exists_statement() -> Prop:
        g = Var("g", sort)
        return Exists(g, ForAll(xs, Eq(g(*xs), value(*xs))))

    exists_statement.__name__ = f"{name}_exists"
    handle = real.theorem(exists_statement)

    @real.proof(handle)
    def _prove_exists(ctx: ProofContext) -> None:
        ctx.exists(Lam(xs, value(*xs)))
        values = [ctx.intro() for _ in xs]
        ctx.exact(ctx.refl(value(*values)))

    return real.specify(name, handle)


mul = _specified("mul", 2, _mul_value)


@real.theorem
def mul_sub() -> Prop:
    """For a, b ≥ 0: pmul(a − b, y) − pmul(−(a − b), y) = pmul(a, y) − pmul(b, y)."""
    d = sub(ra, rb)
    lhs = sub(pmul(d, y), pmul(neg(d), y))
    return ForAll(
        [ra, rb, y], le(zero, ra) >> (le(zero, rb) >> Eq(lhs, sub(pmul(ra, y), pmul(rb, y))))
    )


@real.proof(mul_sub)
def _prove_mul_sub(ctx: ProofContext) -> None:
    a0, b0, y0 = ctx.intro(), ctx.intro(), ctx.intro()
    ha, hb = ctx.intro(), ctx.intro()
    d0 = sub(a0, b0)
    plus, minus = plus_part(d0), minus_part(d0)
    split = _law(ctx, decompose, d0)  # d = d⁺ − d⁻
    balance = chain(  # d⁺ + b = a + d⁻
        ctx,
        group_eq(ctx, add(plus, b0), add(add(sub(plus, minus), b0), minus)),
        ctx.congr(ctx.symm(split), (_v, add(add(_v, b0), minus))),
        group_eq(ctx, add(add(d0, b0), minus), add(a0, minus)),
    )
    left = _use(ctx, pmul_add, (plus, b0, y0), _law(ctx, pmul_nonneg, d0, one), hb)
    right = _use(ctx, pmul_add, (a0, minus, y0), ha, _law(ctx, pmul_nonneg, neg(d0), one))
    bridge = ctx.congr(balance, (_v, pmul(_v, y0)))
    sums = chain(ctx, ctx.symm(left), bridge, right)  # P(d⁺,y) + P(b,y) = P(a,y) + P(d⁻,y)
    sums = ctx.subst(_law(ctx, pmul_plus_part, d0, y0), sums)
    sums = ctx.subst(_law(ctx, pmul_plus_part, neg(d0), y0), sums)
    terms = (pmul(d0, y0), pmul(neg(d0), y0), pmul(a0, y0), pmul(b0, y0))
    ctx.exact(_use(ctx, dec_eq, terms, sums))


@real.theorem
def mul_rep() -> Prop:
    """(a − b)·(c − d) = (pmul(a, c) + pmul(b, d)) − (pmul(a, d) + pmul(b, c)) for a, b, c,
    d ≥ 0."""
    value = sub(add(pmul(ra, rc), pmul(rb, rd)), add(pmul(ra, rd), pmul(rb, rc)))
    conclusion = Eq(mul(sub(ra, rb), sub(rc, rd)), value)
    return ForAll(
        [ra, rb, rc, rd],
        le(zero, ra) >> (le(zero, rb) >> (le(zero, rc) >> (le(zero, rd) >> conclusion))),
    )


@real.proof(mul_rep)
def _prove_mul_rep(ctx: ProofContext) -> None:
    a0, b0, c0, d0 = (ctx.intro() for _ in range(4))
    ha, hb, hc, hd = (ctx.intro() for _ in range(4))
    x1, y1 = sub(a0, b0), sub(c0, d0)
    definition = _law(ctx, mul, x1, y1)
    first = sub(
        sub(pmul(x1, y1), pmul(neg(x1), y1)), sub(pmul(x1, neg(y1)), pmul(neg(x1), neg(y1)))
    )
    f1 = _use(ctx, mul_sub, (a0, b0, y1), ha, hb)
    f2 = _use(ctx, mul_sub, (a0, b0, neg(y1)), ha, hb)
    step1 = _rewrite(ctx, first, f1, f2)  # (P(a,y) − P(b,y)) − (P(a,−y) − P(b,−y))
    second = sub(sub(pmul(a0, y1), pmul(a0, neg(y1))), sub(pmul(b0, y1), pmul(b0, neg(y1))))
    comms = [
        _law(ctx, pmul_comm, a0, y1),
        _law(ctx, pmul_comm, a0, neg(y1)),
        _law(ctx, pmul_comm, b0, y1),
        _law(ctx, pmul_comm, b0, neg(y1)),
        _use(ctx, mul_sub, (c0, d0, a0), hc, hd),
        _use(ctx, mul_sub, (c0, d0, b0), hc, hd),
        _law(ctx, pmul_comm, c0, a0),
        _law(ctx, pmul_comm, d0, a0),
        _law(ctx, pmul_comm, c0, b0),
        _law(ctx, pmul_comm, d0, b0),
    ]
    step2 = _rewrite(ctx, second, *comms)
    value = sub(add(pmul(a0, c0), pmul(b0, d0)), add(pmul(a0, d0), pmul(b0, c0)))
    ctx.exact(
        chain(
            ctx,
            definition,
            group_eq(ctx, definition.prop.sides[1], first),
            step1,
            group_eq(ctx, step1.prop.sides[1], second),
            step2,
            group_eq(ctx, step2.prop.sides[1], value),
        )
    )


@real.theorem
def mul_comm() -> Prop:
    return ForAll([x, y], Eq(mul(x, y), mul(y, x)))


@real.proof(mul_comm)
def _prove_mul_comm(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    there, back = _law(ctx, mul, x0, y0), _law(ctx, mul, y0, x0)
    swapped = _rewrite(
        ctx,
        there.prop.sides[1],
        _law(ctx, pmul_comm, x0, y0),
        _law(ctx, pmul_comm, neg(x0), neg(y0)),
        _law(ctx, pmul_comm, x0, neg(y0)),
        _law(ctx, pmul_comm, neg(x0), y0),
    )
    same = group_eq(ctx, swapped.prop.sides[1], back.prop.sides[1])
    ctx.exact(chain(ctx, there, swapped, same, ctx.symm(back)))


Split = tuple[Term, Term, Fact, Fact, Fact]  # (t⁺, t⁻, t = t⁺ − t⁻, 0 ≤ t⁺, 0 ≤ t⁻)


def _split(ctx: ProofContext, t: Term) -> Split:
    return (
        plus_part(t),
        minus_part(t),
        _law(ctx, decompose, t),
        _law(ctx, pmul_nonneg, t, one),
        _law(ctx, pmul_nonneg, neg(t), one),
    )


def _rep(ctx: ProofContext, s: Term, t: Term, left: Split, right: Split) -> Fact:
    """s·t = (pmul(s⁺, t⁺) + pmul(s⁻, t⁻)) − (pmul(s⁺, t⁻) + pmul(s⁻, t⁺))."""
    sp, sn, se, sp_pos, sn_pos = left
    tp, tn, te, tp_pos, tn_pos = right
    moved = congr_args(ctx, mul, (s, t), (se, te))
    rep = _use(ctx, mul_rep, (sp, sn, tp, tn), sp_pos, sn_pos, tp_pos, tn_pos)
    return ctx.trans(moved, rep)


def _product_split(ctx: ProofContext, s: Term, t: Term) -> Split:
    """s·t as A − B with A, B ≥ 0 (by `mul_rep`)."""
    sp, sn = (left := _split(ctx, s))[:2]
    tp, tn = (right := _split(ctx, t))[:2]
    fact = _rep(ctx, s, t, left, right)
    big, small = fact.prop.sides[1]._node[2]
    small = small._node[2][0]
    big_pos = _use(
        ctx,
        add_nonneg,
        (pmul(sp, tp), pmul(sn, tn)),
        _law(ctx, pmul_nonneg, sp, tp),
        _law(ctx, pmul_nonneg, sn, tn),
    )
    small_pos = _use(
        ctx,
        add_nonneg,
        (pmul(sp, tn), pmul(sn, tp)),
        _law(ctx, pmul_nonneg, sp, tn),
        _law(ctx, pmul_nonneg, sn, tp),
    )
    return big, small, fact, big_pos, small_pos


@real.theorem
def mul_assoc() -> Prop:
    return ForAll([x, y, z], Eq(mul(mul(x, y), z), mul(x, mul(y, z))))


@real.proof(mul_assoc)
def _prove_mul_assoc(ctx: ProofContext) -> None:
    x0, y0, z0 = ctx.intro(), ctx.intro(), ctx.intro()
    xs, ys, zs = _split(ctx, x0), _split(ctx, y0), _split(ctx, z0)
    xp, xn = xs[0], xs[1]
    yp, yn = ys[0], ys[1]
    zp, zn = zs[0], zs[1]

    def nonneg(s: Term, t: Term) -> Fact:
        return _law(ctx, pmul_nonneg, s, t)

    left = _rep(ctx, mul(x0, y0), z0, _product_split(ctx, x0, y0), zs)
    spread = []
    for outer in (zp, zn):
        for first, second in ((pmul(xp, yp), pmul(xn, yn)), (pmul(xp, yn), pmul(xn, yp))):
            spread.append(
                _use(
                    ctx,
                    pmul_add,
                    (first, second, outer),
                    nonneg(*first._node[2]),
                    nonneg(*second._node[2]),
                )
            )
    left = ctx.trans(left, _rewrite(ctx, left.prop.sides[1], *spread))
    right = _rep(ctx, x0, mul(y0, z0), xs, _product_split(ctx, y0, z0))
    spread = []
    for outer in (xp, xn):
        for first, second in ((pmul(yp, zp), pmul(yn, zn)), (pmul(yp, zn), pmul(yn, zp))):
            spread.append(
                _use(
                    ctx,
                    pmul_add_left,
                    (outer, first, second),
                    nonneg(*first._node[2]),
                    nonneg(*second._node[2]),
                )
            )
    right = ctx.trans(right, _rewrite(ctx, right.prop.sides[1], *spread))
    regroup = [
        ctx.symm(_law(ctx, pmul_assoc, s, t, u))
        for s in (xp, xn)
        for t in (yp, yn)
        for u in (zp, zn)
    ]
    right = ctx.trans(right, _rewrite(ctx, right.prop.sides[1], *regroup))
    ctx.exact(
        chain(ctx, left, group_eq(ctx, left.prop.sides[1], right.prop.sides[1]), ctx.symm(right))
    )


@real.theorem
def mul_add() -> Prop:
    return ForAll([x, y, z], Eq(mul(x, add(y, z)), add(mul(x, y), mul(x, z))))


@real.proof(mul_add)
def _prove_mul_add(ctx: ProofContext) -> None:
    x0, y0, z0 = ctx.intro(), ctx.intro(), ctx.intro()
    xs, ys, zs = _split(ctx, x0), _split(ctx, y0), _split(ctx, z0)
    yp, yn, ye, yp_pos, yn_pos = ys
    zp, zn, ze, zp_pos, zn_pos = zs
    plus, minus = add(yp, zp), add(yn, zn)
    total = chain(
        ctx,
        congr_args(ctx, add, (y0, z0), (ye, ze)),
        group_eq(ctx, add(sub(yp, yn), sub(zp, zn)), sub(plus, minus)),
    )
    sum_split = (
        plus,
        minus,
        total,
        _use(ctx, add_nonneg, (yp, zp), yp_pos, zp_pos),
        _use(ctx, add_nonneg, (yn, zn), yn_pos, zn_pos),
    )
    left = _rep(ctx, x0, add(y0, z0), xs, sum_split)
    spread = [
        _use(ctx, pmul_add_left, (outer, yp, zp), yp_pos, zp_pos) for outer in (xs[0], xs[1])
    ] + [_use(ctx, pmul_add_left, (outer, yn, zn), yn_pos, zn_pos) for outer in (xs[0], xs[1])]
    left = ctx.trans(left, _rewrite(ctx, left.prop.sides[1], *spread))
    first, second = _rep(ctx, x0, y0, xs, ys), _rep(ctx, x0, z0, xs, zs)
    right = congr_args(ctx, add, (mul(x0, y0), mul(x0, z0)), (first, second))
    ctx.exact(
        chain(ctx, left, group_eq(ctx, left.prop.sides[1], right.prop.sides[1]), ctx.symm(right))
    )


@real.theorem
def mul_one() -> Prop:
    return ForAll(x, Eq(mul(x, one), x))


@real.proof(mul_one)
def _prove_mul_one(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    xs = _split(ctx, x0)
    xp, xn, xe = xs[0], xs[1], xs[2]
    refl_zero = _law(ctx, le_refl, zero)
    one_pos = _use(ctx, le_of_lt, (zero, one), ctx.thm(zero_lt_one))
    one_split = (one, zero, group_eq(ctx, one, sub(one, zero)), one_pos, refl_zero)
    value = _rep(ctx, x0, one, xs, one_split)

    def to_zero(t: Term) -> Fact:  # pmul(t, 0) = 0
        return ctx.trans(_law(ctx, pmul_comm, t, zero), _use(ctx, pmul_zero, (zero, t), refl_zero))

    simple = _rewrite(
        ctx,
        value.prop.sides[1],
        _use(ctx, pmul_one, (xp,), xs[3]),
        _use(ctx, pmul_one, (xn,), xs[4]),
        to_zero(xp),
        to_zero(xn),
    )
    ctx.exact(
        chain(ctx, value, simple, group_eq(ctx, simple.prop.sides[1], sub(xp, xn)), ctx.symm(xe))
    )


# --- the commutative ring ------------------------------------------------------------------


@real.theorem
def mul_zero() -> Prop:
    return ForAll(x, Eq(mul(x, zero), zero))


@real.proof(mul_zero)
def _prove_mul_zero(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    t = mul(x0, zero)
    double = chain(  # x·0 + x·0 = 0 + x·0
        ctx,
        ctx.symm(_law(ctx, mul_add, x0, zero, zero)),
        ctx.congr(_law(ctx, add_zero, zero), (_v, mul(x0, _v))),
        ctx.symm(_law(ctx, zero_add, t)),
    )
    ctx.exact(_use(ctx, add_right_cancel, (t, t, zero), double))


@real.theorem
def zero_mul() -> Prop:
    return ForAll(x, Eq(mul(zero, x), zero))


@real.proof(zero_mul)
def _prove_zero_mul(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.exact(ctx.trans(_law(ctx, mul_comm, zero, x0), _law(ctx, mul_zero, x0)))


@real.theorem
def one_mul() -> Prop:
    return ForAll(x, Eq(mul(one, x), x))


@real.proof(one_mul)
def _prove_one_mul(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.exact(ctx.trans(_law(ctx, mul_comm, one, x0), _law(ctx, mul_one, x0)))


@real.theorem
def add_mul() -> Prop:
    return ForAll([x, y, z], Eq(mul(add(x, y), z), add(mul(x, z), mul(y, z))))


@real.proof(add_mul)
def _prove_add_mul(ctx: ProofContext) -> None:
    x0, y0, z0 = ctx.intro(), ctx.intro(), ctx.intro()
    parts = (mul(z0, x0), mul(z0, y0))
    ctx.exact(
        chain(
            ctx,
            _law(ctx, mul_comm, add(x0, y0), z0),
            _law(ctx, mul_add, z0, x0, y0),
            congr_args(ctx, add, parts, (_law(ctx, mul_comm, z0, x0), _law(ctx, mul_comm, z0, y0))),
        )
    )


@real.theorem
def mul_right_comm() -> Prop:
    return ForAll([x, y, z], Eq(mul(mul(x, y), z), mul(mul(x, z), y)))


@real.proof(mul_right_comm)
def _prove_mul_right_comm(ctx: ProofContext) -> None:
    x0, y0, z0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.exact(
        chain(
            ctx,
            _law(ctx, mul_assoc, x0, y0, z0),
            ctx.congr(_law(ctx, mul_comm, y0, z0), (_v, mul(x0, _v))),
            ctx.symm(_law(ctx, mul_assoc, x0, z0, y0)),
        )
    )


@real.theorem
def mul_neg() -> Prop:
    return ForAll([x, y], Eq(mul(x, neg(y)), neg(mul(x, y))))


@real.proof(mul_neg)
def _prove_mul_neg(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    total = chain(
        ctx,
        ctx.symm(_law(ctx, mul_add, x0, y0, neg(y0))),
        ctx.congr(_law(ctx, add_neg, y0), (_v, mul(x0, _v))),
        _law(ctx, mul_zero, x0),
    )
    ctx.exact(_use(ctx, neg_unique, (mul(x0, y0), mul(x0, neg(y0))), total))


@real.theorem
def neg_mul() -> Prop:
    return ForAll([x, y], Eq(mul(neg(x), y), neg(mul(x, y))))


@real.proof(neg_mul)
def _prove_neg_mul(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    ctx.exact(
        chain(
            ctx,
            _law(ctx, mul_comm, neg(x0), y0),
            _law(ctx, mul_neg, y0, x0),
            ctx.congr(_law(ctx, mul_comm, y0, x0), (_v, neg(_v))),
        )
    )


@real.theorem
def neg_mul_neg() -> Prop:
    return ForAll([x, y], Eq(mul(neg(x), neg(y)), mul(x, y)))


@real.proof(neg_mul_neg)
def _prove_neg_mul_neg(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    ctx.exact(
        chain(
            ctx,
            _law(ctx, neg_mul, x0, neg(y0)),
            ctx.congr(_law(ctx, mul_neg, x0, y0), (_v, neg(_v))),
            _law(ctx, neg_neg, mul(x0, y0)),
        )
    )


def _classify(term: Term) -> tuple[str, tuple[Term, ...]]:
    if term == zero:
        return "zero", ()
    if term == one:
        return "one", ()
    for kind, const in (("add", add), ("mul", mul)):
        args = app_of(term, const)
        if args is not None:
            return kind, args
    return "atom", ()


ALGEBRA = Algebra("num.real", _classify, zero, one, add, mul)


def _semiring(ctx: ProofContext, t: Term, u: Term) -> Fact:
    """t = u as a semiring identity (negations are atoms)."""
    return prove_equal(ctx, t, u, ALGEBRA)


def _prove_dec_mul(ctx: ProofContext, a0: Term, b0: Term, c0: Term, d0: Term) -> Fact:
    ac = mul(a0, c0)
    ad, bc = mul(a0, d0), mul(b0, c0)
    mixed = add(mul(a0, neg(d0)), mul(neg(b0), c0))
    signed = add(ac, mul(neg(b0), neg(d0)))
    expand = _semiring(ctx, mul(add(a0, neg(b0)), add(c0, neg(d0))), add(signed, mixed))
    first = ctx.congr(_law(ctx, neg_mul_neg, b0, d0), (_v, add(ac, _v)))  # → ac + bd
    parts = congr_args(
        ctx,
        add,
        (mul(a0, neg(d0)), mul(neg(b0), c0)),
        (_law(ctx, mul_neg, a0, d0), _law(ctx, neg_mul, b0, c0)),
    )
    second = ctx.trans(parts, ctx.symm(_law(ctx, neg_add, ad, bc)))  # → −(ad + bc)
    return ctx.trans(expand, congr_args(ctx, add, (signed, mixed), (first, second)))


dec_mul = _identity(
    "dec_mul",
    4,
    lambda a, b, c, d: (
        mul(add(a, neg(b)), add(c, neg(d))),
        add(add(mul(a, c), mul(b, d)), neg(add(mul(a, d), mul(b, c)))),
    ),
    _prove_dec_mul,
)

RING = Ring("num.real", ALGEBRA, add, neg, mul)


def ring_eq(ctx: ProofContext, t: Term, u: Term) -> Fact:
    """t = u for a commutative ring identity over Real atoms."""
    return RING.ring_eq(ctx, t, u)


def linear(ctx: ProofContext, lhs: Term, rhs: Term, facts: Any) -> Fact:
    """lhs = rhs from facts sₖ = tₖ with coefficients cₖ when lhs − rhs = Σcₖ(sₖ − tₖ)."""
    return RING.linear(ctx, lhs, rhs, facts)


# --- the order and multiplication ------------------------------------------------------------


@real.theorem
def mul_of_nonneg() -> Prop:
    """For x, y ≥ 0 the product is pmul(x, y)."""
    return ForAll([x, y], le(zero, x) >> (le(zero, y) >> Eq(mul(x, y), pmul(x, y))))


@real.proof(mul_of_nonneg)
def _prove_mul_of_nonneg(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    hx, hy = ctx.intro(), ctx.intro()
    refl_zero = _law(ctx, le_refl, zero)
    xs = (x0, zero, group_eq(ctx, x0, sub(x0, zero)), hx, refl_zero)
    ys = (y0, zero, group_eq(ctx, y0, sub(y0, zero)), hy, refl_zero)
    value = _rep(ctx, x0, y0, xs, ys)
    on_zero = _use(ctx, pmul_zero, (zero, zero), refl_zero)
    left_zero = _use(ctx, pmul_zero, (zero, y0), refl_zero)
    right_zero = ctx.trans(
        _law(ctx, pmul_comm, x0, zero), _use(ctx, pmul_zero, (zero, x0), refl_zero)
    )
    simple = _rewrite(ctx, value.prop.sides[1], on_zero, left_zero, right_zero)
    ctx.exact(chain(ctx, value, simple, group_eq(ctx, simple.prop.sides[1], pmul(x0, y0))))


@real.theorem
def mul_nonneg() -> Prop:
    return ForAll([x, y], le(zero, x) >> (le(zero, y) >> le(zero, mul(x, y))))


@real.proof(mul_nonneg)
def _prove_mul_nonneg(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    hx, hy = ctx.intro(), ctx.intro()
    ctx.rewrite(_use(ctx, mul_of_nonneg, (x0, y0), hx, hy))
    ctx.exact(_law(ctx, pmul_nonneg, x0, y0))


@real.theorem
def mul_pos() -> Prop:
    return ForAll([x, y], lt(zero, x) >> (lt(zero, y) >> lt(zero, mul(x, y))))


@real.proof(mul_pos)
def _prove_mul_pos(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    hx, hy = ctx.intro(), ctx.intro()
    nonneg_x = _use(ctx, le_of_lt, (zero, x0), hx)
    nonneg_y = _use(ctx, le_of_lt, (zero, y0), hy)
    ctx.rewrite(_use(ctx, mul_of_nonneg, (x0, y0), nonneg_x, nonneg_y))
    a0, ma, pa = _pos_elem(ctx, x0, hx)
    b0, mb, pb = _pos_elem(ctx, y0, hy)
    top = R.mul(a0, b0)
    prod = _use(ctx, R.mul_pos, (a0, b0), pa, pb)
    t0 = R.mid(R.zero, top)
    pt = _use(ctx, R.mid_gt, (R.zero, top), prod)
    inside = _pmul_mem(
        ctx, x0, y0, t0, a0, b0, (pa, ma, pb, mb, _use(ctx, R.mid_lt, (R.zero, top), prod))
    )
    ctx.exists(t0)
    outside = ctx.have(~mem(zero, t0))
    with ctx.focus():
        h = ctx.intro()
        ctx.exact(_rat_absurd(ctx, R.zero, t0, pt, _of_zero(ctx, t0, h)))
    ctx.exact(ctx.and_intro(inside, outside))


@real.theorem
def zero_ne_one() -> Prop:
    return ~Eq(zero, one)


@real.proof(zero_ne_one)
def _prove_zero_ne_one(ctx: ProofContext) -> None:
    same = ctx.intro()
    ctx.exact(ctx.mp(_law(ctx, lt_irrefl, one), ctx.subst(same, ctx.thm(zero_lt_one))))


# --- the rationals and multiplication --------------------------------------------------------


@real.theorem
def of_rat_neg() -> Prop:
    return ForAll(a, Eq(of_rat(R.neg(a)), neg(of_rat(a))))


@real.proof(of_rat_neg)
def _prove_of_rat_neg(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    w = Var("_w", Rat)
    total = chain(
        ctx,
        ctx.symm(_law(ctx, of_rat_add, a0, R.neg(a0))),
        ctx.congr(R.ring_eq(ctx, R.add(a0, R.neg(a0)), R.zero), (w, of_rat(w))),
    )
    ctx.exact(_use(ctx, neg_unique, (of_rat(a0), of_rat(R.neg(a0))), total))


@real.theorem
def of_rat_nonneg() -> Prop:
    return ForAll(a, R.le(R.zero, a) >> le(zero, of_rat(a)))


@real.proof(of_rat_nonneg)
def _prove_of_rat_nonneg(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    h = ctx.intro()
    q0 = ctx.intro()
    negative = _of_zero(ctx, q0, ctx.intro())
    below = _use(ctx, R.lt_of_lt_of_le, (q0, R.zero, a0), negative, h)
    ctx.exact(ctx.mp(_into(ctx, mem_of_rat, a0, q0), below))


@real.theorem
def of_rat_pmul() -> Prop:
    return ForAll(
        [a, b],
        R.le(R.zero, a) >> (R.le(R.zero, b) >> Eq(pmul(of_rat(a), of_rat(b)), of_rat(R.mul(a, b)))),
    )


@real.proof(of_rat_pmul)
def _prove_of_rat_pmul(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    ha, hb = ctx.intro(), ctx.intro()
    oa, ob, ab = of_rat(a0), of_rat(b0), R.mul(a0, b0)
    q0, _ = _by_ext(ctx, pmul(oa, ob), of_rat(ab))
    with ctx.focus():
        negative, positive = _pmul_cases(ctx, oa, ob, q0, ctx.intro())
        with ctx.focus():
            nonneg = _use(ctx, R.mul_nonneg, (a0, b0), ha, hb)
            below = _use(ctx, R.lt_of_lt_of_le, (q0, R.zero, ab), negative, nonneg)
            ctx.exact(ctx.mp(_into(ctx, mem_of_rat, ab, q0), below))
        with ctx.focus():
            a1, b1, (pa1, ma1, pb1, mb1, below) = _pmul_parts(ctx, positive)
            aa = ctx.mp(_out(ctx, mem_of_rat, a0, a1), ma1)
            bb = ctx.mp(_out(ctx, mem_of_rat, b0, b1), mb1)
            prod = _use(ctx, R.mul_lt_mul, (a1, b1, a0, b0), pa1, aa, pb1, bb)
            total = _use(ctx, R.lt_trans, (q0, R.mul(a1, b1), ab), below, prod)
            ctx.exact(ctx.mp(_into(ctx, mem_of_rat, ab, q0), total))
    with ctx.focus():
        below = ctx.mp(_out(ctx, mem_of_rat, ab, q0), ctx.intro())
        negative, nonneg = ctx.cases(_rlt(ctx, R.lt_or_le, q0, R.zero))
        with ctx.focus():
            _close_pmul_neg(ctx, oa, ob, q0, negative)
        with ctx.focus():

            def strictly(t: Term, fact: Fact, zero_product: Callable[[], Fact]) -> Fact:
                result = ctx.have(R.lt(R.zero, t))
                with ctx.focus():
                    strict, same = ctx.cases(_use(ctx, R.le_lt_or_eq, (R.zero, t), fact))
                    with ctx.focus():
                        ctx.exact(strict)
                    with ctx.focus():
                        ctx.exfalso()
                        moved = ctx.subst(zero_product(), ctx.subst(ctx.symm(same), below))
                        ctx.exact(ctx.mp(_use(ctx, R.not_lt_of_le, (R.zero, q0), nonneg), moved))
                return result

            pa = strictly(a0, ha, lambda: R.ring_eq(ctx, R.mul(R.zero, b0), R.zero))
            pb = strictly(b0, hb, lambda: R.ring_eq(ctx, R.mul(a0, R.zero), R.zero))
            found = _use(ctx, R.mul_approx, (q0, a0, b0), pa, pb, below)
            c0, rest = ctx.obtain(found)
            d0, rest = ctx.obtain(rest)
            pc, ca, pd, db, qcd = split_conj(ctx, rest, 5)
            mc = ctx.mp(_into(ctx, mem_of_rat, a0, c0), ca)
            md = ctx.mp(_into(ctx, mem_of_rat, b0, d0), db)
            _close_pmul(ctx, oa, ob, q0, c0, d0, (pc, mc, pd, md, qcd))


def _of_rat_spread(ctx: ProofContext, t: Term) -> Fact:
    """of_rat(t) = the same sum and negation of of_rat atoms (by `of_rat_add`, `of_rat_neg`)."""
    args = app_of(t, R.add)
    if args is not None:
        u, v = args
        law = _law(ctx, of_rat_add, u, v)
        parts = (_of_rat_spread(ctx, u), _of_rat_spread(ctx, v))
        return ctx.trans(law, congr_args(ctx, add, (of_rat(u), of_rat(v)), parts))
    args = app_of(t, R.neg)
    if args is not None:
        (u,) = args
        law = _law(ctx, of_rat_neg, u)
        return ctx.trans(law, congr_args(ctx, neg, (of_rat(u),), (_of_rat_spread(ctx, u),)))
    return ctx.refl(of_rat(t))


@real.theorem
def of_rat_mul() -> Prop:
    return ForAll([a, b], Eq(of_rat(R.mul(a, b)), mul(of_rat(a), of_rat(b))))


@real.proof(of_rat_mul)
def _prove_of_rat_mul(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    a1, rest = ctx.obtain(_law(ctx, R.nonneg_split, a0))
    a2, rest = ctx.obtain(rest)
    ha1, ha2, ea = split_conj(ctx, rest, 3)
    b1, rest = ctx.obtain(_law(ctx, R.nonneg_split, b0))
    b2, rest = ctx.obtain(rest)
    hb1, hb2, eb = split_conj(ctx, rest, 3)
    w = Var("_w", Rat)
    value = R.sub(R.add(R.mul(a1, b1), R.mul(a2, b2)), R.add(R.mul(a1, b2), R.mul(a2, b1)))
    left = chain(
        ctx,
        congr_args(ctx, of_rat, (R.mul(a0, b0),), (congr_args(ctx, R.mul, (a0, b0), (ea, eb)),)),
        ctx.congr(R.ring_eq(ctx, R.mul(R.sub(a1, a2), R.sub(b1, b2)), value), (w, of_rat(w))),
        _of_rat_spread(ctx, value),
    )
    sa = ctx.trans(ctx.congr(ea, (w, of_rat(w))), _of_rat_spread(ctx, R.sub(a1, a2)))
    sb = ctx.trans(ctx.congr(eb, (w, of_rat(w))), _of_rat_spread(ctx, R.sub(b1, b2)))
    o1, o2, p1, p2 = of_rat(a1), of_rat(a2), of_rat(b1), of_rat(b2)
    nonneg = [
        _use(ctx, of_rat_nonneg, (t,), h) for t, h in ((a1, ha1), (a2, ha2), (b1, hb1), (b2, hb2))
    ]
    rep = _use(ctx, mul_rep, (o1, o2, p1, p2), *nonneg)
    products = [
        _use(ctx, of_rat_pmul, (s, t), hs, ht)
        for s, hs in ((a1, ha1), (a2, ha2))
        for t, ht in ((b1, hb1), (b2, hb2))
    ]
    right = chain(
        ctx,
        congr_args(ctx, mul, (of_rat(a0), of_rat(b0)), (sa, sb)),
        rep,
        _rewrite(ctx, rep.prop.sides[1], *products),
    )
    ctx.exact(ctx.trans(left, ctx.symm(right)))


# --- the inverse ---------------------------------------------------------------------------


def _pinv_cut(s: Term) -> Term:
    """{q | q < 0 ∨ (∃p. 0 < p ∈ s) ∧ ∃u. 0 < u ∧ u ∉ s ∧ q·u < 1}: the cut of 1/s for s > 0."""
    v = _rat_var("q", s)
    p0, u0 = _rat_var("p", s, v), _rat_var("u", s, v)
    has_positive = Exists(p0, R.lt(R.zero, p0) & mem(s, p0))
    below = Exists(u0, R.lt(R.zero, u0) & (~mem(s, u0) & R.lt(R.mul(v, u0), R.one)))
    return Lam(v, R.lt(v, R.zero) | (has_positive & below))


def _pinv_closure(ctx: ProofContext, x0: Term) -> None:
    ctx.exists(R.sub(R.zero, R.one))
    ctx.left()
    ctx.exact(_below(ctx, R.zero))
    ctx.split()
    p_var = Var("p", Rat)
    has_positive = Exists(p_var, R.lt(R.zero, p_var) & mem(x0, p_var))
    yes, no = em_cases(ctx, has_positive)
    with ctx.focus():
        p0, rest = ctx.obtain(yes)
        pp, mp_ = ctx.and_left(rest), ctx.and_right(rest)
        inv_p_pos, p_inv = R.inverse_facts(ctx, p0, pp)
        w0 = R.inv(p0)
        ctx.exists(w0)
        h = ctx.intro()
        negative, positive = ctx.cases(h)
        with ctx.focus():
            ctx.exact(_rat_absurd(ctx, R.zero, w0, inv_p_pos, negative))
        with ctx.focus():
            u0, rest = ctx.obtain(ctx.and_right(positive))
            _, out, small = split_conj(ctx, rest, 3)
            pu_ = _use(ctx, below_of_out, (x0, p0, u0), mp_, out)  # p < u
            raised = _use(ctx, R.mul_lt_mul_pos, (p0, u0, w0), pu_, inv_p_pos)  # p·w < u·w
            raised = _lt_rewrite(ctx, raised, R.mul(p0, w0), R.mul(w0, u0))
            raised = ctx.subst(p_inv, raised)  # 1 < w·u
            ctx.exact(_rat_absurd(ctx, R.mul(w0, u0), R.one, small, raised))
    with ctx.focus():
        ctx.exists(R.zero)
        h = ctx.intro()
        negative, positive = ctx.cases(h)
        with ctx.focus():
            ctx.exact(ctx.mp(_rlt(ctx, R.lt_irrefl, R.zero), negative))
        with ctx.focus():
            ctx.exact(ctx.mp(no, ctx.and_left(positive)))
    ctx.split()
    q0, r0 = ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    negative, positive = ctx.cases(h1)
    with ctx.focus():
        ctx.left()
        ctx.exact(_use(ctx, R.lt_trans, (q0, r0, R.zero), h2, negative))
    with ctx.focus():
        ctx.right()
        u0, rest = ctx.obtain(ctx.and_right(positive))
        pu, out, small = split_conj(ctx, rest, 3)
        raised = _use(ctx, R.mul_lt_mul_pos, (q0, r0, u0), h2, pu)
        smaller = _use(ctx, R.lt_trans, (R.mul(q0, u0), R.mul(r0, u0), R.one), raised, small)
        ctx.split()
        ctx.exact(ctx.and_left(positive))
        ctx.exists(u0)
        ctx.exact(_conj(ctx, pu, out, smaller))
    q0 = ctx.intro()
    h = ctx.intro()
    negative, positive = ctx.cases(h)
    with ctx.focus():
        m0 = R.mid(q0, R.zero)
        ctx.exists(m0)
        ctx.split()
        ctx.left()
        ctx.exact(_use(ctx, R.mid_lt, (q0, R.zero), negative))
        ctx.exact(_use(ctx, R.mid_gt, (q0, R.zero), negative))
    with ctx.focus():
        u0, rest = ctx.obtain(ctx.and_right(positive))
        pu, out, small = split_conj(ctx, rest, 3)
        inv_u_pos, u_inv = R.inverse_facts(ctx, u0, pu)
        top = R.inv(u0)
        gap = ctx.mp(_out(ctx, R.sub_pos, R.mul(q0, u0), R.one), small)  # 0 < 1 − q·u
        part = _use(ctx, R.mul_pos, (R.sub(R.one, R.mul(q0, u0)), top), gap, inv_u_pos)
        q_top = R.pos_lt(
            ctx, q0, top, R.mul(R.sub(R.one, R.mul(q0, u0)), top), part, [(u_inv, R.neg(q0))]
        )
        m0 = R.mid(q0, top)
        below_top = _use(ctx, R.mid_lt, (q0, top), q_top)
        raised = _use(ctx, R.mul_lt_mul_pos, (m0, top, u0), below_top, pu)  # m·u < inv u·u
        raised = ctx.subst(R.linear(ctx, R.mul(top, u0), R.one, [(u_inv, R.one)]), raised)
        ctx.exists(m0)
        ctx.split()
        ctx.right()
        ctx.split()
        ctx.exact(ctx.and_left(positive))
        ctx.exists(u0)
        ctx.exact(_conj(ctx, pu, out, raised))
        ctx.exact(_use(ctx, R.mid_gt, (q0, top), q_top))


pinv, mem_pinv = _define("pinv", 1, _pinv_cut, _pinv_closure)


def _inv_value(s: Term) -> Term:
    return sub(pinv(s), pinv(neg(s)))


inv = _specified("inv", 1, _inv_value)


def div(s: Term, t: Term) -> Term:
    """s / t, written s · inv(t) (so s/0 = 0)."""
    return mul(s, inv(t))


@real.theorem
def pinv_nonneg() -> Prop:
    return ForAll(x, le(zero, pinv(x)))


@real.proof(pinv_nonneg)
def _prove_pinv_nonneg(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    q0 = ctx.intro()
    negative = _of_zero(ctx, q0, ctx.intro())
    ctx.apply(_into(ctx, mem_pinv, x0, q0))
    ctx.left()
    ctx.exact(negative)


@real.theorem
def pinv_zero() -> Prop:
    """pinv(x) = 0 when x ≤ 0."""
    return ForAll(x, le(x, zero) >> Eq(pinv(x), zero))


@real.proof(pinv_zero)
def _prove_pinv_zero(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    hx = ctx.intro()
    q0, _ = _by_ext(ctx, pinv(x0), zero)
    with ctx.focus():
        negative, positive = ctx.cases(ctx.mp(_out(ctx, mem_pinv, x0, q0), ctx.intro()))
        with ctx.focus():
            ctx.exact(_in_zero(ctx, q0, negative))
        with ctx.focus():
            ctx.exfalso()
            p0, rest = ctx.obtain(ctx.and_left(positive))
            pp, mp_ = ctx.and_left(rest), ctx.and_right(rest)
            below = _of_zero(ctx, p0, ctx.mp(ctx.spec(hx, p0), mp_))
            ctx.exact(_rat_absurd(ctx, R.zero, p0, pp, below))
    with ctx.focus():
        negative = _of_zero(ctx, q0, ctx.intro())
        ctx.apply(_into(ctx, mem_pinv, x0, q0))
        ctx.left()
        ctx.exact(negative)


@real.theorem
def pmul_pinv() -> Prop:
    """pmul(x, pinv(x)) = 1 for x > 0 (uses classical.em through `approx`)."""
    return ForAll(x, lt(zero, x) >> Eq(pmul(x, pinv(x)), one))


@real.proof(pmul_pinv)
def _prove_pmul_pinv(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    hx = ctx.intro()
    k = pinv(x0)
    q0, _ = _by_ext(ctx, pmul(x0, k), one)
    with ctx.focus():
        negative, positive = _pmul_cases(ctx, x0, k, q0, ctx.intro())
        with ctx.focus():
            below = _use(ctx, R.lt_trans, (q0, R.zero, R.one), negative, ctx.thm(R.zero_lt_one))
            ctx.exact(ctx.mp(_into(ctx, mem_of_rat, R.one, q0), below))
        with ctx.focus():
            a0, b0, (pa, ma, pb, mb, below) = _pmul_parts(ctx, positive)
            b_negative, b_positive = ctx.cases(ctx.mp(_out(ctx, mem_pinv, x0, b0), mb))
            with ctx.focus():
                ctx.exfalso()
                ctx.exact(_rat_absurd(ctx, R.zero, b0, pb, b_negative))
            with ctx.focus():
                u0, rest = ctx.obtain(ctx.and_right(b_positive))
                pu, out, small = split_conj(ctx, rest, 3)
                au = _use(ctx, below_of_out, (x0, a0, u0), ma, out)
                raised = _use(ctx, R.mul_lt_mul_pos, (a0, u0, b0), au, pb)  # a·b < u·b
                raised = _lt_rewrite(ctx, raised, R.mul(a0, b0), R.mul(b0, u0))
                ab_one = _use(ctx, R.lt_trans, (R.mul(a0, b0), R.mul(b0, u0), R.one), raised, small)
                total = _use(ctx, R.lt_trans, (q0, R.mul(a0, b0), R.one), below, ab_one)
                ctx.exact(ctx.mp(_into(ctx, mem_of_rat, R.one, q0), total))
    with ctx.focus():
        q_one = ctx.mp(_out(ctx, mem_of_rat, R.one, q0), ctx.intro())
        negative, nonneg = ctx.cases(_rlt(ctx, R.lt_or_le, q0, R.zero))
        with ctx.focus():
            _close_pmul_neg(ctx, x0, k, q0, negative)
        with ctx.focus():
            p0, mp_, pp = _pos_elem(ctx, x0, hx)
            e0, rest = ctx.obtain(_use(ctx, R.inv_approx, (q0, p0), nonneg, q_one, pp))
            e_pos, estimate = ctx.and_left(rest), ctx.and_right(rest)
            a0, rest = ctx.obtain(_use(ctx, approx, (x0, e0), e_pos))
            ma, out = ctx.and_left(rest), ctx.and_right(rest)
            u0 = R.add(a0, e0)
            pu_ = _use(ctx, below_of_out, (x0, p0, u0), mp_, out)  # p < u
            pu = _use(ctx, R.lt_trans, (R.zero, p0, u0), pp, pu_)
            b0, rest = ctx.obtain(ctx.mp(ctx.spec(estimate, a0), pu_))
            pa, pb, q_ab, bu = split_conj(ctx, rest, 4)
            mb = ctx.have(mem(k, b0))
            with ctx.focus():
                ctx.apply(_into(ctx, mem_pinv, x0, b0))
                ctx.right()
                ctx.split()
                ctx.exists(p0)
                ctx.exact(ctx.and_intro(pp, mp_))
                ctx.exists(u0)
                ctx.exact(_conj(ctx, pu, out, bu))
            _close_pmul(ctx, x0, k, q0, a0, b0, (pa, ma, pb, mb, q_ab))


@real.theorem
def inv_zero() -> Prop:
    return Eq(inv(zero), zero)


@real.proof(inv_zero)
def _prove_inv_zero(ctx: ProofContext) -> None:
    refl_zero = _law(ctx, le_refl, zero)
    at_zero = _use(ctx, pinv_zero, (zero,), refl_zero)
    at_neg = ctx.trans(ctx.congr(_law(ctx, neg_zero), (_v, pinv(_v))), at_zero)
    value = _law(ctx, inv, zero)
    simple = _rewrite(ctx, value.prop.sides[1], at_neg, at_zero)
    ctx.exact(chain(ctx, value, simple, group_eq(ctx, simple.prop.sides[1], zero)))


@real.theorem
def mul_inv() -> Prop:
    """x ≠ 0 → x · inv(x) = 1 (uses classical.em)."""
    return ForAll(x, ~Eq(x, zero) >> Eq(mul(x, inv(x)), one))


def _lt_of_le_ne(ctx: ProofContext, s: Term, t: Term, below: Fact, different: Fact) -> Fact:
    """s < t from s ≤ t and s ≠ t."""
    return ctx.mp(_iff(ctx, lt_iff_le_ne, s, t)[1], ctx.and_intro(below, different))


@real.proof(mul_inv)
def _prove_mul_inv(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    nonzero = ctx.intro()
    nonneg, nonpos = ctx.cases(_law(ctx, le_total, zero, x0))
    value = _law(ctx, inv, x0)
    with ctx.focus():
        different = ctx.have(~Eq(zero, x0))
        with ctx.focus():
            same = ctx.intro()
            ctx.exact(ctx.mp(nonzero, ctx.symm(same)))
        positive = _lt_of_le_ne(ctx, zero, x0, nonneg, different)
        other = _use(ctx, pinv_zero, (neg(x0),), _use(ctx, neg_nonpos, (x0,), nonneg))
        simple = _rewrite(ctx, value.prop.sides[1], other)
        inverse = chain(ctx, value, simple, group_eq(ctx, simple.prop.sides[1], pinv(x0)))
        ctx.exact(
            chain(
                ctx,
                ctx.congr(inverse, (_v, mul(x0, _v))),
                _use(ctx, mul_of_nonneg, (x0, pinv(x0)), nonneg, _law(ctx, pinv_nonneg, x0)),
                _use(ctx, pmul_pinv, (x0,), positive),
            )
        )
    with ctx.focus():
        n0 = neg(x0)
        flipped = _use(ctx, neg_nonneg, (x0,), nonpos)
        different = ctx.have(~Eq(zero, n0))
        with ctx.focus():
            same = ctx.intro()
            back = chain(  # x = 0
                ctx,
                ctx.symm(_law(ctx, neg_neg, x0)),
                ctx.congr(ctx.symm(same), (_v, neg(_v))),
                _law(ctx, neg_zero),
            )
            ctx.exact(ctx.mp(nonzero, back))
        positive = _lt_of_le_ne(ctx, zero, n0, flipped, different)
        this = _use(ctx, pinv_zero, (x0,), nonpos)
        simple = _rewrite(ctx, value.prop.sides[1], this)  # inv x = 0 − pinv(−x)
        ctx.exact(
            chain(
                ctx,
                ctx.congr(ctx.trans(value, simple), (_v, mul(x0, _v))),
                ring_eq(ctx, mul(x0, simple.prop.sides[1]), mul(n0, pinv(n0))),
                _use(ctx, mul_of_nonneg, (n0, pinv(n0)), flipped, _law(ctx, pinv_nonneg, n0)),
                _use(ctx, pmul_pinv, (n0,), positive),
            )
        )


# --- square roots ---------------------------------------------------------------------------


def _sqrt_cut(s: Term) -> Term:
    """{q | q < 0 ∨ q·q ∈ s}: the cut of √s for s ≥ 0."""
    v = _rat_var("q", s)
    return Lam(v, R.lt(v, R.zero) | mem(s, R.mul(v, v)))


def _sqrt_closure(ctx: ProofContext, x0: Term) -> None:
    ctx.exists(R.sub(R.zero, R.one))
    ctx.left()
    ctx.exact(_below(ctx, R.zero))
    ctx.split()
    u0, rest = ctx.obtain(_law(ctx, out_pos, x0))
    pu, out = ctx.and_left(rest), ctx.and_right(rest)
    w0 = R.add(u0, R.one)
    pw = _use(ctx, R.add_pos, (u0, R.one), pu, ctx.thm(R.zero_lt_one))
    ctx.exists(w0)
    h = ctx.intro()
    negative, square = ctx.cases(h)
    with ctx.focus():
        ctx.exact(_rat_absurd(ctx, R.zero, w0, pw, negative))
    with ctx.focus():
        extra = R.add(R.mul(u0, u0), R.add(u0, R.one))  # (u + 1)² = u + extra
        extra_pos = _use(
            ctx,
            R.add_pos,
            (R.mul(u0, u0), R.add(u0, R.one)),
            _use(ctx, R.mul_pos, (u0, u0), pu, pu),
            pw,
        )
        below = R.pos_lt(ctx, u0, R.mul(w0, w0), extra, extra_pos)
        ctx.exact(ctx.mp(out, _use(ctx, cut_down, (x0, u0, R.mul(w0, w0)), square, below)))
    ctx.split()
    q0, r0 = ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    negative, square = ctx.cases(h1)
    with ctx.focus():
        ctx.left()
        ctx.exact(_use(ctx, R.lt_trans, (q0, r0, R.zero), h2, negative))
    with ctx.focus():
        q_negative, q_nonneg = ctx.cases(_rlt(ctx, R.lt_or_le, q0, R.zero))
        with ctx.focus():
            ctx.left()
            ctx.exact(q_negative)
        with ctx.focus():
            ctx.right()
            smaller = _use(ctx, R.sq_lt, (q0, r0), q_nonneg, h2)
            ctx.exact(_use(ctx, cut_down, (x0, R.mul(q0, q0), R.mul(r0, r0)), square, smaller))
    q0 = ctx.intro()
    h = ctx.intro()
    q_negative, q_nonneg = ctx.cases(_rlt(ctx, R.lt_or_le, q0, R.zero))
    with ctx.focus():
        m0 = R.mid(q0, R.zero)
        ctx.exists(m0)
        ctx.split()
        ctx.left()
        ctx.exact(_use(ctx, R.mid_lt, (q0, R.zero), q_negative))
        ctx.exact(_use(ctx, R.mid_gt, (q0, R.zero), q_negative))
    with ctx.focus():
        negative, square = ctx.cases(h)
        with ctx.focus():
            ctx.exfalso()
            ctx.exact(ctx.mp(_use(ctx, R.not_lt_of_le, (R.zero, q0), q_nonneg), negative))
        with ctx.focus():
            t0, rest = ctx.obtain(_use(ctx, cut_open, (x0, R.mul(q0, q0)), square))
            mt, qt = ctx.and_left(rest), ctx.and_right(rest)
            r0, rest = ctx.obtain(_use(ctx, R.sq_open, (q0, t0), q_nonneg, qt))
            qr, rt = ctx.and_left(rest), ctx.and_right(rest)
            ctx.exists(r0)
            ctx.split()
            ctx.right()
            ctx.exact(_use(ctx, cut_down, (x0, R.mul(r0, r0), t0), mt, rt))
            ctx.exact(qr)


sqrt, mem_sqrt = _define("sqrt", 1, _sqrt_cut, _sqrt_closure)


@real.theorem
def sqrt_nonneg() -> Prop:
    return ForAll(x, le(zero, sqrt(x)))


@real.proof(sqrt_nonneg)
def _prove_sqrt_nonneg(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    q0 = ctx.intro()
    negative = _of_zero(ctx, q0, ctx.intro())
    ctx.apply(_into(ctx, mem_sqrt, x0, q0))
    ctx.left()
    ctx.exact(negative)


def _square_in(ctx: ProofContext, x0: Term, a0: Term, member: Fact, positive: Fact) -> Fact:
    """a·a ∈ x from a ∈ sqrt(x) and 0 < a."""
    result = ctx.have(mem(x0, R.mul(a0, a0)))
    with ctx.focus():
        negative, square = ctx.cases(ctx.mp(_out(ctx, mem_sqrt, x0, a0), member))
        with ctx.focus():
            ctx.exfalso()
            ctx.exact(_rat_absurd(ctx, R.zero, a0, positive, negative))
        with ctx.focus():
            ctx.exact(square)
    return result


@real.theorem
def sqrt_mul_self() -> Prop:
    """√x · √x = x for x ≥ 0 (uses classical.em through `approx`)."""
    return ForAll(x, le(zero, x) >> Eq(mul(sqrt(x), sqrt(x)), x))


@real.proof(sqrt_mul_self)
def _prove_sqrt_mul_self(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    hx = ctx.intro()
    s0 = sqrt(x0)
    s_nonneg = _law(ctx, sqrt_nonneg, x0)
    ctx.rewrite(_use(ctx, mul_of_nonneg, (s0, s0), s_nonneg, s_nonneg))
    q0, _ = _by_ext(ctx, pmul(s0, s0), x0)
    with ctx.focus():
        negative, positive = _pmul_cases(ctx, s0, s0, q0, ctx.intro())
        with ctx.focus():
            ctx.exact(ctx.mp(ctx.spec(hx, q0), _in_zero(ctx, q0, negative)))
        with ctx.focus():
            a0, b0, (pa, ma, pb, mb, below) = _pmul_parts(ctx, positive)
            smaller, larger = ctx.cases(_rlt(ctx, R.lt_or_le, a0, b0))
            with ctx.focus():
                raised = _use(ctx, R.mul_lt_mul_pos, (a0, b0, b0), smaller, pb)  # a·b < b·b
                total = _use(ctx, R.lt_trans, (q0, R.mul(a0, b0), R.mul(b0, b0)), below, raised)
                square = _square_in(ctx, x0, b0, mb, pb)
                ctx.exact(_use(ctx, cut_down, (x0, q0, R.mul(b0, b0)), square, total))
            with ctx.focus():
                total = _use(ctx, R.lt_mul_of_le, (q0, a0, b0, a0), below, pa, larger)
                square = _square_in(ctx, x0, a0, ma, pa)
                ctx.exact(_use(ctx, cut_down, (x0, q0, R.mul(a0, a0)), square, total))
    with ctx.focus():
        member = ctx.intro()
        negative, nonneg = ctx.cases(_rlt(ctx, R.lt_or_le, q0, R.zero))
        with ctx.focus():
            _close_pmul_neg(ctx, s0, s0, q0, negative)
        with ctx.focus():
            t0, rest = ctx.obtain(_use(ctx, cut_open, (x0, q0), member))
            mt, qt = ctx.and_left(rest), ctx.and_right(rest)
            pt = _use(ctx, R.lt_of_le_of_lt, (R.zero, q0, t0), nonneg, qt)
            zero_in = ctx.have(mem(s0, R.zero))
            with ctx.focus():
                ctx.apply(_into(ctx, mem_sqrt, x0, R.zero))
                ctx.right()
                small = _lt_rewrite(ctx, pt, R.mul(R.zero, R.zero), t0)
                ctx.exact(_use(ctx, cut_down, (x0, R.mul(R.zero, R.zero), t0), mt, small))
            v0, hv = ctx.obtain(_law(ctx, cut_proper, s0))
            pv = _use(ctx, below_of_out, (s0, R.zero, v0), zero_in, hv)
            e0, rest = ctx.obtain(_use(ctx, R.sq_approx, (q0, t0, v0), qt, pv))
            e_pos, estimate = ctx.and_left(rest), ctx.and_right(rest)
            a1, rest = ctx.obtain(_use(ctx, approx, (s0, e0), e_pos))
            ma1, out1 = ctx.and_left(rest), ctx.and_right(rest)
            a_var = Var("a", Rat)
            good = ctx.have(
                Exists(a_var, R.le(R.zero, a_var) & (mem(s0, a_var) & ~mem(s0, R.add(a_var, e0))))
            )
            with ctx.focus():
                a_negative, a_nonneg = ctx.cases(_rlt(ctx, R.lt_or_le, a1, R.zero))
                with ctx.focus():
                    ctx.exists(R.zero)
                    outside = ctx.have(~mem(s0, R.add(R.zero, e0)))
                    with ctx.focus():
                        hh = ctx.intro()
                        lower = _shift_left(ctx, a_negative, e0, R.add(a1, e0), R.add(R.zero, e0))
                        ctx.exact(
                            ctx.mp(
                                out1,
                                _use(
                                    ctx, cut_down, (s0, R.add(a1, e0), R.add(R.zero, e0)), hh, lower
                                ),
                            )
                        )
                    ctx.exact(_conj(ctx, _rlt(ctx, R.le_refl, R.zero), zero_in, outside))
                with ctx.focus():
                    ctx.exists(a1)
                    ctx.exact(_conj(ctx, a_nonneg, ma1, out1))
            a0, rest = ctx.obtain(good)
            a_nonneg, ma, out = split_conj(ctx, rest, 3)
            b0 = R.add(a0, e0)
            not_square = ctx.have(~mem(x0, R.mul(b0, b0)))
            with ctx.focus():
                hh = ctx.intro()
                inside = ctx.have(mem(s0, b0))
                with ctx.focus():
                    ctx.apply(_into(ctx, mem_sqrt, x0, b0))
                    ctx.right()
                    ctx.exact(hh)
                ctx.exact(ctx.mp(out, inside))
            t_bb = _use(ctx, below_of_out, (x0, t0, R.mul(b0, b0)), mt, not_square)
            av = _use(ctx, below_of_out, (s0, a0, v0), ma, hv)
            q_aa = _mp(ctx, ctx.spec(estimate, a0), a_nonneg, av, t_bb)
            pa = ctx.have(R.lt(R.zero, a0))
            with ctx.focus():
                strict, same = ctx.cases(_use(ctx, R.le_lt_or_eq, (R.zero, a0), a_nonneg))
                with ctx.focus():
                    ctx.exact(strict)
                with ctx.focus():
                    ctx.exfalso()
                    moved = ctx.subst(ctx.symm(same), q_aa)  # q < 0·0
                    moved = _lt_rewrite(ctx, moved, q0, R.zero)
                    ctx.exact(ctx.mp(_use(ctx, R.not_lt_of_le, (R.zero, q0), nonneg), moved))
            _close_pmul(ctx, s0, s0, q0, a0, a0, (pa, ma, pa, ma, q_aa))


@real.theorem
def sqrt_unique() -> Prop:
    """A non-negative y with y·y = x is √x (uses classical.em)."""
    return ForAll([x, y], le(zero, y) >> (Eq(mul(y, y), x) >> Eq(y, sqrt(x))))


@real.proof(sqrt_unique)
def _prove_sqrt_unique(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    hy, square = ctx.intro(), ctx.intro()
    s0 = sqrt(x0)
    hx = ctx.subst(square, _use(ctx, mul_nonneg, (y0, y0), hy, hy))
    hs = _law(ctx, sqrt_nonneg, x0)
    same_square = ctx.trans(square, ctx.symm(_use(ctx, sqrt_mul_self, (x0,), hx)))  # y·y = s·s
    total = add(y0, s0)
    vanish, nonzero = em_cases(ctx, Eq(total, zero))
    with ctx.focus():

        def at_zero(t: Term, other: Term, low: Fact, sum_le: Fact) -> Fact:
            upper = ctx.subst(vanish, sum_le)  # t ≤ 0
            return _use(ctx, le_antisymm, (t, zero), upper, low)

        y_le = _use(ctx, le_add_of_nonneg, (s0, y0), hs)  # y ≤ s + y
        y_le = ctx.subst(_law(ctx, add_comm, s0, y0), y_le)
        s_le = _use(ctx, le_add_of_nonneg, (y0, s0), hy)  # s ≤ y + s
        ctx.exact(ctx.trans(at_zero(y0, s0, hy, y_le), ctx.symm(at_zero(s0, y0, hs, s_le))))
    with ctx.focus():
        inverse = _use(ctx, mul_inv, (total,), nonzero)
        product = chain(  # (y − s)(y + s) = 0
            ctx,
            ring_eq(ctx, mul(sub(y0, s0), total), sub(mul(y0, y0), mul(s0, s0))),
            ctx.congr(same_square, (_v, sub(_v, mul(s0, s0)))),
            ring_eq(ctx, sub(mul(s0, s0), mul(s0, s0)), zero),
        )
        diff = linear(ctx, sub(y0, s0), zero, [(product, inv(total)), (inverse, neg(sub(y0, s0)))])
        ctx.exact(linear(ctx, y0, s0, [(diff, one)]))


# --- notation (language-spec §23) ------------------------------------------------------


def literal(value: int) -> Term:
    """The integer `value` as a real number built from 0 and 1 (binary: 2·k or 2·k + 1), so
    that `ring_eq` computes with it. Rational constants of_rat(p/q) stay atoms."""
    if type(value) is not int:
        raise AxwTypeError(f"Real literal expects an int, got {value!r}")
    if value < 0:
        return as_term(neg(literal(-value)))
    if value <= 1:
        return zero if value == 0 else one
    two = as_term(add(one, one))
    half, rest = divmod(value, 2)
    doubled = two if half == 1 else as_term(mul(two, literal(half)))
    return as_term(add(doubled, one)) if rest else doubled


def _constant(term: Term) -> Fraction | None:
    if term == zero:
        return Fraction(0)
    if term == one:
        return Fraction(1)
    return None


register(
    Real,
    __name__,
    add=add,
    mul=mul,
    neg=neg,
    le=le,
    lt=lt,
    literal=literal,
    ring=ring_eq,
    view=view_of(add, mul, neg, _constant),
    interpreted={inv.name: "inv"},  # 1/x with 1/0 = 0: inv_zero, mul_inv
)
Real.literal = literal


# --- LaTeX display (tooling-spec §5.3) --------------------------------------------------

typeset(Real, r"\mathbb{R}")
typeset(inv, r"#1^{-1}")  # div(s, t) is shown as written, s · t⁻¹
typeset(sqrt, r"\sqrt{#1}")
typeset(of_rat, r"#1")
