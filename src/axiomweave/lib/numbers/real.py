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
from typing import Any

from axiomweave import Eq, Exists, ForAll, Fun, Iff, Lam, Prop, Term, Theory, Var
from axiomweave.errors import AxwTypeError
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.arithmetic.peano import Nat
from axiomweave.lib.arithmetic.peano import zero as nzero
from axiomweave.lib.logic.classical import P as EM_P
from axiomweave.lib.logic.classical import classical, em
from axiomweave.lib.numbers import rational as R
from axiomweave.lib.numbers.quotient import as_prop, as_term, chain, split_conj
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
