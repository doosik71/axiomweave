"""Basic real analysis `num.analysis` (M12e, language-spec §22, logic-spec §19.8).

Sequences are functions Nat → Real and real functions are Real → Real. Convergence, Cauchy
sequences and continuity are abbreviations outside the kernel, like `le` on Nat:
`tends(s, l)` builds ∀e. 0 < e → ∃N. ∀n. N ≤ n → |s(n) − l| < e, and `continuous_at(f, x)`
builds ∀e. 0 < e → ∃d. 0 < d ∧ ∀y. |y − x| < d → |f y − f x| < e. The only new
constant is the absolute value `abs`, a constant specification with |x| = x⁺ + x⁻. There are
no new axioms; case splits on the order use `classical.em` (through `le_total` and the field
laws of `num.real`), and the axiom dependencies show where.
"""

from collections.abc import Sequence
from typing import Any

from axiomweave import Eq, Exists, ForAll, Fun, Iff, Lam, Prop, Term, Theory, Var
from axiomweave.errors import AxwTypeError
from axiomweave.language.linarith import LinearLaws, rule
from axiomweave.language.linform import declare_identities
from axiomweave.language.notation import register, typeset
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.arithmetic import order as NO
from axiomweave.lib.arithmetic import peano as PE
from axiomweave.lib.arithmetic.peano import Nat
from axiomweave.lib.numbers import real as RE
from axiomweave.lib.numbers.quotient import as_prop, as_term, chain, congr_args
from axiomweave.lib.numbers.real import Real, add, inv, le, lt, mul, neg, one, sub, zero

analysis = Theory("num.analysis", imports=[RE.real])

x, y, u, v = (Var(name, Real) for name in "xyuv")
e, k = Var("e", Real), Var("K", Real)
Seq = Fun(Nat, Real)
s, t = Var("s", Seq), Var("t", Seq)
L, M = Var("L", Real), Var("M", Real)
NatPred = Fun(Nat, Prop)
P, Q = Var("P", NatPred), Var("Q", NatPred)
_n = Var("n", Nat)


def _var(base: str, sort: Any, *avoid: Term) -> Term:
    """A variable named `base` (or base1, base2, …) free in none of `avoid`."""
    taken = {name for term in avoid for name, _ in term.free_vars()}
    name, i = base, 0
    while name in taken:
        i += 1
        name = f"{base}{i}"
    return Var(name, sort)


def _law(ctx: ProofContext, handle: Any, *terms: Term) -> Fact:
    return ctx.spec(ctx.thm(handle), *terms) if terms else ctx.thm(handle)


def _use(ctx: ProofContext, handle: Any, terms: Sequence[Term], *facts: Fact) -> Fact:
    """Instantiate a theorem and discharge its hypotheses in order."""
    fact = _law(ctx, handle, *terms)
    for arg in facts:
        fact = ctx.mp(fact, arg)
    return fact


def _equal(ctx: ProofContext, lhs: Term, rhs: Term, facts: Sequence[tuple[Fact, Term]]) -> Fact:
    if facts:
        return RE.linear(ctx, lhs, rhs, list(facts))
    return ctx.refl(lhs) if lhs == rhs else RE.ring_eq(ctx, lhs, rhs)


# --- order ----------------------------------------------------------------------------------


@analysis.theorem
def lt_trans() -> Prop:
    return ForAll([x, y, u], lt(x, y) >> (lt(y, u) >> lt(x, u)))


@analysis.proof(lt_trans)
def _prove_lt_trans(ctx: ProofContext) -> None:
    ctx.intro()
    y0, u0 = ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    q0, hq = ctx.obtain(h1)  # q ∈ y, q ∉ x
    p0, hp = ctx.obtain(h2)  # p ∈ u, p ∉ y
    below = _use(ctx, RE.below_of_out, (y0, q0, p0), ctx.and_left(hq), ctx.and_right(hp))
    inside = _use(ctx, RE.cut_down, (u0, q0, p0), ctx.and_left(hp), below)
    ctx.exists(q0)
    ctx.exact(ctx.and_intro(inside, ctx.and_right(hq)))


@analysis.theorem
def lt_of_lt_of_le() -> Prop:
    return ForAll([x, y, u], lt(x, y) >> (le(y, u) >> lt(x, u)))


@analysis.proof(lt_of_lt_of_le)
def _prove_lt_of_lt_of_le(ctx: ProofContext) -> None:
    for _ in range(3):
        ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    q0, hq = ctx.obtain(h1)
    ctx.exists(q0)
    ctx.exact(ctx.and_intro(ctx.mp(ctx.spec(h2, q0), ctx.and_left(hq)), ctx.and_right(hq)))


@analysis.theorem
def lt_of_le_of_lt() -> Prop:
    return ForAll([x, y, u], le(x, y) >> (lt(y, u) >> lt(x, u)))


@analysis.proof(lt_of_le_of_lt)
def _prove_lt_of_le_of_lt(ctx: ProofContext) -> None:
    x0, _, _ = ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    q0, hq = ctx.obtain(h2)  # q ∈ u, q ∉ y
    ctx.exists(q0)
    outside = ctx.have(~RE.mem(x0, q0))
    with ctx.focus():
        inside = ctx.intro()
        ctx.exact(ctx.mp(ctx.and_right(hq), ctx.mp(ctx.spec(h1, q0), inside)))
    ctx.exact(ctx.and_intro(ctx.and_left(hq), outside))


@analysis.theorem
def lt_or_le() -> Prop:
    """x < y or y ≤ x (uses classical.em)."""
    return ForAll([x, y], lt(x, y) | le(y, x))


@analysis.proof(lt_or_le)
def _prove_lt_or_le(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    yes, no = RE.em_cases(ctx, lt(x0, y0))
    with ctx.focus():
        ctx.left()
        ctx.exact(yes)
    with ctx.focus():
        ctx.right()
        q0 = ctx.intro()
        in_y = ctx.intro()
        inside, outside = RE.em_cases(ctx, RE.mem(x0, q0))
        with ctx.focus():
            ctx.exact(inside)
        with ctx.focus():
            ctx.exfalso()
            witness = ctx.have(lt(x0, y0))
            with ctx.focus():
                ctx.exists(q0)
                ctx.exact(ctx.and_intro(in_y, outside))
            ctx.exact(ctx.mp(no, witness))


@analysis.theorem
def add_lt_add_left() -> Prop:
    return ForAll([x, y, u], lt(x, y) >> lt(add(u, x), add(u, y)))


@analysis.proof(add_lt_add_left)
def _prove_add_lt_add_left(ctx: ProofContext) -> None:
    x0, y0, u0 = ctx.intro(), ctx.intro(), ctx.intro()
    h = ctx.intro()
    below = _use(ctx, RE.add_le_add_left, (x0, y0, u0), _use(ctx, RE.le_of_lt, (x0, y0), h))
    different = ctx.have(~Eq(add(u0, x0), add(u0, y0)))
    with ctx.focus():
        same = ctx.intro()
        w = _var("_w", Real, x0, y0, u0)
        moved = ctx.congr(same, (w, add(neg(u0), w)))
        equal = chain(
            ctx,
            RE.group_eq(ctx, x0, add(neg(u0), add(u0, x0))),
            moved,
            RE.group_eq(ctx, add(neg(u0), add(u0, y0)), y0),
        )
        ctx.exact(ctx.mp(_law(ctx, RE.lt_irrefl, y0), ctx.subst(equal, h)))
    both = _law(ctx, RE.lt_iff_le_ne, add(u0, x0), add(u0, y0))
    ctx.exact(ctx.mp(ctx.and_right(both), ctx.and_intro(below, different)))


@analysis.theorem
def lt_add_pos() -> Prop:
    return ForAll([x, y], lt(zero, y) >> lt(x, add(x, y)))


@analysis.proof(lt_add_pos)
def _prove_lt_add_pos(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    raised = _use(ctx, add_lt_add_left, (zero, y0, x0), ctx.intro())  # x + 0 < x + y
    ctx.exact(ctx.subst(_law(ctx, RE.add_zero, x0), raised))


@analysis.theorem
def sub_pos() -> Prop:
    return ForAll([x, y], lt(x, y) >> lt(zero, sub(y, x)))


@analysis.proof(sub_pos)
def _prove_sub_pos(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    raised = _use(ctx, add_lt_add_left, (x0, y0, neg(x0)), ctx.intro())  # −x + x < −x + y
    raised = ctx.subst(RE.group_eq(ctx, add(neg(x0), x0), zero), raised)
    ctx.exact(ctx.subst(RE.group_eq(ctx, add(neg(x0), y0), sub(y0, x0)), raised))


@analysis.theorem
def sub_nonneg() -> Prop:
    return ForAll([x, y], le(x, y) >> le(zero, sub(y, x)))


@analysis.proof(sub_nonneg)
def _prove_sub_nonneg(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    raised = _use(ctx, RE.add_le_add_left, (x0, y0, neg(x0)), ctx.intro())
    raised = ctx.subst(RE.group_eq(ctx, add(neg(x0), x0), zero), raised)
    ctx.exact(ctx.subst(RE.group_eq(ctx, add(neg(x0), y0), sub(y0, x0)), raised))


def lt_by(
    ctx: ProofContext,
    lo: Term,
    hi: Term,
    gap: Term,
    pos: Fact,
    facts: Sequence[tuple[Fact, Term]] = (),
) -> Fact:
    """lo < hi from pos : 0 < gap when lo + gap = hi (a ring identity, or `linear` with
    facts)."""
    raised = _use(ctx, lt_add_pos, (lo, gap), pos)
    w = _var("_w", Real, lo, hi, gap)
    return ctx.subst(_equal(ctx, add(lo, gap), hi, facts), raised, (w, lt(lo, w)))


def le_by(
    ctx: ProofContext,
    lo: Term,
    hi: Term,
    gap: Term,
    nonneg: Fact,
    facts: Sequence[tuple[Fact, Term]] = (),
) -> Fact:
    """lo ≤ hi from nonneg : 0 ≤ gap when gap + lo = hi."""
    raised = _use(ctx, RE.le_add_of_nonneg, (gap, lo), nonneg)
    w = _var("_w", Real, lo, hi, gap)
    return ctx.subst(_equal(ctx, add(gap, lo), hi, facts), raised, (w, le(lo, w)))


def gap_pos(ctx: ProofContext, lo: Term, hi: Term, fact: Fact) -> Fact:
    """0 < hi − lo from lo < hi."""
    return _use(ctx, sub_pos, (lo, hi), fact)


def gap_nonneg(ctx: ProofContext, lo: Term, hi: Term, fact: Fact) -> Fact:
    """0 ≤ hi − lo from lo ≤ hi."""
    return _use(ctx, sub_nonneg, (lo, hi), fact)


@analysis.theorem
def add_pos() -> Prop:
    return ForAll([x, y], lt(zero, x) >> (lt(zero, y) >> lt(zero, add(x, y))))


@analysis.proof(add_pos)
def _prove_add_pos(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    hx, hy = ctx.intro(), ctx.intro()
    raised = _use(ctx, lt_add_pos, (x0, y0), hy)
    ctx.exact(_use(ctx, lt_trans, (zero, x0, add(x0, y0)), hx, raised))


@analysis.theorem
def add_pos_of_nonneg() -> Prop:
    return ForAll([x, y], le(zero, x) >> (lt(zero, y) >> lt(zero, add(x, y))))


@analysis.proof(add_pos_of_nonneg)
def _prove_add_pos_of_nonneg(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    hx, hy = ctx.intro(), ctx.intro()
    raised = _use(ctx, lt_add_pos, (x0, y0), hy)
    ctx.exact(_use(ctx, lt_of_le_of_lt, (zero, x0, add(x0, y0)), hx, raised))


@analysis.theorem
def add_lt_add() -> Prop:
    return ForAll([x, y, u, v], lt(x, y) >> (lt(u, v) >> lt(add(x, u), add(y, v))))


@analysis.proof(add_lt_add)
def _prove_add_lt_add(ctx: ProofContext) -> None:
    x0, y0, u0, v0 = (ctx.intro() for _ in range(4))
    h1, h2 = ctx.intro(), ctx.intro()
    first, second = sub(y0, x0), sub(v0, u0)
    pos = _use(ctx, add_pos, (first, second), gap_pos(ctx, x0, y0, h1), gap_pos(ctx, u0, v0, h2))
    ctx.exact(lt_by(ctx, add(x0, u0), add(y0, v0), add(first, second), pos))


@analysis.theorem
def add_lt_add_of_lt_of_le() -> Prop:
    return ForAll([x, y, u, v], lt(x, y) >> (le(u, v) >> lt(add(x, u), add(y, v))))


@analysis.proof(add_lt_add_of_lt_of_le)
def _prove_add_lt_add_of_lt_of_le(ctx: ProofContext) -> None:
    x0, y0, u0, v0 = (ctx.intro() for _ in range(4))
    h1, h2 = ctx.intro(), ctx.intro()
    first, second = sub(v0, u0), sub(y0, x0)
    pos = _use(
        ctx,
        add_pos_of_nonneg,
        (first, second),
        gap_nonneg(ctx, u0, v0, h2),
        gap_pos(ctx, x0, y0, h1),
    )
    ctx.exact(lt_by(ctx, add(x0, u0), add(y0, v0), add(first, second), pos))


@analysis.theorem
def add_le_add() -> Prop:
    return ForAll([x, y, u, v], le(x, y) >> (le(u, v) >> le(add(x, u), add(y, v))))


@analysis.proof(add_le_add)
def _prove_add_le_add(ctx: ProofContext) -> None:
    x0, y0, u0, v0 = (ctx.intro() for _ in range(4))
    h1, h2 = ctx.intro(), ctx.intro()
    first, second = sub(y0, x0), sub(v0, u0)
    nonneg = _use(
        ctx,
        RE.add_nonneg,
        (first, second),
        gap_nonneg(ctx, x0, y0, h1),
        gap_nonneg(ctx, u0, v0, h2),
    )
    ctx.exact(le_by(ctx, add(x0, u0), add(y0, v0), add(first, second), nonneg))


# --- order and multiplication ---------------------------------------------------------------


@analysis.theorem
def mul_le_mul_right() -> Prop:
    return ForAll([x, y, u], le(x, y) >> (le(zero, u) >> le(mul(x, u), mul(y, u))))


@analysis.proof(mul_le_mul_right)
def _prove_mul_le_mul_right(ctx: ProofContext) -> None:
    x0, y0, u0 = ctx.intro(), ctx.intro(), ctx.intro()
    h, hu = ctx.intro(), ctx.intro()
    gap = mul(sub(y0, x0), u0)
    nonneg = _use(ctx, RE.mul_nonneg, (sub(y0, x0), u0), gap_nonneg(ctx, x0, y0, h), hu)
    ctx.exact(le_by(ctx, mul(x0, u0), mul(y0, u0), gap, nonneg))


@analysis.theorem
def mul_le_mul() -> Prop:
    """0 ≤ x ≤ y and 0 ≤ u ≤ v give x·u ≤ y·v."""
    return ForAll(
        [x, y, u, v],
        le(zero, x) >> (le(x, y) >> (le(zero, u) >> (le(u, v) >> le(mul(x, u), mul(y, v))))),
    )


@analysis.proof(mul_le_mul)
def _prove_mul_le_mul(ctx: ProofContext) -> None:
    x0, y0, u0, v0 = (ctx.intro() for _ in range(4))
    hx, hxy, hu, huv = (ctx.intro() for _ in range(4))
    hv = _use(ctx, RE.le_trans, (zero, u0, v0), hu, huv)
    first = mul(x0, sub(v0, u0))
    second = mul(sub(y0, x0), v0)
    nonneg = _use(
        ctx,
        RE.add_nonneg,
        (first, second),
        _use(ctx, RE.mul_nonneg, (x0, sub(v0, u0)), hx, gap_nonneg(ctx, u0, v0, huv)),
        _use(ctx, RE.mul_nonneg, (sub(y0, x0), v0), gap_nonneg(ctx, x0, y0, hxy), hv),
    )
    ctx.exact(le_by(ctx, mul(x0, u0), mul(y0, v0), add(first, second), nonneg))


@analysis.theorem
def mul_lt_mul() -> Prop:
    """0 ≤ x < y and 0 ≤ u < v give x·u < y·v."""
    return ForAll(
        [x, y, u, v],
        le(zero, x) >> (lt(x, y) >> (le(zero, u) >> (lt(u, v) >> lt(mul(x, u), mul(y, v))))),
    )


@analysis.proof(mul_lt_mul)
def _prove_mul_lt_mul(ctx: ProofContext) -> None:
    x0, y0, u0, v0 = (ctx.intro() for _ in range(4))
    hx, hxy, hu, huv = (ctx.intro() for _ in range(4))
    hv = _use(ctx, lt_of_le_of_lt, (zero, u0, v0), hu, huv)
    first = mul(x0, sub(v0, u0))
    second = mul(sub(y0, x0), v0)
    gap_uv = _use(ctx, RE.le_of_lt, (zero, sub(v0, u0)), gap_pos(ctx, u0, v0, huv))
    pos = _use(
        ctx,
        add_pos_of_nonneg,
        (first, second),
        _use(ctx, RE.mul_nonneg, (x0, sub(v0, u0)), hx, gap_uv),
        _use(ctx, RE.mul_pos, (sub(y0, x0), v0), gap_pos(ctx, x0, y0, hxy), hv),
    )
    ctx.exact(lt_by(ctx, mul(x0, u0), mul(y0, v0), add(first, second), pos))


def ne_of_pos(ctx: ProofContext, t: Term, pos: Fact) -> Fact:
    """t ≠ 0 from 0 < t."""
    different = ctx.have(~Eq(t, zero))
    with ctx.focus():
        same = ctx.intro()
        ctx.exact(ctx.mp(_law(ctx, RE.lt_irrefl, zero), ctx.subst(same, pos)))
    return different


@analysis.theorem
def inv_pos() -> Prop:
    return ForAll(x, lt(zero, x) >> lt(zero, inv(x)))


@analysis.proof(inv_pos)
def _prove_inv_pos(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    hx = ctx.intro()
    yes, no = ctx.cases(_law(ctx, lt_or_le, zero, inv(x0)))
    with ctx.focus():
        ctx.exact(yes)
    with ctx.focus():
        ctx.exfalso()
        unit = _use(ctx, RE.mul_inv, (x0,), ne_of_pos(ctx, x0, hx))  # x·x⁻¹ = 1
        flip = _use(ctx, RE.neg_nonneg, (inv(x0),), no)
        gap = mul(x0, neg(inv(x0)))
        nonneg = _use(
            ctx,
            RE.mul_nonneg,
            (x0, neg(inv(x0))),
            _use(ctx, RE.le_of_lt, (zero, x0), hx),
            flip,
        )
        bad = le_by(ctx, one, zero, gap, nonneg, [(unit, neg(one))])  # 1 ≤ 0
        loop = _use(ctx, lt_of_lt_of_le, (zero, one, zero), ctx.thm(RE.zero_lt_one), bad)
        ctx.exact(ctx.mp(_law(ctx, RE.lt_irrefl, zero), loop))


@analysis.theorem
def scale_exists() -> Prop:
    """For 0 < k and 0 < e some 0 < d has d·k = e (d = e/k)."""
    d = Var("d", Real)
    return ForAll([k, e], lt(zero, k) >> (lt(zero, e) >> Exists(d, lt(zero, d) & Eq(mul(d, k), e))))


@analysis.proof(scale_exists)
def _prove_scale_exists(ctx: ProofContext) -> None:
    k0, e0 = ctx.intro(), ctx.intro()
    hk, he = ctx.intro(), ctx.intro()
    unit = _use(ctx, RE.mul_inv, (k0,), ne_of_pos(ctx, k0, hk))
    d0 = mul(e0, inv(k0))
    ctx.exists(d0)
    pos = _use(ctx, RE.mul_pos, (e0, inv(k0)), he, _use(ctx, inv_pos, (k0,), hk))
    ctx.exact(ctx.and_intro(pos, RE.linear(ctx, mul(d0, k0), e0, [(unit, e0)])))


def half(ctx: ProofContext, total: Term, pos: Fact) -> tuple[Term, Fact, Fact]:
    """A fresh d with 0 < d and d + d = total, from 0 < total."""
    one_pos = ctx.thm(RE.zero_lt_one)
    two = add(one, one)
    two_pos = _use(ctx, add_pos, (one, one), one_pos, one_pos)
    d0, rest = ctx.obtain(_use(ctx, scale_exists, (two, total), two_pos, pos))
    halves = RE.linear(ctx, add(d0, d0), total, [(ctx.and_right(rest), one)])
    return d0, ctx.and_left(rest), halves


# --- the absolute value ---------------------------------------------------------------------


def _abs_value(t: Term) -> Term:
    return add(RE.plus_part(t), RE.minus_part(t))


@analysis.theorem
def abs_exists() -> Prop:
    g = Var("g", Fun(Real, Real))
    return Exists(g, ForAll(x, Eq(g(x), _abs_value(x))))


@analysis.proof(abs_exists)
def _prove_abs_exists(ctx: ProofContext) -> None:
    ctx.exists(Lam(x, _abs_value(x)))
    x0 = ctx.intro()
    ctx.exact(ctx.refl(_abs_value(x0)))


_abs = analysis.specify("abs", abs_exists)


def abs_(term: Term) -> Term:
    """|term| = term⁺ + term⁻."""
    RE._check(term)
    return as_term(_abs(term))


@analysis.theorem
def abs_of_nonneg() -> Prop:
    return ForAll(x, le(zero, x) >> Eq(abs_(x), x))


@analysis.proof(abs_of_nonneg)
def _prove_abs_of_nonneg(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    hx = ctx.intro()
    plus = _use(ctx, RE.pmul_one, (x0,), hx)
    minus = _use(ctx, RE.pmul_zero, (neg(x0), one), _use(ctx, RE.neg_nonpos, (x0,), hx))
    law = ctx.subst(minus, ctx.subst(plus, _law(ctx, _abs, x0)))  # |x| = x + 0
    ctx.exact(ctx.trans(law, _law(ctx, RE.add_zero, x0)))


@analysis.theorem
def abs_of_nonpos() -> Prop:
    return ForAll(x, le(x, zero) >> Eq(abs_(x), neg(x)))


@analysis.proof(abs_of_nonpos)
def _prove_abs_of_nonpos(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    hx = ctx.intro()
    plus = _use(ctx, RE.pmul_zero, (x0, one), hx)
    minus = _use(ctx, RE.pmul_one, (neg(x0),), _use(ctx, RE.neg_nonneg, (x0,), hx))
    law = ctx.subst(minus, ctx.subst(plus, _law(ctx, _abs, x0)))  # |x| = 0 + −x
    ctx.exact(ctx.trans(law, _law(ctx, RE.zero_add, neg(x0))))


def _signs(ctx: ProofContext, t: Term) -> tuple[Fact, Fact]:
    """Split the goal on 0 ≤ t or t ≤ 0 (classical.em through le_total)."""
    return ctx.cases(_law(ctx, RE.le_total, zero, t))


@analysis.theorem
def abs_nonneg() -> Prop:
    return ForAll(x, le(zero, abs_(x)))


@analysis.proof(abs_nonneg)
def _prove_abs_nonneg(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    pos, nonpos = _signs(ctx, x0)
    with ctx.focus():
        ctx.rewrite(_use(ctx, abs_of_nonneg, (x0,), pos))
        ctx.exact(pos)
    with ctx.focus():
        ctx.rewrite(_use(ctx, abs_of_nonpos, (x0,), nonpos))
        ctx.exact(_use(ctx, RE.neg_nonneg, (x0,), nonpos))


@analysis.theorem
def le_abs() -> Prop:
    return ForAll(x, le(x, abs_(x)))


@analysis.proof(le_abs)
def _prove_le_abs(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    pos, nonpos = _signs(ctx, x0)
    with ctx.focus():
        ctx.rewrite(_use(ctx, abs_of_nonneg, (x0,), pos))
        ctx.exact(_law(ctx, RE.le_refl, x0))
    with ctx.focus():
        ctx.rewrite(_use(ctx, abs_of_nonpos, (x0,), nonpos))
        flip = _use(ctx, RE.neg_nonneg, (x0,), nonpos)
        ctx.exact(_use(ctx, RE.le_trans, (x0, zero, neg(x0)), nonpos, flip))


@analysis.theorem
def neg_le_abs() -> Prop:
    return ForAll(x, le(neg(x), abs_(x)))


@analysis.proof(neg_le_abs)
def _prove_neg_le_abs(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    pos, nonpos = _signs(ctx, x0)
    with ctx.focus():
        ctx.rewrite(_use(ctx, abs_of_nonneg, (x0,), pos))
        flip = _use(ctx, RE.neg_nonpos, (x0,), pos)
        ctx.exact(_use(ctx, RE.le_trans, (neg(x0), zero, x0), flip, pos))
    with ctx.focus():
        ctx.rewrite(_use(ctx, abs_of_nonpos, (x0,), nonpos))
        ctx.exact(_law(ctx, RE.le_refl, neg(x0)))


@analysis.theorem
def abs_lt() -> Prop:
    """x < e and −x < e give |x| < e."""
    return ForAll([x, e], lt(x, e) >> (lt(neg(x), e) >> lt(abs_(x), e)))


@analysis.proof(abs_lt)
def _prove_abs_lt(ctx: ProofContext) -> None:
    x0, _ = ctx.intro(), ctx.intro()
    above, below = ctx.intro(), ctx.intro()
    pos, nonpos = _signs(ctx, x0)
    with ctx.focus():
        ctx.rewrite(_use(ctx, abs_of_nonneg, (x0,), pos))
        ctx.exact(above)
    with ctx.focus():
        ctx.rewrite(_use(ctx, abs_of_nonpos, (x0,), nonpos))
        ctx.exact(below)


@analysis.theorem
def abs_le() -> Prop:
    """x ≤ e and −x ≤ e give |x| ≤ e."""
    return ForAll([x, e], le(x, e) >> (le(neg(x), e) >> le(abs_(x), e)))


@analysis.proof(abs_le)
def _prove_abs_le(ctx: ProofContext) -> None:
    x0, _ = ctx.intro(), ctx.intro()
    above, below = ctx.intro(), ctx.intro()
    pos, nonpos = _signs(ctx, x0)
    with ctx.focus():
        ctx.rewrite(_use(ctx, abs_of_nonneg, (x0,), pos))
        ctx.exact(above)
    with ctx.focus():
        ctx.rewrite(_use(ctx, abs_of_nonpos, (x0,), nonpos))
        ctx.exact(below)


@analysis.theorem
def abs_zero() -> Prop:
    return Eq(abs_(zero), zero)


@analysis.proof(abs_zero)
def _prove_abs_zero(ctx: ProofContext) -> None:
    ctx.exact(_use(ctx, abs_of_nonneg, (zero,), _law(ctx, RE.le_refl, zero)))


@analysis.theorem
def abs_neg() -> Prop:
    return ForAll(x, Eq(abs_(neg(x)), abs_(x)))


@analysis.proof(abs_neg)
def _prove_abs_neg(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    pos, nonpos = _signs(ctx, x0)
    with ctx.focus():
        flipped = _use(ctx, abs_of_nonpos, (neg(x0),), _use(ctx, RE.neg_nonpos, (x0,), pos))
        ctx.exact(
            chain(
                ctx,
                flipped,
                _law(ctx, RE.neg_neg, x0),
                ctx.symm(_use(ctx, abs_of_nonneg, (x0,), pos)),
            )
        )
    with ctx.focus():
        flipped = _use(ctx, abs_of_nonneg, (neg(x0),), _use(ctx, RE.neg_nonneg, (x0,), nonpos))
        ctx.exact(ctx.trans(flipped, ctx.symm(_use(ctx, abs_of_nonpos, (x0,), nonpos))))


@analysis.theorem
def abs_sub_comm() -> Prop:
    return ForAll([x, y], Eq(abs_(sub(x, y)), abs_(sub(y, x))))


@analysis.proof(abs_sub_comm)
def _prove_abs_sub_comm(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    ctx.rewrite(RE.group_eq(ctx, sub(y0, x0), neg(sub(x0, y0))))
    ctx.exact(ctx.symm(_law(ctx, abs_neg, sub(x0, y0))))


@analysis.theorem
def abs_add() -> Prop:
    """The triangle inequality |x + y| ≤ |x| + |y|."""
    return ForAll([x, y], le(abs_(add(x, y)), add(abs_(x), abs_(y))))


@analysis.proof(abs_add)
def _prove_abs_add(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    bound = add(abs_(x0), abs_(y0))
    upper = _use(
        ctx,
        add_le_add,
        (x0, abs_(x0), y0, abs_(y0)),
        _law(ctx, le_abs, x0),
        _law(ctx, le_abs, y0),
    )
    lower = _use(
        ctx,
        add_le_add,
        (neg(x0), abs_(x0), neg(y0), abs_(y0)),
        _law(ctx, neg_le_abs, x0),
        _law(ctx, neg_le_abs, y0),
    )
    lower = ctx.subst(RE.group_eq(ctx, add(neg(x0), neg(y0)), neg(add(x0, y0))), lower)
    ctx.exact(_use(ctx, abs_le, (add(x0, y0), bound), upper, lower))


@analysis.theorem
def abs_add_lt() -> Prop:
    """|x| < u and |y| < v give |x + y| < u + v."""
    return ForAll(
        [x, y, u, v],
        lt(abs_(x), u) >> (lt(abs_(y), v) >> lt(abs_(add(x, y)), add(u, v))),
    )


@analysis.proof(abs_add_lt)
def _prove_abs_add_lt(ctx: ProofContext) -> None:
    x0, y0, u0, v0 = (ctx.intro() for _ in range(4))
    h1, h2 = ctx.intro(), ctx.intro()
    sums = _use(ctx, add_lt_add, (abs_(x0), u0, abs_(y0), v0), h1, h2)
    middle = add(abs_(x0), abs_(y0))
    ctx.exact(
        _use(
            ctx,
            lt_of_le_of_lt,
            (abs_(add(x0, y0)), middle, add(u0, v0)),
            _law(ctx, abs_add, x0, y0),
            sums,
        )
    )


def _abs_case(ctx: ProofContext, t: Term, nonneg: bool, fact: Fact) -> tuple[Term, Fact, Fact]:
    """(|t| as t or −t, the equation |t| = that, 0 ≤ that) in one sign case."""
    if nonneg:
        return t, _use(ctx, abs_of_nonneg, (t,), fact), fact
    return neg(t), _use(ctx, abs_of_nonpos, (t,), fact), _use(ctx, RE.neg_nonneg, (t,), fact)


@analysis.theorem
def abs_mul() -> Prop:
    return ForAll([x, y], Eq(abs_(mul(x, y)), mul(abs_(x), abs_(y))))


@analysis.proof(abs_mul)
def _prove_abs_mul(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    product = mul(x0, y0)
    for sign_x, case_x in zip((True, False), _signs(ctx, x0), strict=True):
        with ctx.focus():
            for sign_y, case_y in zip((True, False), _signs(ctx, y0), strict=True):
                with ctx.focus():
                    ex, eq_x, nonneg_x = _abs_case(ctx, x0, sign_x, case_x)
                    ey, eq_y, nonneg_y = _abs_case(ctx, y0, sign_y, case_y)
                    value = mul(ex, ey)
                    nonneg = _use(ctx, RE.mul_nonneg, (ex, ey), nonneg_x, nonneg_y)
                    parts = congr_args(ctx, mul, (abs_(x0), abs_(y0)), (eq_x, eq_y))
                    if sign_x == sign_y:
                        w = _var("_w", Real, x0, y0)
                        moved = ctx.subst(RE.ring_eq(ctx, value, product), nonneg, (w, le(zero, w)))
                        known = _use(ctx, abs_of_nonneg, (product,), moved)
                        ctx.exact(
                            chain(ctx, known, RE.ring_eq(ctx, product, value), ctx.symm(parts))
                        )
                    else:
                        below = le_by(ctx, product, zero, value, nonneg)
                        known = _use(ctx, abs_of_nonpos, (product,), below)
                        ctx.exact(
                            chain(ctx, known, RE.ring_eq(ctx, neg(product), value), ctx.symm(parts))
                        )


@analysis.theorem
def abs_pos() -> Prop:
    return ForAll(x, ~Eq(x, zero) >> lt(zero, abs_(x)))


@analysis.proof(abs_pos)
def _prove_abs_pos(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    nonzero = ctx.intro()
    different = ctx.have(~Eq(zero, abs_(x0)))
    with ctx.focus():
        same = ctx.intro()  # 0 = |x|
        pos, nonpos = _signs(ctx, x0)
        with ctx.focus():
            value = _use(ctx, abs_of_nonneg, (x0,), pos)
            ctx.exact(ctx.mp(nonzero, ctx.trans(ctx.symm(value), ctx.symm(same))))
        with ctx.focus():
            value = _use(ctx, abs_of_nonpos, (x0,), nonpos)
            flipped = ctx.trans(ctx.symm(value), ctx.symm(same))  # −x = 0
            w = _var("_w", Real, x0)
            back = chain(
                ctx,
                RE.group_eq(ctx, x0, neg(neg(x0))),
                ctx.congr(flipped, (w, neg(w))),
                RE.group_eq(ctx, neg(zero), zero),
            )
            ctx.exact(ctx.mp(nonzero, back))
    both = _law(ctx, RE.lt_iff_le_ne, zero, abs_(x0))
    ctx.exact(ctx.mp(ctx.and_right(both), ctx.and_intro(_law(ctx, abs_nonneg, x0), different)))


@analysis.theorem
def ne_zero_of_abs_pos() -> Prop:
    return ForAll(x, lt(zero, abs_(x)) >> ~Eq(x, zero))


@analysis.proof(ne_zero_of_abs_pos)
def _prove_ne_zero_of_abs_pos(ctx: ProofContext) -> None:
    ctx.intro()
    h = ctx.intro()
    same = ctx.intro()
    at_zero = ctx.subst(ctx.thm(abs_zero), ctx.subst(same, h))
    ctx.exact(ctx.mp(_law(ctx, RE.lt_irrefl, zero), at_zero))


@analysis.theorem
def zero_of_small() -> Prop:
    """A real whose absolute value is below every positive real is 0 (uses classical.em)."""
    return ForAll(x, ForAll(e, lt(zero, e) >> lt(abs_(x), e)) >> Eq(x, zero))


@analysis.proof(zero_of_small)
def _prove_zero_of_small(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    small = ctx.intro()
    yes, no = RE.em_cases(ctx, Eq(x0, zero))
    with ctx.focus():
        ctx.exact(yes)
    with ctx.focus():
        ctx.exfalso()
        size = abs_(x0)
        below = ctx.mp(ctx.spec(small, size), _use(ctx, abs_pos, (x0,), no))
        ctx.exact(ctx.mp(_law(ctx, RE.lt_irrefl, size), below))


def _move_abs(ctx: ProofContext, fact: Fact, old: Term, new: Term, bound: Term) -> Fact:
    """|new| < bound from fact : |old| < bound when old = new is a ring identity."""
    w = _var("_w", Real, old, new, bound)
    return ctx.subst(RE.ring_eq(ctx, old, new), fact, (w, lt(abs_(w), bound)))


# --- eventually -------------------------------------------------------------------------------


def eventually(pred: Term) -> Prop:
    """∃N. ∀n. N ≤ n → pred(n), for pred : Nat → Prop."""
    if not isinstance(pred, Term) or pred.sort != NatPred:
        raise AxwTypeError(f"eventually expects a term of sort Nat → Prop, got {pred!r}")
    big = _var("N", Nat, pred)
    n0 = _var("n", Nat, pred, big)
    gap = _var("k", Nat, pred, big, n0)  # N ≤ n is ∃k. N + k = n, as in arith.order
    return Exists(big, ForAll(n0, Exists(gap, Eq(PE.add(big, gap), n0)) >> as_prop(pred(n0))))


def _both_pred(first: Term, second: Term) -> Term:
    n0 = _var("n", Nat, first, second)
    return Lam(n0, as_prop(first(n0)) & as_prop(second(n0)))


@analysis.theorem
def eventually_and() -> Prop:
    return ForAll([P, Q], eventually(P) >> (eventually(Q) >> eventually(_both_pred(P, Q))))


@analysis.proof(eventually_and)
def _prove_eventually_and(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    n1, f1 = ctx.obtain(h1)
    n2, f2 = ctx.obtain(h2)
    big = PE.add(n1, n2)
    ctx.exists(big)
    m0 = ctx.intro()
    hm = ctx.intro()
    first = _use(ctx, NO.le_trans, (n1, big, m0), _law(ctx, NO.le_add, n1, n2), hm)
    swapped = ctx.subst(_law(ctx, PE.add_comm, n2, n1), _law(ctx, NO.le_add, n2, n1))
    second = _use(ctx, NO.le_trans, (n2, big, m0), swapped, hm)
    ctx.exact(ctx.and_intro(ctx.mp(ctx.spec(f1, m0), first), ctx.mp(ctx.spec(f2, m0), second)))


def both(
    ctx: ProofContext, first: tuple[Fact, Term], second: tuple[Fact, Term]
) -> tuple[Fact, Term]:
    """eventually(λn. A n ∧ B n) from eventually(A) and eventually(B), with its predicate."""
    (f1, p1), (f2, p2) = first, second
    return _use(ctx, eventually_and, (p1, p2), f1, f2), _both_pred(p1, p2)


# --- convergence ------------------------------------------------------------------------------


def _check_seq(seq: Term) -> None:
    if not isinstance(seq, Term) or seq.sort != Seq:
        raise AxwTypeError(f"expected a sequence of sort Nat → Real, got {seq!r}")


def _near(seq: Term, limit: Term, eps: Term) -> Term:
    """λn. |seq(n) − limit| < eps."""
    n0 = _var("n", Nat, seq, limit, eps)
    return Lam(n0, lt(abs_(sub(as_term(seq(n0)), limit)), eps))


def tends(seq: Term, limit: Term) -> Prop:
    """seq → limit: ∀e. 0 < e → ∃N. ∀n. N ≤ n → |seq(n) − limit| < e."""
    _check_seq(seq)
    RE._check(limit)
    eps = _var("e", Real, seq, limit)
    return ForAll(eps, lt(zero, eps) >> eventually(_near(seq, limit, eps)))


def close(
    ctx: ProofContext, fact: Fact, seq: Term, limit: Term, eps: Term, pos: Fact
) -> tuple[Fact, Term]:
    """eventually |seq(n) − limit| < eps from fact : tends(seq, limit) and pos : 0 < eps."""
    return ctx.mp(ctx.spec(fact, eps), pos), _near(seq, limit, eps)


def _at_index(ctx: ProofContext, fact: Fact) -> tuple[Term, Fact]:
    """For a goal eventually(…) and fact : eventually(…): take the same N, intro n and
    n's bound, and return n with the instance of the fact at n."""
    big, every = ctx.obtain(fact)
    ctx.exists(big)
    n0 = ctx.intro()
    hn = ctx.intro()
    return n0, ctx.mp(ctx.spec(every, n0), hn)


@analysis.theorem
def tends_unique() -> Prop:
    """A sequence has at most one limit."""
    return ForAll([s, L, M], tends(s, L) >> (tends(s, M) >> Eq(L, M)))


@analysis.proof(tends_unique)
def _prove_tends_unique(ctx: ProofContext) -> None:
    s0, l0, m0 = ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    gap = sub(l0, m0)
    vanishes = ctx.have(Eq(gap, zero))
    with ctx.focus():
        ctx.apply(_law(ctx, zero_of_small, gap))
        e0 = ctx.intro()
        pos = ctx.intro()
        d0, d_pos, halves = half(ctx, e0, pos)
        joint, _ = both(ctx, close(ctx, h1, s0, l0, d0, d_pos), close(ctx, h2, s0, m0, d0, d_pos))
        big, every = ctx.obtain(joint)
        here = ctx.mp(ctx.spec(every, big), _law(ctx, NO.le_refl, big))
        point = as_term(s0(big))
        first = ctx.subst(_law(ctx, abs_sub_comm, point, l0), ctx.and_left(here))  # |L − s N| < d
        total = _use(
            ctx, abs_add_lt, (sub(l0, point), sub(point, m0), d0, d0), first, ctx.and_right(here)
        )
        moved = _move_abs(ctx, total, add(sub(l0, point), sub(point, m0)), gap, add(d0, d0))
        ctx.exact(ctx.subst(halves, moved))
    ctx.exact(RE.linear(ctx, l0, m0, [(vanishes, one)]))


@analysis.theorem
def tends_const() -> Prop:
    return ForAll(x, tends(Lam(_n, x), x))


@analysis.proof(tends_const)
def _prove_tends_const(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.intro()
    pos = ctx.intro()
    ctx.exists(PE.zero)
    ctx.intro()
    ctx.intro()
    ctx.rewrite(RE.group_eq(ctx, sub(x0, x0), zero))
    ctx.rewrite(ctx.thm(abs_zero))
    ctx.exact(pos)


@analysis.theorem
def tends_add() -> Prop:
    total = Lam(_n, add(as_term(s(_n)), as_term(t(_n))))
    return ForAll([s, t, L, M], tends(s, L) >> (tends(t, M) >> tends(total, add(L, M))))


@analysis.proof(tends_add)
def _prove_tends_add(ctx: ProofContext) -> None:
    s0, t0, l0, m0 = (ctx.intro() for _ in range(4))
    h1, h2 = ctx.intro(), ctx.intro()
    e0 = ctx.intro()
    pos = ctx.intro()
    d0, d_pos, halves = half(ctx, e0, pos)
    joint, _ = both(ctx, close(ctx, h1, s0, l0, d0, d_pos), close(ctx, h2, t0, m0, d0, d_pos))
    n0, here = _at_index(ctx, joint)
    a0, b0 = sub(as_term(s0(n0)), l0), sub(as_term(t0(n0)), m0)
    total = _use(ctx, abs_add_lt, (a0, b0, d0, d0), ctx.and_left(here), ctx.and_right(here))
    target = sub(add(as_term(s0(n0)), as_term(t0(n0))), add(l0, m0))
    ctx.exact(ctx.subst(halves, _move_abs(ctx, total, add(a0, b0), target, add(d0, d0))))


@analysis.theorem
def tends_neg() -> Prop:
    return ForAll([s, L], tends(s, L) >> tends(Lam(_n, neg(as_term(s(_n)))), neg(L)))


@analysis.proof(tends_neg)
def _prove_tends_neg(ctx: ProofContext) -> None:
    s0, l0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    e0 = ctx.intro()
    pos = ctx.intro()
    n0, here = _at_index(ctx, close(ctx, h, s0, l0, e0, pos)[0])
    diff = sub(as_term(s0(n0)), l0)
    flipped = ctx.subst(ctx.symm(_law(ctx, abs_neg, diff)), here)  # |−(s n − L)| < e
    ctx.exact(_move_abs(ctx, flipped, neg(diff), sub(neg(as_term(s0(n0))), neg(l0)), e0))


@analysis.theorem
def tends_sub() -> Prop:
    diff = Lam(_n, sub(as_term(s(_n)), as_term(t(_n))))
    return ForAll([s, t, L, M], tends(s, L) >> (tends(t, M) >> tends(diff, sub(L, M))))


@analysis.proof(tends_sub)
def _prove_tends_sub(ctx: ProofContext) -> None:
    s0, t0, l0, m0 = (ctx.intro() for _ in range(4))
    h1, h2 = ctx.intro(), ctx.intro()
    flipped = _use(ctx, tends_neg, (t0, m0), h2)
    ctx.exact(_use(ctx, tends_add, (s0, Lam(_n, neg(as_term(t0(_n)))), l0, neg(m0)), h1, flipped))


def _bounded_pred(seq: Term, bound: Term) -> Term:
    n0 = _var("n", Nat, seq, bound)
    return Lam(n0, lt(abs_(as_term(seq(n0))), bound))


@analysis.theorem
def tends_bounded() -> Prop:
    """A convergent sequence is eventually bounded."""
    return ForAll([s, L], tends(s, L) >> Exists(k, lt(zero, k) & eventually(_bounded_pred(s, k))))


@analysis.proof(tends_bounded)
def _prove_tends_bounded(ctx: ProofContext) -> None:
    s0, l0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    one_pos = ctx.thm(RE.zero_lt_one)
    size = abs_(l0)
    bound = add(one, size)
    ctx.exists(bound)
    above_one = le_by(ctx, one, bound, size, _law(ctx, abs_nonneg, l0))
    pos = _use(ctx, lt_of_lt_of_le, (zero, one, bound), one_pos, above_one)
    later = ctx.have(eventually(_bounded_pred(s0, bound)))
    with ctx.focus():
        n0, here = _at_index(ctx, close(ctx, h, s0, l0, one, one_pos)[0])
        point = as_term(s0(n0))
        diff = sub(point, l0)
        split = add(abs_(diff), size)
        tri = _law(ctx, abs_add, diff, l0)  # |(s n − L) + L| ≤ |s n − L| + |L|
        w = _var("_w", Real, point, l0)
        tri = ctx.subst(RE.ring_eq(ctx, add(diff, l0), point), tri, (w, le(abs_(w), split)))
        strict = _use(
            ctx,
            add_lt_add_of_lt_of_le,
            (abs_(diff), one, size, size),
            here,
            _law(ctx, RE.le_refl, size),
        )
        ctx.exact(_use(ctx, lt_of_le_of_lt, (abs_(point), split, bound), tri, strict))
    ctx.exact(ctx.and_intro(pos, later))


@analysis.theorem
def tends_mul() -> Prop:
    product = Lam(_n, mul(as_term(s(_n)), as_term(t(_n))))
    return ForAll([s, t, L, M], tends(s, L) >> (tends(t, M) >> tends(product, mul(L, M))))


@analysis.proof(tends_mul)
def _prove_tends_mul(ctx: ProofContext) -> None:
    s0, t0, l0, m0 = (ctx.intro() for _ in range(4))
    h1, h2 = ctx.intro(), ctx.intro()
    e0 = ctx.intro()
    pos = ctx.intro()
    one_pos = ctx.thm(RE.zero_lt_one)
    k0, bounded = ctx.obtain(_use(ctx, tends_bounded, (t0, m0), h2))
    k_pos, later = ctx.and_left(bounded), ctx.and_right(bounded)
    d0, d_pos, halves = half(ctx, e0, pos)
    d1, rest = ctx.obtain(_use(ctx, scale_exists, (k0, d0), k_pos, d_pos))  # d1·K = d
    d1_pos, d1_scale = ctx.and_left(rest), ctx.and_right(rest)
    size = abs_(l0)
    k2 = add(size, one)
    size_below = _use(ctx, lt_add_pos, (size, one), one_pos)  # |L| < |L| + 1
    k2_pos = _use(ctx, lt_of_le_of_lt, (zero, size, k2), _law(ctx, abs_nonneg, l0), size_below)
    d2, rest = ctx.obtain(_use(ctx, scale_exists, (k2, d0), k2_pos, d_pos))  # d2·K2 = d
    d2_pos, d2_scale = ctx.and_left(rest), ctx.and_right(rest)
    joint = both(ctx, close(ctx, h1, s0, l0, d1, d1_pos), close(ctx, h2, t0, m0, d2, d2_pos))
    joint = both(ctx, joint, (later, _bounded_pred(t0, k0)))
    n0, here = _at_index(ctx, joint[0])
    first, second = ctx.and_left(ctx.and_left(here)), ctx.and_right(ctx.and_left(here))
    third = ctx.and_right(here)
    point_s, point_t = as_term(s0(n0)), as_term(t0(n0))
    a0, b0 = sub(point_s, l0), sub(point_t, m0)
    left = _use(
        ctx,
        mul_lt_mul,
        (abs_(a0), d1, abs_(point_t), k0),
        _law(ctx, abs_nonneg, a0),
        first,
        _law(ctx, abs_nonneg, point_t),
        third,
    )  # |a|·|t n| < d1·K
    left = ctx.subst(d1_scale, ctx.subst(ctx.symm(_law(ctx, abs_mul, a0, point_t)), left))
    right = _use(
        ctx,
        mul_lt_mul,
        (size, k2, abs_(b0), d2),
        _law(ctx, abs_nonneg, l0),
        size_below,
        _law(ctx, abs_nonneg, b0),
        second,
    )  # |L|·|b| < K2·d2
    right = ctx.subst(ctx.symm(_law(ctx, abs_mul, l0, b0)), right)
    right = ctx.subst(RE.linear(ctx, mul(k2, d2), d0, [(d2_scale, one)]), right)
    total = _use(ctx, abs_add_lt, (mul(a0, point_t), mul(l0, b0), d0, d0), left, right)
    old = add(mul(a0, point_t), mul(l0, b0))
    target = sub(mul(point_s, point_t), mul(l0, m0))
    ctx.exact(ctx.subst(halves, _move_abs(ctx, total, old, target, add(d0, d0))))


def _inv_bound(
    ctx: ProofContext,
    point: Term,
    l0: Term,
    e0: Term,
    pos: Fact,
    nonzero: Fact,
    d0: Term,
    d_pos: Fact,
    halves: Fact,
    near: Fact,
    closer: Fact,
) -> None:
    """Close |1/point − 1/L| < e from |point − L| < d and |point − L| < e·d·|L|, where
    d + d = |L| and L ≠ 0: then |point| > d, and (1/point − 1/L)·point·L = L − point."""
    size = abs_(l0)
    ed = mul(e0, d0)
    delta = mul(ed, size)
    diff = sub(point, l0)
    far = ctx.have(lt(d0, abs_(point)))  # |s n| > d
    with ctx.focus():
        yes, no = ctx.cases(_law(ctx, lt_or_le, d0, abs_(point)))
        with ctx.focus():
            ctx.exact(yes)
        with ctx.focus():
            ctx.exfalso()
            split = add(abs_(sub(l0, point)), abs_(point))
            tri = _law(ctx, abs_add, sub(l0, point), point)
            w = _var("_w", Real, l0, point)
            tri = ctx.subst(
                RE.ring_eq(ctx, add(sub(l0, point), point), l0), tri, (w, le(abs_(w), split))
            )
            tri = ctx.subst(_law(ctx, abs_sub_comm, l0, point), tri)  # |L| ≤ |s n − L| + |s n|
            small = _use(ctx, add_lt_add_of_lt_of_le, (abs_(diff), d0, abs_(point), d0), near, no)
            small = ctx.subst(halves, small)  # |s n − L| + |s n| < |L|
            middle = add(abs_(diff), abs_(point))
            loop = _use(ctx, lt_of_le_of_lt, (size, middle, size), tri, small)
            ctx.exact(ctx.mp(_law(ctx, RE.lt_irrefl, size), loop))
    point_pos = _use(ctx, lt_trans, (zero, d0, abs_(point)), d_pos, far)
    unit_s = _use(ctx, RE.mul_inv, (point,), _use(ctx, ne_zero_of_abs_pos, (point,), point_pos))
    unit_l = _use(ctx, RE.mul_inv, (l0,), nonzero)
    w0 = sub(inv(point), inv(l0))
    identity = RE.linear(
        ctx, mul(mul(w0, point), l0), sub(l0, point), [(unit_s, l0), (unit_l, neg(point))]
    )  # (1/s n − 1/L)·s n·L = L − s n
    z = _var("_w", Real, w0, point, l0)
    split_abs = chain(
        ctx,
        _law(ctx, abs_mul, mul(w0, point), l0),
        ctx.congr(_law(ctx, abs_mul, w0, point), (z, mul(z, size))),
    )  # |(w·s n)·L| = (|w|·|s n|)·|L|
    value = chain(
        ctx,
        ctx.symm(split_abs),
        ctx.congr(identity, (z, abs_(z))),
        _law(ctx, abs_sub_comm, l0, point),
    )  # (|w|·|s n|)·|L| = |s n − L|
    yes, no = ctx.cases(_law(ctx, lt_or_le, abs_(w0), e0))
    with ctx.focus():
        ctx.exact(yes)
    with ctx.focus():
        ctx.exfalso()
        step = _use(
            ctx,
            mul_le_mul,
            (e0, abs_(w0), d0, abs_(point)),
            _use(ctx, RE.le_of_lt, (zero, e0), pos),
            no,
            _use(ctx, RE.le_of_lt, (zero, d0), d_pos),
            _use(ctx, RE.le_of_lt, (d0, abs_(point)), far),
        )  # e·d ≤ |w|·|s n|
        step = _use(
            ctx,
            mul_le_mul_right,
            (ed, mul(abs_(w0), abs_(point)), size),
            step,
            _law(ctx, abs_nonneg, l0),
        )
        step = ctx.subst(value, step)  # δ ≤ |s n − L|
        loop = _use(ctx, lt_of_le_of_lt, (delta, abs_(diff), delta), step, closer)
        ctx.exact(ctx.mp(_law(ctx, RE.lt_irrefl, delta), loop))


@analysis.theorem
def tends_inv() -> Prop:
    """If s → L and L ≠ 0 then 1/s → 1/L."""
    return ForAll(
        [s, L], tends(s, L) >> (~Eq(L, zero) >> tends(Lam(_n, inv(as_term(s(_n)))), inv(L)))
    )


@analysis.proof(tends_inv)
def _prove_tends_inv(ctx: ProofContext) -> None:
    s0, l0 = ctx.intro(), ctx.intro()
    h, nonzero = ctx.intro(), ctx.intro()
    e0 = ctx.intro()
    pos = ctx.intro()
    size = abs_(l0)
    d0, d_pos, halves = half(ctx, size, _use(ctx, abs_pos, (l0,), nonzero))  # d + d = |L|
    ed = mul(e0, d0)
    ed_pos = _use(ctx, RE.mul_pos, (e0, d0), pos, d_pos)
    delta = mul(ed, size)
    delta_pos = _use(ctx, RE.mul_pos, (ed, size), ed_pos, _use(ctx, abs_pos, (l0,), nonzero))
    joint, _ = both(ctx, close(ctx, h, s0, l0, d0, d_pos), close(ctx, h, s0, l0, delta, delta_pos))
    n0, here = _at_index(ctx, joint)
    near, closer = ctx.and_left(here), ctx.and_right(here)
    _inv_bound(ctx, as_term(s0(n0)), l0, e0, pos, nonzero, d0, d_pos, halves, near, closer)


@analysis.theorem
def tends_div() -> Prop:
    """If s → L, t → M and M ≠ 0 then s/t → L/M."""
    quotient = Lam(_n, RE.div(as_term(s(_n)), as_term(t(_n))))
    return ForAll(
        [s, t, L, M],
        tends(s, L) >> (tends(t, M) >> (~Eq(M, zero) >> tends(quotient, RE.div(L, M)))),
    )


@analysis.proof(tends_div)
def _prove_tends_div(ctx: ProofContext) -> None:
    s0, t0, l0, m0 = (ctx.intro() for _ in range(4))
    h1, h2, nonzero = ctx.intro(), ctx.intro(), ctx.intro()
    flipped = _use(ctx, tends_inv, (t0, m0), h2, nonzero)
    ctx.exact(_use(ctx, tends_mul, (s0, Lam(_n, inv(as_term(t0(_n)))), l0, inv(m0)), h1, flipped))


# === step 2: Cauchy completeness ================================================================
#
# A Cauchy sequence converges to the least upper bound of its eventual lower bounds
# S = {x | eventually x ≤ s n} (its lim inf). S is not empty and bounded above because a Cauchy
# sequence is eventually within 1 of one of its terms; `lub_exists` gives the bound without
# choice, and the Cauchy condition at ε/2 puts it within ε of the tail.


@analysis.theorem
def abs_sub_lt() -> Prop:
    """|x − y| < e gives x < y + e and y < x + e."""
    return ForAll([x, y, e], lt(abs_(sub(x, y)), e) >> (lt(x, add(y, e)) & lt(y, add(x, e))))


@analysis.proof(abs_sub_lt)
def _prove_abs_sub_lt(ctx: ProofContext) -> None:
    x0, y0, e0 = ctx.intro(), ctx.intro(), ctx.intro()
    h = ctx.intro()
    diff = sub(x0, y0)
    above = _use(ctx, lt_of_le_of_lt, (diff, abs_(diff), e0), _law(ctx, le_abs, diff), h)
    below = _use(ctx, lt_of_le_of_lt, (neg(diff), abs_(diff), e0), _law(ctx, neg_le_abs, diff), h)
    first = lt_by(ctx, x0, add(y0, e0), sub(e0, diff), gap_pos(ctx, diff, e0, above))
    second = lt_by(ctx, y0, add(x0, e0), sub(e0, neg(diff)), gap_pos(ctx, neg(diff), e0, below))
    ctx.exact(ctx.and_intro(first, second))


@analysis.theorem
def abs_sub_le_of() -> Prop:
    """x ≤ y + e and y ≤ x + e give |x − y| ≤ e."""
    return ForAll([x, y, e], le(x, add(y, e)) >> (le(y, add(x, e)) >> le(abs_(sub(x, y)), e)))


@analysis.proof(abs_sub_le_of)
def _prove_abs_sub_le_of(ctx: ProofContext) -> None:
    x0, y0, e0 = ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    diff = sub(x0, y0)
    gap1 = sub(add(y0, e0), x0)
    gap2 = sub(add(x0, e0), y0)
    above = le_by(ctx, diff, e0, gap1, gap_nonneg(ctx, x0, add(y0, e0), h1))
    below = le_by(ctx, neg(diff), e0, gap2, gap_nonneg(ctx, y0, add(x0, e0), h2))
    ctx.exact(_use(ctx, abs_le, (diff, e0), above, below))


def _nat_le(lo: Term, hi: Term, *avoid: Term) -> Prop:
    """lo ≤ hi on Nat, ∃k. lo + k = hi (k avoids the names of `avoid`)."""
    gap = _var("k", Nat, lo, hi, *avoid)
    return Exists(gap, Eq(PE.add(lo, gap), hi))


def cauchy(seq: Term) -> Prop:
    """seq is Cauchy: ∀e. 0 < e → ∃N. ∀m. N ≤ m → ∀n. N ≤ n → |seq(m) − seq(n)| < e."""
    _check_seq(seq)
    eps = _var("e", Real, seq)
    big = _var("N", Nat, seq)
    m0 = _var("m", Nat, seq, big)
    n0 = _var("n", Nat, seq, big, m0)
    body = lt(abs_(sub(as_term(seq(m0)), as_term(seq(n0)))), eps)
    tail = ForAll(m0, _nat_le(big, m0, seq) >> ForAll(n0, _nat_le(big, n0, seq) >> body))
    return ForAll(eps, lt(zero, eps) >> Exists(big, tail))


@analysis.theorem
def tends_cauchy() -> Prop:
    """A convergent sequence is Cauchy."""
    return ForAll([s, L], tends(s, L) >> cauchy(s))


@analysis.proof(tends_cauchy)
def _prove_tends_cauchy(ctx: ProofContext) -> None:
    s0, l0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    e0 = ctx.intro()
    pos = ctx.intro()
    d0, d_pos, halves = half(ctx, e0, pos)
    big, every = ctx.obtain(close(ctx, h, s0, l0, d0, d_pos)[0])
    ctx.exists(big)
    m0 = ctx.intro()
    hm = ctx.intro()
    n0 = ctx.intro()
    hn = ctx.intro()
    point_m, point_n = as_term(s0(m0)), as_term(s0(n0))
    first = ctx.mp(ctx.spec(every, m0), hm)
    second = ctx.subst(
        _law(ctx, abs_sub_comm, point_n, l0), ctx.mp(ctx.spec(every, n0), hn)
    )  # |L − s n| < d
    total = _use(ctx, abs_add_lt, (sub(point_m, l0), sub(l0, point_n), d0, d0), first, second)
    old = add(sub(point_m, l0), sub(l0, point_n))
    ctx.exact(ctx.subst(halves, _move_abs(ctx, total, old, sub(point_m, point_n), add(d0, d0))))


def _lower_set(seq: Term) -> Term:
    """λw. eventually w ≤ seq(n): the eventual lower bounds of seq."""
    w = _var("w", Real, seq)
    n0 = _var("n", Nat, seq, w)
    return Lam(w, eventually(Lam(n0, le(w, as_term(seq(n0))))))


def _cauchy_at(ctx: ProofContext, every: Fact, m0: Term, hm: Fact, n0: Term, hn: Fact) -> Fact:
    """|s m − s n| < d from the Cauchy tail ∀m. N ≤ m → ∀n. N ≤ n → …"""
    return ctx.mp(ctx.spec(ctx.mp(ctx.spec(every, m0), hm), n0), hn)


def _lower_member(ctx: ProofContext, seq: Term, big: Term, every: Fact, d0: Term) -> Fact:
    """s N − d is an eventual lower bound of s, from the Cauchy tail at d after N."""
    point = as_term(seq(big))
    value = sub(point, d0)
    member = ctx.have(as_prop(_lower_set(seq)(value)))
    with ctx.focus():
        ctx.exists(big)
        n0 = ctx.intro()
        hn = ctx.intro()
        near = _cauchy_at(ctx, every, n0, hn, big, _law(ctx, NO.le_refl, big))
        other = as_term(seq(n0))
        above = ctx.and_right(_use(ctx, abs_sub_lt, (other, point, d0), near))  # s N < s n + d
        gap = sub(add(other, d0), point)
        below = lt_by(ctx, value, other, gap, gap_pos(ctx, point, add(other, d0), above))
        ctx.exact(_use(ctx, RE.le_of_lt, (value, other), below))
    return member


def _upper_bound(ctx: ProofContext, seq: Term, big: Term, every: Fact, d0: Term) -> Fact:
    """s N + d bounds the eventual lower bounds of s, from the Cauchy tail at d after N."""
    point = as_term(seq(big))
    bound = add(point, d0)
    upper = ctx.have(RE.is_upper(_lower_set(seq), bound))
    with ctx.focus():
        w0 = ctx.intro()
        later, below = ctx.obtain(ctx.intro())  # ∀n. N′ ≤ n → w ≤ s n
        index = PE.add(big, later)
        after_big = _law(ctx, NO.le_add, big, later)
        after_later = ctx.subst(
            _law(ctx, PE.add_comm, later, big), _law(ctx, NO.le_add, later, big)
        )
        value = as_term(seq(index))
        at_index = ctx.mp(ctx.spec(below, index), after_later)  # w ≤ s m
        near = _cauchy_at(ctx, every, index, after_big, big, _law(ctx, NO.le_refl, big))
        close_up = ctx.and_left(_use(ctx, abs_sub_lt, (value, point, d0), near))  # s m < s N + d
        strict = _use(ctx, lt_of_le_of_lt, (w0, value, bound), at_index, close_up)
        ctx.exact(_use(ctx, RE.le_of_lt, (w0, bound), strict))
    return upper


@analysis.theorem
def cauchy_tends() -> Prop:
    """Every Cauchy sequence of reals converges (completeness, without choice)."""
    return ForAll(s, cauchy(s) >> Exists(L, tends(s, L)))


@analysis.proof(cauchy_tends)
def _prove_cauchy_tends(ctx: ProofContext) -> None:
    s0 = ctx.intro()
    h = ctx.intro()
    lower = _lower_set(s0)
    w, u_ = Var("w", Real), Var("u", Real)
    one_pos = ctx.thm(RE.zero_lt_one)
    first, tail = ctx.obtain(ctx.mp(ctx.spec(h, one), one_pos))
    nonempty = ctx.have(Exists(w, as_prop(lower(w))))
    with ctx.focus():
        ctx.exists(sub(as_term(s0(first)), one))
        ctx.exact(_lower_member(ctx, s0, first, tail, one))
    bounded = ctx.have(Exists(u_, RE.is_upper(lower, u_)))
    with ctx.focus():
        ctx.exists(add(as_term(s0(first)), one))
        ctx.exact(_upper_bound(ctx, s0, first, tail, one))
    l0, sup = ctx.obtain(_use(ctx, RE.lub_exists, (lower,), nonempty, bounded))
    is_bound, least = ctx.and_left(sup), ctx.and_right(sup)
    ctx.exists(l0)
    e0 = ctx.intro()
    pos = ctx.intro()
    d0, d_pos, halves = half(ctx, e0, pos)
    big, every = ctx.obtain(ctx.mp(ctx.spec(h, d0), d_pos))
    point = as_term(s0(big))
    low = sub(point, d0)
    below = ctx.mp(ctx.spec(is_bound, low), _lower_member(ctx, s0, big, every, d0))  # s N − d ≤ L
    above = ctx.mp(ctx.spec(least, add(point, d0)), _upper_bound(ctx, s0, big, every, d0))
    raised = le_by(ctx, point, add(l0, d0), sub(l0, low), gap_nonneg(ctx, low, l0, below))
    near_sup = _use(ctx, abs_sub_le_of, (point, l0, d0), raised, above)  # |s N − L| ≤ d
    ctx.exists(big)
    n0 = ctx.intro()
    hn = ctx.intro()
    other = as_term(s0(n0))
    near = _cauchy_at(ctx, every, n0, hn, big, _law(ctx, NO.le_refl, big))  # |s n − s N| < d
    split = add(abs_(sub(other, point)), abs_(sub(point, l0)))
    tri = _law(ctx, abs_add, sub(other, point), sub(point, l0))
    z = _var("_w", Real, other, point, l0)
    whole = add(sub(other, point), sub(point, l0))
    tri = ctx.subst(RE.ring_eq(ctx, whole, sub(other, l0)), tri, (z, le(abs_(z), split)))
    strict = _use(
        ctx,
        add_lt_add_of_lt_of_le,
        (abs_(sub(other, point)), d0, abs_(sub(point, l0)), d0),
        near,
        near_sup,
    )
    result = _use(ctx, lt_of_le_of_lt, (abs_(sub(other, l0)), split, add(d0, d0)), tri, strict)
    ctx.exact(ctx.subst(halves, result))


@analysis.theorem
def cauchy_iff_tends() -> Prop:
    """A real sequence is Cauchy exactly when it converges."""
    return ForAll(s, Iff(cauchy(s), Exists(L, tends(s, L))))


@analysis.proof(cauchy_iff_tends)
def _prove_cauchy_iff_tends(ctx: ProofContext) -> None:
    s0 = ctx.intro()
    ctx.split()
    with ctx.focus():
        ctx.exact(_law(ctx, cauchy_tends, s0))
    with ctx.focus():
        l0, limit = ctx.obtain(ctx.intro())
        ctx.exact(_use(ctx, tends_cauchy, (s0, l0), limit))


# === step 3: continuity and the intermediate value theorem ======================================
#
# Continuity is an abbreviation like convergence: `continuous_at(f, x)` builds
# ∀e. 0 < e → ∃d. 0 < d ∧ ∀y. |y − x| < d → |f y − f x| < e, and `continuous_on(f, a, b)`
# restricts both x and y to [a, b]. The laws for products and inverses use uniform estimates
# (`mul_close`, `inv_close`); the intermediate value theorem takes the least upper bound of
# {x ∈ [a, b] | f x ≤ v} (no choice).

Fn = Fun(Real, Real)
RealPred = Fun(Real, Prop)
f, g = Var("f", Fn), Var("g", Fn)
a, b, c = (Var(name, Real) for name in "abc")
RP, RQ = Var("P", RealPred), Var("Q", RealPred)
_y = Var("y", Real)


@analysis.theorem
def abs_sub_lt_of() -> Prop:
    """x < y + e and y < x + e give |x − y| < e."""
    return ForAll([x, y, e], lt(x, add(y, e)) >> (lt(y, add(x, e)) >> lt(abs_(sub(x, y)), e)))


@analysis.proof(abs_sub_lt_of)
def _prove_abs_sub_lt_of(ctx: ProofContext) -> None:
    x0, y0, e0 = ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    diff = sub(x0, y0)
    gap1 = sub(add(y0, e0), x0)
    gap2 = sub(add(x0, e0), y0)
    above = lt_by(ctx, diff, e0, gap1, gap_pos(ctx, x0, add(y0, e0), h1))
    below = lt_by(ctx, neg(diff), e0, gap2, gap_pos(ctx, y0, add(x0, e0), h2))
    ctx.exact(_use(ctx, abs_lt, (diff, e0), above, below))


@analysis.theorem
def min_exists() -> Prop:
    """Two positive reals have a positive lower bound (their minimum)."""
    d = Var("d", Real)
    return ForAll(
        [u, v], lt(zero, u) >> (lt(zero, v) >> Exists(d, lt(zero, d) & (le(d, u) & le(d, v))))
    )


@analysis.proof(min_exists)
def _prove_min_exists(ctx: ProofContext) -> None:
    u0, v0 = ctx.intro(), ctx.intro()
    hu, hv = ctx.intro(), ctx.intro()
    first, second = ctx.cases(_law(ctx, RE.le_total, u0, v0))
    with ctx.focus():
        ctx.exists(u0)
        ctx.exact(ctx.and_intro(hu, ctx.and_intro(_law(ctx, RE.le_refl, u0), first)))
    with ctx.focus():
        ctx.exists(v0)
        ctx.exact(ctx.and_intro(hv, ctx.and_intro(second, _law(ctx, RE.le_refl, v0))))


def _smaller(
    ctx: ProofContext, first: Term, second: Term, p1: Fact, p2: Fact
) -> tuple[Term, Fact, Fact, Fact]:
    """A fresh d with 0 < d, d ≤ first and d ≤ second."""
    d0, rest = ctx.obtain(_use(ctx, min_exists, (first, second), p1, p2))
    bounds = ctx.and_right(rest)
    return d0, ctx.and_left(rest), ctx.and_left(bounds), ctx.and_right(bounds)


@analysis.theorem
def abs_abs_sub_le() -> Prop:
    """The reverse triangle inequality ||x| − |y|| ≤ |x − y|."""
    return ForAll([x, y], le(abs_(sub(abs_(x), abs_(y))), abs_(sub(x, y))))


@analysis.proof(abs_abs_sub_le)
def _prove_abs_abs_sub_le(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    w = _var("_w", Real, x0, y0)

    def part(s0: Term, t0: Term) -> Fact:
        """|s| − |t| ≤ |s − t| from |(s − t) + t| ≤ |s − t| + |t|."""
        split = add(abs_(sub(s0, t0)), abs_(t0))
        tri = _law(ctx, abs_add, sub(s0, t0), t0)
        tri = ctx.subst(RE.ring_eq(ctx, add(sub(s0, t0), t0), s0), tri, (w, le(abs_(w), split)))
        nonneg = gap_nonneg(ctx, abs_(s0), split, tri)  # 0 ≤ (|s − t| + |t|) − |s|
        lo = sub(abs_(s0), abs_(t0))
        return le_by(ctx, lo, abs_(sub(s0, t0)), sub(split, abs_(s0)), nonneg)

    above = part(x0, y0)
    below = part(y0, x0)  # |y| − |x| ≤ |y − x|
    below = ctx.subst(_law(ctx, abs_sub_comm, y0, x0), below)
    below = ctx.subst(
        RE.group_eq(ctx, sub(abs_(y0), abs_(x0)), neg(sub(abs_(x0), abs_(y0)))), below
    )
    ctx.exact(_use(ctx, abs_le, (sub(abs_(x0), abs_(y0)), abs_(sub(x0, y0))), above, below))


@analysis.theorem
def mul_close() -> Prop:
    """Products are uniformly close: for e > 0 some d > 0 has |u − x| < d → |v − y| < d →
    |u·v − x·y| < e."""
    d = Var("d", Real)
    body = ForAll(
        [u, v],
        lt(abs_(sub(u, x)), d)
        >> (lt(abs_(sub(v, y)), d) >> lt(abs_(sub(mul(u, v), mul(x, y))), e)),
    )
    return ForAll([x, y, e], lt(zero, e) >> Exists(d, lt(zero, d) & body))


@analysis.proof(mul_close)
def _prove_mul_close(ctx: ProofContext) -> None:
    x0, y0, e0 = ctx.intro(), ctx.intro(), ctx.intro()
    pos = ctx.intro()
    one_pos = ctx.thm(RE.zero_lt_one)
    sizes = add(abs_(x0), abs_(y0))
    big = add(sizes, one)
    sizes_nonneg = _use(
        ctx,
        RE.add_nonneg,
        (abs_(x0), abs_(y0)),
        _law(ctx, abs_nonneg, x0),
        _law(ctx, abs_nonneg, y0),
    )
    big_pos = _use(
        ctx,
        lt_of_le_of_lt,
        (zero, sizes, big),
        sizes_nonneg,
        _use(ctx, lt_add_pos, (sizes, one), one_pos),
    )
    d1, rest = ctx.obtain(_use(ctx, scale_exists, (big, e0), big_pos, pos))  # d1·K = e
    d1_pos, scale = ctx.and_left(rest), ctx.and_right(rest)
    d0, d_pos, below_d1, below_one = _smaller(ctx, d1, one, d1_pos, one_pos)
    ctx.exists(d0)
    ctx.split()
    ctx.exact(d_pos)
    u0, v0 = ctx.intro(), ctx.intro()
    hu, hv = ctx.intro(), ctx.intro()
    du, dv = sub(u0, x0), sub(v0, y0)
    hu1 = _use(ctx, lt_of_lt_of_le, (abs_(du), d0, d1), hu, below_d1)
    hv1 = _use(ctx, lt_of_lt_of_le, (abs_(dv), d0, d1), hv, below_d1)
    hv_one = _use(ctx, lt_of_lt_of_le, (abs_(dv), d0, one), hv, below_one)
    split = add(abs_(dv), abs_(y0))
    tri = _law(ctx, abs_add, dv, y0)
    w = _var("_w", Real, u0, v0, x0, y0)
    tri = ctx.subst(RE.ring_eq(ctx, add(dv, y0), v0), tri, (w, le(abs_(w), split)))
    bound_v = add(one, abs_(y0))
    small = _use(
        ctx,
        add_lt_add_of_lt_of_le,
        (abs_(dv), one, abs_(y0), abs_(y0)),
        hv_one,
        _law(ctx, RE.le_refl, abs_(y0)),
    )
    v_below = _use(ctx, lt_of_le_of_lt, (abs_(v0), split, bound_v), tri, small)  # |v| < 1 + |y|
    first = _use(
        ctx,
        mul_lt_mul,
        (abs_(du), d1, abs_(v0), bound_v),
        _law(ctx, abs_nonneg, du),
        hu1,
        _law(ctx, abs_nonneg, v0),
        v_below,
    )
    first = ctx.subst(ctx.symm(_law(ctx, abs_mul, du, v0)), first)  # |(u − x)·v| < d1·(1 + |y|)
    second = _use(
        ctx,
        mul_le_mul,
        (abs_(x0), abs_(x0), abs_(dv), d1),
        _law(ctx, abs_nonneg, x0),
        _law(ctx, RE.le_refl, abs_(x0)),
        _law(ctx, abs_nonneg, dv),
        _use(ctx, RE.le_of_lt, (abs_(dv), d1), hv1),
    )
    second = ctx.subst(ctx.symm(_law(ctx, abs_mul, x0, dv)), second)  # |x·(v − y)| ≤ |x|·d1
    left, right = mul(du, v0), mul(x0, dv)
    bound = add(mul(d1, bound_v), mul(abs_(x0), d1))
    sums = _use(
        ctx,
        add_lt_add_of_lt_of_le,
        (abs_(left), mul(d1, bound_v), abs_(right), mul(abs_(x0), d1)),
        first,
        second,
    )
    whole = add(abs_(left), abs_(right))
    total = _use(
        ctx,
        lt_of_le_of_lt,
        (abs_(add(left, right)), whole, bound),
        _law(ctx, abs_add, left, right),
        sums,
    )
    target = sub(mul(u0, v0), mul(x0, y0))
    total = _move_abs(ctx, total, add(left, right), target, bound)
    ctx.exact(ctx.subst(RE.linear(ctx, bound, e0, [(scale, one)]), total))


@analysis.theorem
def inv_close() -> Prop:
    """Inverses are uniformly close near x ≠ 0: for e > 0 some d > 0 has
    |u − x| < d → |1/u − 1/x| < e."""
    d = Var("d", Real)
    body = ForAll(u, lt(abs_(sub(u, x)), d) >> lt(abs_(sub(inv(u), inv(x))), e))
    return ForAll([x, e], ~Eq(x, zero) >> (lt(zero, e) >> Exists(d, lt(zero, d) & body)))


@analysis.proof(inv_close)
def _prove_inv_close(ctx: ProofContext) -> None:
    x0, e0 = ctx.intro(), ctx.intro()
    nonzero, pos = ctx.intro(), ctx.intro()
    size = abs_(x0)
    size_pos = _use(ctx, abs_pos, (x0,), nonzero)
    d0, d_pos, halves = half(ctx, size, size_pos)  # d + d = |x|
    ed = mul(e0, d0)
    delta = mul(ed, size)
    delta_pos = _use(
        ctx, RE.mul_pos, (ed, size), _use(ctx, RE.mul_pos, (e0, d0), pos, d_pos), size_pos
    )
    c0, c_pos, below_d, below_delta = _smaller(ctx, d0, delta, d_pos, delta_pos)
    ctx.exists(c0)
    ctx.split()
    ctx.exact(c_pos)
    u0 = ctx.intro()
    hu = ctx.intro()
    diff = abs_(sub(u0, x0))
    near = _use(ctx, lt_of_lt_of_le, (diff, c0, d0), hu, below_d)
    closer = _use(ctx, lt_of_lt_of_le, (diff, c0, delta), hu, below_delta)
    _inv_bound(ctx, u0, x0, e0, pos, nonzero, d0, d_pos, halves, near, closer)


# --- continuity at a point ----------------------------------------------------------------------


def near(point: Term, pred: Term) -> Prop:
    """∃d. 0 < d ∧ ∀y. |y − point| < d → pred(y), for pred : Real → Prop."""
    RE._check(point)
    if not isinstance(pred, Term) or pred.sort != RealPred:
        raise AxwTypeError(f"near expects a term of sort Real → Prop, got {pred!r}")
    d = _var("d", Real, point, pred)
    y0 = _var("y", Real, point, pred, d)
    return Exists(d, lt(zero, d) & ForAll(y0, lt(abs_(sub(y0, point)), d) >> as_prop(pred(y0))))


def _check_fn(fn: Term) -> None:
    if not isinstance(fn, Term) or fn.sort != Fn:
        raise AxwTypeError(f"expected a function of sort Real → Real, got {fn!r}")


def _close_to(fn: Term, point: Term, eps: Term) -> Term:
    """λy. |fn(y) − fn(point)| < eps."""
    y0 = _var("y", Real, fn, point, eps)
    return Lam(y0, lt(abs_(sub(as_term(fn(y0)), as_term(fn(point)))), eps))


def continuous_at(fn: Term, point: Term) -> Prop:
    """fn is continuous at point: ∀e. 0 < e → ∃d. 0 < d ∧ ∀y. |y − point| < d →
    |fn(y) − fn(point)| < e."""
    _check_fn(fn)
    RE._check(point)
    eps = _var("e", Real, fn, point)
    return ForAll(eps, lt(zero, eps) >> near(point, _close_to(fn, point, eps)))


def continuous_on(fn: Term, lo: Term, hi: Term) -> Prop:
    """fn is continuous on [lo, hi] (relative to the interval): ∀x ∈ [lo, hi]. ∀e > 0. ∃d > 0.
    ∀y ∈ [lo, hi]. |y − x| < d → |fn(y) − fn(x)| < e."""
    _check_fn(fn)
    RE._check(lo, hi)
    x0 = _var("x", Real, fn, lo, hi)
    eps = _var("e", Real, fn, lo, hi, x0)
    d = _var("d", Real, fn, lo, hi, x0, eps)
    y0 = _var("y", Real, fn, lo, hi, x0, eps, d)

    def inside(t: Term) -> Prop:
        return le(lo, t) & le(t, hi)

    body = lt(abs_(sub(y0, x0)), d) >> lt(abs_(sub(as_term(fn(y0)), as_term(fn(x0)))), eps)
    local = Exists(d, lt(zero, d) & ForAll(y0, inside(y0) >> body))
    return ForAll(x0, inside(x0) >> ForAll(eps, lt(zero, eps) >> local))


def _both_near_pred(first: Term, second: Term) -> Term:
    y0 = _var("y", Real, first, second)
    return Lam(y0, as_prop(first(y0)) & as_prop(second(y0)))


@analysis.theorem
def near_and() -> Prop:
    return ForAll([RP, RQ, x], near(x, RP) >> (near(x, RQ) >> near(x, _both_near_pred(RP, RQ))))


@analysis.proof(near_and)
def _prove_near_and(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    x0 = ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    d1, r1 = ctx.obtain(h1)
    d2, r2 = ctx.obtain(h2)
    d0, d_pos, below1, below2 = _smaller(ctx, d1, d2, ctx.and_left(r1), ctx.and_left(r2))
    ctx.exists(d0)
    ctx.split()
    ctx.exact(d_pos)
    y0 = ctx.intro()
    hy = ctx.intro()
    dist = abs_(sub(y0, x0))
    first = ctx.mp(
        ctx.spec(ctx.and_right(r1), y0), _use(ctx, lt_of_lt_of_le, (dist, d0, d1), hy, below1)
    )
    second = ctx.mp(
        ctx.spec(ctx.and_right(r2), y0), _use(ctx, lt_of_lt_of_le, (dist, d0, d2), hy, below2)
    )
    ctx.exact(ctx.and_intro(first, second))


def _near_fact(
    ctx: ProofContext, fact: Fact, fn: Term, point: Term, eps: Term, pos: Fact
) -> tuple[Fact, Term]:
    """near(point, λy. |fn y − fn point| < eps) from continuous_at(fn, point)."""
    return ctx.mp(ctx.spec(fact, eps), pos), _close_to(fn, point, eps)


def _both_near(
    ctx: ProofContext, point: Term, first: tuple[Fact, Term], second: tuple[Fact, Term]
) -> Fact:
    (f1, p1), (f2, p2) = first, second
    return _use(ctx, near_and, (p1, p2, point), f1, f2)


def _at_point(ctx: ProofContext, fact: Fact) -> tuple[Term, Fact]:
    """For a goal near(x, …) and fact : near(x, …): take the same d, intro y and |y − x| < d,
    and return y with the instance of the fact at y."""
    d0, rest = ctx.obtain(fact)
    ctx.exists(d0)
    ctx.split()
    ctx.exact(ctx.and_left(rest))
    y0 = ctx.intro()
    hy = ctx.intro()
    return y0, ctx.mp(ctx.spec(ctx.and_right(rest), y0), hy)


@analysis.theorem
def continuous_const() -> Prop:
    return ForAll([u, x], continuous_at(Lam(_y, u), x))


@analysis.proof(continuous_const)
def _prove_continuous_const(ctx: ProofContext) -> None:
    u0 = ctx.intro()
    ctx.intro()
    ctx.intro()
    pos = ctx.intro()
    ctx.exists(one)
    ctx.split()
    ctx.exact(ctx.thm(RE.zero_lt_one))
    ctx.intro()
    ctx.intro()
    ctx.rewrite(RE.group_eq(ctx, sub(u0, u0), zero))
    ctx.rewrite(ctx.thm(abs_zero))
    ctx.exact(pos)


@analysis.theorem
def continuous_id() -> Prop:
    return ForAll(x, continuous_at(Lam(_y, _y), x))


@analysis.proof(continuous_id)
def _prove_continuous_id(ctx: ProofContext) -> None:
    ctx.intro()
    e0 = ctx.intro()
    pos = ctx.intro()
    ctx.exists(e0)
    ctx.split()
    ctx.exact(pos)
    ctx.intro()
    ctx.exact(ctx.intro())


@analysis.theorem
def continuous_abs() -> Prop:
    return ForAll(x, continuous_at(Lam(_y, abs_(_y)), x))


@analysis.proof(continuous_abs)
def _prove_continuous_abs(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    e0 = ctx.intro()
    pos = ctx.intro()
    ctx.exists(e0)
    ctx.split()
    ctx.exact(pos)
    y0 = ctx.intro()
    hy = ctx.intro()
    reverse = _law(ctx, abs_abs_sub_le, y0, x0)
    middle = abs_(sub(y0, x0))
    ctx.exact(_use(ctx, lt_of_le_of_lt, (abs_(sub(abs_(y0), abs_(x0))), middle, e0), reverse, hy))


@analysis.theorem
def continuous_add() -> Prop:
    total = Lam(_y, add(as_term(f(_y)), as_term(g(_y))))
    return ForAll(
        [f, g, x], continuous_at(f, x) >> (continuous_at(g, x) >> continuous_at(total, x))
    )


@analysis.proof(continuous_add)
def _prove_continuous_add(ctx: ProofContext) -> None:
    f0, g0, x0 = ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    e0 = ctx.intro()
    pos = ctx.intro()
    d0, d_pos, halves = half(ctx, e0, pos)
    joint = _both_near(
        ctx, x0, _near_fact(ctx, h1, f0, x0, d0, d_pos), _near_fact(ctx, h2, g0, x0, d0, d_pos)
    )
    y0, here = _at_point(ctx, joint)
    fy, gy, fx, gx = (as_term(h(p)) for h, p in ((f0, y0), (g0, y0), (f0, x0), (g0, x0)))
    a0, b0 = sub(fy, fx), sub(gy, gx)
    total = _use(ctx, abs_add_lt, (a0, b0, d0, d0), ctx.and_left(here), ctx.and_right(here))
    target = sub(add(fy, gy), add(fx, gx))
    ctx.exact(ctx.subst(halves, _move_abs(ctx, total, add(a0, b0), target, add(d0, d0))))


@analysis.theorem
def continuous_neg() -> Prop:
    return ForAll([f, x], continuous_at(f, x) >> continuous_at(Lam(_y, neg(as_term(f(_y)))), x))


@analysis.proof(continuous_neg)
def _prove_continuous_neg(ctx: ProofContext) -> None:
    f0, x0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    e0 = ctx.intro()
    pos = ctx.intro()
    y0, here = _at_point(ctx, _near_fact(ctx, h, f0, x0, e0, pos)[0])
    fy, fx = as_term(f0(y0)), as_term(f0(x0))
    diff = sub(fy, fx)
    flipped = ctx.subst(ctx.symm(_law(ctx, abs_neg, diff)), here)
    ctx.exact(_move_abs(ctx, flipped, neg(diff), sub(neg(fy), neg(fx)), e0))


@analysis.theorem
def continuous_sub() -> Prop:
    diff = Lam(_y, sub(as_term(f(_y)), as_term(g(_y))))
    return ForAll([f, g, x], continuous_at(f, x) >> (continuous_at(g, x) >> continuous_at(diff, x)))


@analysis.proof(continuous_sub)
def _prove_continuous_sub(ctx: ProofContext) -> None:
    f0, g0, x0 = ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    flipped = _use(ctx, continuous_neg, (g0, x0), h2)
    ctx.exact(_use(ctx, continuous_add, (f0, Lam(_y, neg(as_term(g0(_y)))), x0), h1, flipped))


@analysis.theorem
def continuous_mul() -> Prop:
    product = Lam(_y, mul(as_term(f(_y)), as_term(g(_y))))
    return ForAll(
        [f, g, x], continuous_at(f, x) >> (continuous_at(g, x) >> continuous_at(product, x))
    )


@analysis.proof(continuous_mul)
def _prove_continuous_mul(ctx: ProofContext) -> None:
    f0, g0, x0 = ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    e0 = ctx.intro()
    pos = ctx.intro()
    fx, gx = as_term(f0(x0)), as_term(g0(x0))
    d0, rest = ctx.obtain(_use(ctx, mul_close, (fx, gx, e0), pos))
    d_pos, estimate = ctx.and_left(rest), ctx.and_right(rest)
    joint = _both_near(
        ctx, x0, _near_fact(ctx, h1, f0, x0, d0, d_pos), _near_fact(ctx, h2, g0, x0, d0, d_pos)
    )
    y0, here = _at_point(ctx, joint)
    fy, gy = as_term(f0(y0)), as_term(g0(y0))
    ctx.exact(_mp_all(ctx, ctx.spec(estimate, fy, gy), ctx.and_left(here), ctx.and_right(here)))


def _mp_all(ctx: ProofContext, fact: Fact, *args: Fact) -> Fact:
    for arg in args:
        fact = ctx.mp(fact, arg)
    return fact


@analysis.theorem
def continuous_inv() -> Prop:
    """If f is continuous at x and f x ≠ 0 then 1/f is continuous at x."""
    flipped = Lam(_y, inv(as_term(f(_y))))
    return ForAll(
        [f, x],
        continuous_at(f, x) >> (~Eq(as_term(f(x)), zero) >> continuous_at(flipped, x)),
    )


@analysis.proof(continuous_inv)
def _prove_continuous_inv(ctx: ProofContext) -> None:
    f0, x0 = ctx.intro(), ctx.intro()
    h, nonzero = ctx.intro(), ctx.intro()
    e0 = ctx.intro()
    pos = ctx.intro()
    fx = as_term(f0(x0))
    d0, rest = ctx.obtain(_use(ctx, inv_close, (fx, e0), nonzero, pos))
    d_pos, estimate = ctx.and_left(rest), ctx.and_right(rest)
    y0, here = _at_point(ctx, _near_fact(ctx, h, f0, x0, d0, d_pos)[0])
    ctx.exact(ctx.mp(ctx.spec(estimate, as_term(f0(y0))), here))


@analysis.theorem
def continuous_div() -> Prop:
    """If f, g are continuous at x and g x ≠ 0 then f/g is continuous at x."""
    quotient = Lam(_y, RE.div(as_term(f(_y)), as_term(g(_y))))
    return ForAll(
        [f, g, x],
        continuous_at(f, x)
        >> (continuous_at(g, x) >> (~Eq(as_term(g(x)), zero) >> continuous_at(quotient, x))),
    )


@analysis.proof(continuous_div)
def _prove_continuous_div(ctx: ProofContext) -> None:
    f0, g0, x0 = ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2, nonzero = ctx.intro(), ctx.intro(), ctx.intro()
    flipped = _use(ctx, continuous_inv, (g0, x0), h2, nonzero)
    ctx.exact(_use(ctx, continuous_mul, (f0, Lam(_y, inv(as_term(g0(_y)))), x0), h1, flipped))


@analysis.theorem
def continuous_comp() -> Prop:
    """If f is continuous at x and g at f x then g ∘ f is continuous at x."""
    composite = Lam(_y, as_term(g(as_term(f(_y)))))
    return ForAll(
        [f, g, x],
        continuous_at(f, x) >> (continuous_at(g, as_term(f(x))) >> continuous_at(composite, x)),
    )


@analysis.proof(continuous_comp)
def _prove_continuous_comp(ctx: ProofContext) -> None:
    f0, g0, x0 = ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    e0 = ctx.intro()
    pos = ctx.intro()
    d1, rest = ctx.obtain(_near_fact(ctx, h2, g0, as_term(f0(x0)), e0, pos)[0])
    y0, here = _at_point(ctx, _near_fact(ctx, h1, f0, x0, d1, ctx.and_left(rest))[0])
    ctx.exact(ctx.mp(ctx.spec(ctx.and_right(rest), as_term(f0(y0))), here))


@analysis.theorem
def tends_comp() -> Prop:
    """If s → x and f is continuous at x then f(s n) → f x."""
    image = Lam(_n, as_term(f(as_term(s(_n)))))
    return ForAll([f, s, x], continuous_at(f, x) >> (tends(s, x) >> tends(image, as_term(f(x)))))


@analysis.proof(tends_comp)
def _prove_tends_comp(ctx: ProofContext) -> None:
    f0, s0, x0 = ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    e0 = ctx.intro()
    pos = ctx.intro()
    d0, rest = ctx.obtain(_near_fact(ctx, h1, f0, x0, e0, pos)[0])
    n0, here = _at_index(ctx, close(ctx, h2, s0, x0, d0, ctx.and_left(rest))[0])
    ctx.exact(ctx.mp(ctx.spec(ctx.and_right(rest), as_term(s0(n0))), here))


@analysis.theorem
def continuous_on_of_at() -> Prop:
    """A function continuous at every point of [a, b] is continuous on [a, b]."""
    every = ForAll(x, (le(a, x) & le(x, b)) >> continuous_at(f, x))
    return ForAll([f, a, b], every >> continuous_on(f, a, b))


@analysis.proof(continuous_on_of_at)
def _prove_continuous_on_of_at(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.intro()
    h = ctx.intro()
    x0 = ctx.intro()
    inside = ctx.intro()
    e0 = ctx.intro()
    pos = ctx.intro()
    d0, rest = ctx.obtain(ctx.mp(ctx.spec(ctx.mp(ctx.spec(h, x0), inside), e0), pos))
    ctx.exists(d0)
    ctx.split()
    ctx.exact(ctx.and_left(rest))
    y0 = ctx.intro()
    ctx.intro()
    ctx.exact(ctx.spec(ctx.and_right(rest), y0))


# --- the intermediate value theorem ----------------------------------------------------------


def _absurd_lt(ctx: ProofContext, t: Term, loop: Fact) -> Fact:
    """⊥ from t < t."""
    return ctx.mp(_law(ctx, RE.lt_irrefl, t), loop)


@analysis.theorem
def intermediate_value() -> Prop:
    """A function continuous on [a, b] with f a ≤ v ≤ f b takes the value v in [a, b]."""
    hit = (le(a, c) & le(c, b)) & Eq(as_term(f(c)), v)
    return ForAll(
        [f, a, b, v],
        le(a, b)
        >> (
            continuous_on(f, a, b)
            >> (le(as_term(f(a)), v) >> (le(v, as_term(f(b))) >> Exists(c, hit)))
        ),
    )


@analysis.proof(intermediate_value)
def _prove_intermediate_value(ctx: ProofContext) -> None:
    f0, a0, b0, v0 = (ctx.intro() for _ in range(4))
    hab, cont, fa, fb = (ctx.intro() for _ in range(4))
    w = _var("w", Real, f0, a0, b0, v0)
    below = Lam(w, (le(a0, w) & le(w, b0)) & le(as_term(f0(w)), v0))  # {x ∈ [a, b] | f x ≤ v}
    a_in = ctx.and_intro(ctx.and_intro(_law(ctx, RE.le_refl, a0), hab), fa)
    b_upper = ctx.have(RE.is_upper(below, b0))
    with ctx.focus():
        ctx.intro()
        member = ctx.intro()
        ctx.exact(ctx.and_right(ctx.and_left(member)))
    nonempty = ctx.have(Exists(w, as_prop(below(w))))
    with ctx.focus():
        ctx.exists(a0)
        ctx.exact(a_in)
    bound_var = _var("u", Real, f0, a0, b0, v0)
    bounded = ctx.have(Exists(bound_var, RE.is_upper(below, bound_var)))
    with ctx.focus():
        ctx.exists(b0)
        ctx.exact(b_upper)
    c0, sup = ctx.obtain(_use(ctx, RE.lub_exists, (below,), nonempty, bounded))
    is_bound, least = ctx.and_left(sup), ctx.and_right(sup)
    a_le_c = ctx.mp(ctx.spec(is_bound, a0), a_in)
    c_le_b = ctx.mp(ctx.spec(least, b0), b_upper)
    inside_c = ctx.and_intro(a_le_c, c_le_b)
    cont_c = ctx.mp(ctx.spec(cont, c0), inside_c)
    fc = as_term(f0(c0))

    def local(eps: Term, pos: Fact) -> tuple[Term, Fact, Fact]:
        """d > 0 with ∀y ∈ [a, b]. |y − c| < d → |f y − f c| < eps."""
        d0, rest = ctx.obtain(ctx.mp(ctx.spec(cont_c, eps), pos))
        return d0, ctx.and_left(rest), ctx.and_right(rest)

    def at(estimate: Fact, y0: Term, inside: Fact, dist: Fact) -> Fact:
        return ctx.mp(ctx.mp(ctx.spec(estimate, y0), inside), dist)

    not_below = ctx.have(~lt(fc, v0))
    with ctx.focus():
        low = ctx.intro()
        eps = sub(v0, fc)
        d0, d_pos, estimate = local(eps, gap_pos(ctx, fc, v0, low))
        c_lt_b = ctx.have(lt(c0, b0))
        with ctx.focus():
            yes, no = ctx.cases(_law(ctx, lt_or_le, c0, b0))
            with ctx.focus():
                ctx.exact(yes)
            with ctx.focus():
                ctx.exfalso()
                same = _use(ctx, RE.le_antisymm, (c0, b0), c_le_b, no)
                at_c = ctx.subst(ctx.symm(same), fb)  # v ≤ f c
                ctx.exact(_absurd_lt(ctx, v0, _use(ctx, lt_of_le_of_lt, (v0, fc, v0), at_c, low)))
        h0, h_pos, halves = half(ctx, d0, d_pos)
        room = sub(b0, c0)
        t0, t_pos, t_le_h, t_le_room = _smaller(ctx, h0, room, h_pos, gap_pos(ctx, c0, b0, c_lt_b))
        y0 = add(c0, t0)
        c_lt_y = _use(ctx, lt_add_pos, (c0, t0), t_pos)
        a_le_y = _use(
            ctx, RE.le_trans, (a0, c0, y0), a_le_c, _use(ctx, RE.le_of_lt, (c0, y0), c_lt_y)
        )
        y_le_b = le_by(ctx, y0, b0, sub(room, t0), gap_nonneg(ctx, t0, room, t_le_room))
        h_lt_d = lt_by(ctx, h0, d0, h0, h_pos, [(halves, one)])
        t_lt_d = _use(ctx, lt_of_le_of_lt, (t0, h0, d0), t_le_h, h_lt_d)
        y_near = _use(ctx, add_lt_add_left, (t0, d0, c0), t_lt_d)  # c + t < c + d
        c_near = lt_by(
            ctx, c0, add(y0, d0), add(t0, d0), _use(ctx, add_pos, (t0, d0), t_pos, d_pos)
        )
        dist = _use(ctx, abs_sub_lt_of, (y0, c0, d0), y_near, c_near)
        fy = as_term(f0(y0))
        close_y = at(estimate, y0, ctx.and_intro(a_le_y, y_le_b), dist)
        fy_lt = ctx.and_left(_use(ctx, abs_sub_lt, (fy, fc, eps), close_y))  # f y < f c + (v − f c)
        z = _var("_w", Real, fy, fc, v0)
        fy_lt = ctx.subst(RE.ring_eq(ctx, add(fc, eps), v0), fy_lt, (z, lt(fy, z)))
        y_in = ctx.and_intro(ctx.and_intro(a_le_y, y_le_b), _use(ctx, RE.le_of_lt, (fy, v0), fy_lt))
        y_le_c = ctx.mp(ctx.spec(is_bound, y0), y_in)
        ctx.exact(_absurd_lt(ctx, c0, _use(ctx, lt_of_lt_of_le, (c0, y0, c0), c_lt_y, y_le_c)))
    not_above = ctx.have(~lt(v0, fc))
    with ctx.focus():
        high = ctx.intro()
        eps = sub(fc, v0)
        d0, d_pos, estimate = local(eps, gap_pos(ctx, v0, fc, high))
        h0, h_pos, halves = half(ctx, d0, d_pos)
        low_c = sub(c0, h0)
        lower_upper = ctx.have(RE.is_upper(below, low_c))
        with ctx.focus():
            w0 = ctx.intro()
            member = ctx.intro()
            yes, no = ctx.cases(_law(ctx, lt_or_le, low_c, w0))
            with ctx.focus():
                ctx.exfalso()
                w_le_c = ctx.mp(ctx.spec(is_bound, w0), member)
                c_up = _use(ctx, lt_add_pos, (c0, d0), d_pos)
                w_near = _use(ctx, lt_of_le_of_lt, (w0, c0, add(c0, d0)), w_le_c, c_up)
                gap = add(sub(w0, low_c), h0)
                gap_ok = _use(
                    ctx, add_pos, (sub(w0, low_c), h0), gap_pos(ctx, low_c, w0, yes), h_pos
                )
                c_near = lt_by(ctx, c0, add(w0, d0), gap, gap_ok, [(halves, one)])
                dist = _use(ctx, abs_sub_lt_of, (w0, c0, d0), w_near, c_near)
                fw = as_term(f0(w0))
                close_w = at(estimate, w0, ctx.and_left(member), dist)
                fw_gt = ctx.and_right(
                    _use(ctx, abs_sub_lt, (fw, fc, eps), close_w)
                )  # f c < f w + e
                above_v = lt_by(
                    ctx, v0, fw, sub(add(fw, eps), fc), gap_pos(ctx, fc, add(fw, eps), fw_gt)
                )
                loop = _use(ctx, lt_of_lt_of_le, (v0, fw, v0), above_v, ctx.and_right(member))
                ctx.exact(_absurd_lt(ctx, v0, loop))
            with ctx.focus():
                ctx.exact(no)
        c_le_low = ctx.mp(ctx.spec(least, low_c), lower_upper)
        low_lt = lt_by(ctx, low_c, c0, h0, h_pos)
        ctx.exact(
            _absurd_lt(ctx, low_c, _use(ctx, lt_of_lt_of_le, (low_c, c0, low_c), low_lt, c_le_low))
        )
    value = ctx.have(Eq(fc, v0))
    with ctx.focus():
        smaller, rest = ctx.cases(_law(ctx, lt_or_le, fc, v0))
        with ctx.focus():
            ctx.exfalso()
            ctx.exact(ctx.mp(not_below, smaller))
        with ctx.focus():
            larger, done = ctx.cases(_law(ctx, lt_or_le, v0, fc))
            with ctx.focus():
                ctx.exfalso()
                ctx.exact(ctx.mp(not_above, larger))
            with ctx.focus():
                ctx.exact(_use(ctx, RE.le_antisymm, (fc, v0), done, rest))
    ctx.exists(c0)
    ctx.exact(ctx.and_intro(inside_c, value))


# --- squares (M12f) --------------------------------------------------------------------------


@analysis.theorem
def sq_nonneg() -> Prop:
    """0 ≤ x² (written x**2 = x·x with the notation of language-spec §23)."""
    return ForAll(x, le(zero, mul(x, x)))


@analysis.proof(sq_nonneg)
def _prove_sq_nonneg(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    pos, nonpos = _signs(ctx, x0)
    with ctx.focus():
        ctx.exact(_use(ctx, RE.mul_nonneg, (x0, x0), pos, pos))
    with ctx.focus():
        flip = _use(ctx, RE.neg_nonneg, (x0,), nonpos)
        square = _use(ctx, RE.mul_nonneg, (neg(x0), neg(x0)), flip, flip)
        w = _var("_w", Real, x0)
        same = RE.ring_eq(ctx, mul(neg(x0), neg(x0)), mul(x0, x0))
        ctx.exact(ctx.subst(same, square, (w, le(zero, w))))


# --- the order laws of linarith for Real (M12f, language-spec §23.4) ---------------------------

register(
    Real,
    __name__,
    interpreted={_abs.name: "abs"},  # |x|: abs_of_nonneg, abs_of_nonpos
    linarith=LinearLaws(
        zero_lt_one=rule(RE.zero_lt_one),
        lt_irrefl=rule(RE.lt_irrefl),
        le_refl=rule(RE.le_refl),
        le_of_lt=rule(RE.le_of_lt),
        lt_or_le=rule(lt_or_le),
        le_antisymm=rule(RE.le_antisymm),
        sub_pos=rule(sub_pos),
        sub_nonneg=rule(sub_nonneg),
        add_pos=rule(add_pos),
        add_pos_of_nonneg=rule(add_pos_of_nonneg),
        add_nonneg=rule(RE.add_nonneg),
        mul_pos=rule(RE.mul_pos),
        mul_nonneg=rule(RE.mul_nonneg),
        identities=declare_identities(analysis, Real, add, mul, neg, zero, one, RE.ring_eq),
    ),
)


# --- LaTeX display (tooling-spec §5.3) --------------------------------------------------

typeset(_abs, r"\lvert #1 \rvert")
typeset(tends, r"\lim_{n \to \infty} #1(n) = #2", args=(Fun(Nat, Real), Real))
typeset(cauchy, r"\operatorname{Cauchy}(#1)", args=(Fun(Nat, Real),))
typeset(continuous_at, r"\lim_{y \to #2} #1(y) = #1(#2)", args=(Fun(Real, Real), Real))
typeset(continuous_on, r"#1 \in C[#2, #3]", args=(Fun(Real, Real), Real, Real))
