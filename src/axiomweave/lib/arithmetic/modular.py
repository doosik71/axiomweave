"""The standard theory `arith.mod`: subtraction, case functions, mod and div (language-spec §14.11).

All functions are primitive recursive definitions (logic-spec §17). Truncated
subtraction `sub`, the sign `sg` and the arithmetic case function `ite` let later
definitions branch on a condition without leaving arithmetic: `ite(c, x, y)` is x
when c ≠ 0 and y when c = 0. `mod(n, b)` and `div(n, b)` count n up while
wrapping at b, so for b ≠ 0 they are the remainder and quotient of
`exists_div_mod`; for b = 0 they are n and 0.
"""

from axiomweave import Eq, ForAll, Ne, Prop, Term, Theory, Var
from axiomweave.language.notation import typeset
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.language.ring import prove_equal
from axiomweave.lib.arithmetic.divisibility import (
    add_eq_zero_left,
    div_mod_unique,
    divisibility,
    dvd,
    dvd_zero,
    pos_of_ne_zero,
)
from axiomweave.lib.arithmetic.order import (
    add_eq_zero_right,
    le,
    le_antisymm,
    le_lt_or_eq,
    le_refl,
    le_total,
    le_zero,
    lt,
    lt_irrefl,
    not_succ_le_zero,
    succ_le_succ,
)
from axiomweave.lib.arithmetic.peano import (
    Nat,
    add,
    add_comm,
    add_succ,
    add_zero,
    mul,
    numeral,
    succ,
    succ_add,
    succ_ne_zero,
    zero,
    zero_add,
    zero_mul,
)

mod_theory = Theory("arith.mod", imports=[divisibility])

one = numeral(1)
a, b, c, d, k, m, n, q, r, x, y = (
    Var(name, Nat) for name in ("a", "b", "c", "d", "k", "m", "n", "q", "r", "x", "y")
)

pred = mod_theory.define_rec("pred", [], Nat, zero=lambda: zero, succ=lambda n, rec: n)
sub = mod_theory.define_rec("sub", [Nat], Nat, zero=lambda m: m, succ=lambda m, n, rec: pred(rec))
sg = mod_theory.define_rec("sg", [], Nat, zero=lambda: zero, succ=lambda n, rec: numeral(1))
ite = mod_theory.define(
    "ite",
    [Nat, Nat, Nat],
    Nat,
    lambda c, x, y: add(mul(sg(c), x), mul(sub(numeral(1), sg(c)), y)),
)
dist = mod_theory.define("dist", [Nat, Nat], Nat, lambda x, y: add(sub(x, y), sub(y, x)))
eqb = mod_theory.define("eqb", [Nat, Nat], Nat, lambda x, y: sub(numeral(1), sg(dist(x, y))))
modr = mod_theory.define_rec(
    "modr",
    [Nat],
    Nat,
    zero=lambda b: zero,
    succ=lambda b, n, rec: ite(eqb(succ(rec), b), zero, succ(rec)),
)
divr = mod_theory.define_rec(
    "divr",
    [Nat],
    Nat,
    zero=lambda b: zero,
    succ=lambda b, n, rec: ite(eqb(succ(modr(b, n)), b), succ(rec), rec),
)
mod = mod_theory.define("mod", [Nat, Nat], Nat, lambda n, b: modr(b, n))
div = mod_theory.define("div", [Nat, Nat], Nat, lambda n, b: divr(b, n))
dvdb = mod_theory.define("dvdb", [Nat, Nat], Nat, lambda d, a: eqb(mod(a, d), zero))


def _spec(ctx: ProofContext, decl: object, *terms: Term) -> Fact:
    return ctx.spec(ctx.thm(decl), *terms)


def _ring(ctx: ProofContext) -> None:
    """Close a goal t = u that is a commutative semiring identity (no SymPy needed)."""
    t, u = ctx.goals[0].target.sides
    ctx.exact(prove_equal(ctx, t, u))


def succ_of_ne_zero(ctx: ProofContext, t: Term, ne: Fact) -> tuple[Term, Fact]:
    """From t ≠ 0, a new variable j and the fact t = S(j)."""
    j, hj = ctx.obtain(ctx.mp(_spec(ctx, pos_of_ne_zero, t), ne))  # 1 + j = t
    one_plus = ctx.trans(
        _spec(ctx, succ_add, zero, j), ctx.congr(_spec(ctx, zero_add, j), (x, succ(x)))
    )  # 1 + j = S(j)
    return j, ctx.symm(ctx.trans(ctx.symm(one_plus), hj))


# --- defining equations ---------------------------------------------------------------------


def _equation(name: str, statement: Prop, definition: object, right: bool) -> object:
    def function() -> Prop:
        return statement

    function.__name__ = name
    handle = mod_theory.theorem(function)

    @mod_theory.proof(handle)
    def _(ctx: ProofContext) -> None:
        both = ctx.thm(definition)
        ctx.exact(ctx.and_right(both) if right else ctx.and_left(both))

    return handle


pred_zero = _equation("pred_zero", Eq(pred(zero), zero), pred, False)
pred_succ = _equation("pred_succ", ForAll(n, Eq(pred(succ(n)), n)), pred, True)
sub_zero = _equation("sub_zero", ForAll(m, Eq(sub(m, zero), m)), sub, False)
sub_succ = _equation("sub_succ", ForAll([m, n], Eq(sub(m, succ(n)), pred(sub(m, n)))), sub, True)
sg_zero = _equation("sg_zero", Eq(sg(zero), zero), sg, False)
sg_succ = _equation("sg_succ", ForAll(n, Eq(sg(succ(n)), one)), sg, True)
modr_zero = _equation("modr_zero", ForAll(b, Eq(modr(b, zero), zero)), modr, False)
modr_succ = _equation(
    "modr_succ",
    ForAll(
        [b, n],
        Eq(
            modr(b, succ(n)),
            ite(eqb(succ(modr(b, n)), b), zero, succ(modr(b, n))),
        ),
    ),
    modr,
    True,
)
divr_zero = _equation("divr_zero", ForAll(b, Eq(divr(b, zero), zero)), divr, False)
divr_succ = _equation(
    "divr_succ",
    ForAll(
        [b, n],
        Eq(divr(b, succ(n)), ite(eqb(succ(modr(b, n)), b), succ(divr(b, n)), divr(b, n))),
    ),
    divr,
    True,
)


# --- truncated subtraction ------------------------------------------------------------------


@mod_theory.theorem
def zero_sub() -> Prop:
    return ForAll(n, Eq(sub(zero, n), zero))


@mod_theory.proof(zero_sub)
def _prove_zero_sub(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ctx.exact(_spec(ctx, sub_zero, zero))
    with ctx.focus():
        k0 = ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(_spec(ctx, sub_succ, zero, k0))
        ctx.rewrite(ih)
        ctx.exact(ctx.thm(pred_zero))


@mod_theory.theorem
def succ_sub_succ() -> Prop:
    return ForAll([m, n], Eq(sub(succ(m), succ(n)), sub(m, n)))


@mod_theory.proof(succ_sub_succ)
def _prove_succ_sub_succ(ctx: ProofContext) -> None:
    m0 = ctx.intro()
    ctx.induction()
    with ctx.focus():  # S(m) - 1 = pred(S(m)) = m = m - 0
        ctx.rewrite(_spec(ctx, sub_succ, succ(m0), zero))
        ctx.rewrite(_spec(ctx, sub_zero, succ(m0)))
        ctx.rewrite(_spec(ctx, pred_succ, m0))
        ctx.rewrite(_spec(ctx, sub_zero, m0))
        ctx.rfl()
    with ctx.focus():
        k0 = ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(_spec(ctx, sub_succ, succ(m0), succ(k0)))
        ctx.rewrite(ih)
        ctx.rewrite(_spec(ctx, sub_succ, m0, k0))
        ctx.rfl()


@mod_theory.theorem
def sub_self() -> Prop:
    return ForAll(n, Eq(sub(n, n), zero))


@mod_theory.proof(sub_self)
def _prove_sub_self(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ctx.exact(_spec(ctx, sub_zero, zero))
    with ctx.focus():
        k0 = ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(_spec(ctx, succ_sub_succ, k0, k0))
        ctx.exact(ih)


@mod_theory.theorem
def add_sub_cancel() -> Prop:
    return ForAll([m, n], Eq(sub(add(m, n), n), m))


@mod_theory.proof(add_sub_cancel)
def _prove_add_sub_cancel(ctx: ProofContext) -> None:
    m0 = ctx.intro()
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(_spec(ctx, sub_zero, add(m0, zero)))
        ctx.exact(_spec(ctx, add_zero, m0))
    with ctx.focus():
        k0 = ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(_spec(ctx, add_succ, m0, k0))
        ctx.rewrite(_spec(ctx, succ_sub_succ, add(m0, k0), k0))
        ctx.exact(ih)


@mod_theory.theorem
def add_sub_cancel_left() -> Prop:
    return ForAll([m, n], Eq(sub(add(n, m), n), m))


@mod_theory.proof(add_sub_cancel_left)
def _prove_add_sub_cancel_left(ctx: ProofContext) -> None:
    m0 = ctx.intro()
    n0 = ctx.intro()
    ctx.rewrite(_spec(ctx, add_comm, n0, m0))
    ctx.exact(_spec(ctx, add_sub_cancel, m0, n0))


@mod_theory.theorem
def sub_add_cancel() -> Prop:
    return ForAll([n, m], le(n, m) >> Eq(add(sub(m, n), n), m))


@mod_theory.proof(sub_add_cancel)
def _prove_sub_add_cancel(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.intro()
    k0, hk = ctx.obtain(ctx.intro())  # n + k = m
    ctx.rewrite(hk, reverse=True)
    ctx.rewrite(_spec(ctx, add_comm, n0, k0))
    ctx.rewrite(_spec(ctx, add_sub_cancel, k0, n0))
    ctx.rfl()


@mod_theory.theorem
def sub_self_add() -> Prop:
    return ForAll([m, k], Eq(sub(m, add(m, k)), zero))


@mod_theory.proof(sub_self_add)
def _prove_sub_self_add(ctx: ProofContext) -> None:
    m0 = ctx.intro()
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(_spec(ctx, add_zero, m0))
        ctx.exact(_spec(ctx, sub_self, m0))
    with ctx.focus():
        k0 = ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(_spec(ctx, add_succ, m0, k0))
        ctx.rewrite(_spec(ctx, sub_succ, m0, add(m0, k0)))
        ctx.rewrite(ih)
        ctx.exact(ctx.thm(pred_zero))


@mod_theory.theorem
def sub_eq_zero_of_le() -> Prop:
    return ForAll([m, n], le(m, n) >> Eq(sub(m, n), zero))


@mod_theory.proof(sub_eq_zero_of_le)
def _prove_sub_eq_zero_of_le(ctx: ProofContext) -> None:
    m0 = ctx.intro()
    ctx.intro()
    k0, hk = ctx.obtain(ctx.intro())  # m + k = n
    ctx.rewrite(hk, reverse=True)
    ctx.exact(_spec(ctx, sub_self_add, m0, k0))


@mod_theory.theorem
def le_of_sub_eq_zero() -> Prop:
    return ForAll([m, n], Eq(sub(m, n), zero) >> le(m, n))


@mod_theory.proof(le_of_sub_eq_zero)
def _prove_le_of_sub_eq_zero(ctx: ProofContext) -> None:
    m0 = ctx.intro()
    n0 = ctx.intro()
    h = ctx.intro()
    below, above = ctx.cases(_spec(ctx, le_total, m0, n0))
    with ctx.focus():
        ctx.exact(below)
    with ctx.focus():  # n ≤ m: (m - n) + n = m with m - n = 0, so n = m
        back = ctx.mp(_spec(ctx, sub_add_cancel, n0, m0), above)
        back = ctx.subst(h, back)  # 0 + n = m
        same = ctx.trans(ctx.symm(_spec(ctx, zero_add, n0)), back)  # n = m
        ctx.rewrite(same)
        ctx.exact(_spec(ctx, le_refl, m0))


@mod_theory.theorem
def sub_le() -> Prop:
    return ForAll([m, n], le(sub(m, n), m))


@mod_theory.proof(sub_le)
def _prove_sub_le(ctx: ProofContext) -> None:
    m0 = ctx.intro()
    n0 = ctx.intro()
    below, above = ctx.cases(_spec(ctx, le_total, n0, m0))
    with ctx.focus():  # (m - n) + n = m
        ctx.exists(n0)
        ctx.exact(ctx.mp(_spec(ctx, sub_add_cancel, n0, m0), below))
    with ctx.focus():  # m ≤ n: m - n = 0
        ctx.rewrite(ctx.mp(_spec(ctx, sub_eq_zero_of_le, m0, n0), above))
        ctx.exact(_spec(ctx, le_zero, m0))


# --- sign, case function and equality test -------------------------------------------------


@mod_theory.theorem
def ite_zero() -> Prop:
    return ForAll([x, y], Eq(ite(zero, x, y), y))


@mod_theory.proof(ite_zero)
def _prove_ite_zero(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    y0 = ctx.intro()
    ctx.rewrite(_spec(ctx, ite, zero, x0, y0))
    ctx.rewrite(ctx.thm(sg_zero))
    ctx.rewrite(_spec(ctx, sub_zero, one))
    _ring(ctx)


@mod_theory.theorem
def ite_succ() -> Prop:
    return ForAll([c, x, y], Eq(ite(succ(c), x, y), x))


@mod_theory.proof(ite_succ)
def _prove_ite_succ(ctx: ProofContext) -> None:
    c0 = ctx.intro()
    x0 = ctx.intro()
    y0 = ctx.intro()
    ctx.rewrite(_spec(ctx, ite, succ(c0), x0, y0))
    ctx.rewrite(_spec(ctx, sg_succ, c0))
    ctx.rewrite(_spec(ctx, sub_self, one))
    _ring(ctx)


@mod_theory.theorem
def ite_of_ne_zero() -> Prop:
    return ForAll([c, x, y], Ne(c, zero) >> Eq(ite(c, x, y), x))


@mod_theory.proof(ite_of_ne_zero)
def _prove_ite_of_ne_zero(ctx: ProofContext) -> None:
    c0 = ctx.intro()
    x0 = ctx.intro()
    y0 = ctx.intro()
    j, same = succ_of_ne_zero(ctx, c0, ctx.intro())
    ctx.rewrite(same)
    ctx.exact(_spec(ctx, ite_succ, j, x0, y0))


@mod_theory.theorem
def dist_self() -> Prop:
    return ForAll(x, Eq(dist(x, x), zero))


@mod_theory.proof(dist_self)
def _prove_dist_self(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.rewrite(_spec(ctx, dist, x0, x0))
    ctx.rewrite(_spec(ctx, sub_self, x0))
    ctx.exact(_spec(ctx, add_zero, zero))


@mod_theory.theorem
def eq_of_dist_eq_zero() -> Prop:
    return ForAll([x, y], Eq(dist(x, y), zero) >> Eq(x, y))


@mod_theory.proof(eq_of_dist_eq_zero)
def _prove_eq_of_dist_eq_zero(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    y0 = ctx.intro()
    h = ctx.subst(_spec(ctx, dist, x0, y0), ctx.intro())  # (x - y) + (y - x) = 0
    left = ctx.mp(_spec(ctx, add_eq_zero_left, sub(x0, y0), sub(y0, x0)), h)
    right = ctx.mp(_spec(ctx, add_eq_zero_right, sub(x0, y0), sub(y0, x0)), h)
    x_le = ctx.mp(_spec(ctx, le_of_sub_eq_zero, x0, y0), left)
    y_le = ctx.mp(_spec(ctx, le_of_sub_eq_zero, y0, x0), right)
    ctx.exact(ctx.mp(ctx.mp(_spec(ctx, le_antisymm, x0, y0), x_le), y_le))


@mod_theory.theorem
def eqb_self() -> Prop:
    return ForAll(x, Eq(eqb(x, x), one))


@mod_theory.proof(eqb_self)
def _prove_eqb_self(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.rewrite(_spec(ctx, eqb, x0, x0))
    ctx.rewrite(_spec(ctx, dist_self, x0))
    ctx.rewrite(ctx.thm(sg_zero))
    ctx.exact(_spec(ctx, sub_zero, one))


@mod_theory.theorem
def eqb_of_eq() -> Prop:
    return ForAll([x, y], Eq(x, y) >> Eq(eqb(x, y), one))


@mod_theory.proof(eqb_of_eq)
def _prove_eqb_of_eq(ctx: ProofContext) -> None:
    ctx.intro()
    y0 = ctx.intro()
    ctx.rewrite(ctx.intro())
    ctx.exact(_spec(ctx, eqb_self, y0))


@mod_theory.theorem
def eqb_of_ne() -> Prop:
    return ForAll([x, y], Ne(x, y) >> Eq(eqb(x, y), zero))


@mod_theory.proof(eqb_of_ne)
def _prove_eqb_of_ne(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    y0 = ctx.intro()
    different = ctx.intro()
    nonzero = ctx.have(Ne(dist(x0, y0), zero))
    with ctx.focus():
        h = ctx.intro()
        ctx.exact(ctx.mp(different, ctx.mp(_spec(ctx, eq_of_dist_eq_zero, x0, y0), h)))
    j, same = succ_of_ne_zero(ctx, dist(x0, y0), nonzero)
    ctx.rewrite(_spec(ctx, eqb, x0, y0))
    ctx.rewrite(same)
    ctx.rewrite(_spec(ctx, sg_succ, j))
    ctx.exact(_spec(ctx, sub_self, one))


# --- mod and div ------------------------------------------------------------------------------


@mod_theory.theorem
def div_step() -> Prop:
    """The wrapping step of the division: b·q + r = k and S(r) = b give b·S(q) + 0 = S(k)."""
    return ForAll(
        [b, q, r, k],
        Eq(add(mul(b, q), r), k) >> (Eq(succ(r), b) >> Eq(add(mul(b, succ(q)), zero), succ(k))),
    )


@mod_theory.proof(div_step)
def _prove_div_step(ctx: ProofContext) -> None:
    for _ in range(4):
        ctx.intro()
    total = ctx.intro()
    wrap = ctx.intro()
    ctx.rewrite(total, reverse=True)
    ctx.rewrite(wrap, reverse=True)
    _ring(ctx)


@mod_theory.theorem
def divr_modr_spec() -> Prop:
    return ForAll(
        b,
        Ne(b, zero) >> ForAll(n, Eq(add(mul(b, divr(b, n)), modr(b, n)), n) & lt(modr(b, n), b)),
    )


@mod_theory.proof(divr_modr_spec)
def _prove_divr_modr_spec(ctx: ProofContext) -> None:
    b0 = ctx.intro()
    nonzero = ctx.intro()
    positive = ctx.mp(_spec(ctx, pos_of_ne_zero, b0), nonzero)  # 0 < b
    ctx.induction()
    with ctx.focus():  # b · 0 + 0 = 0 and 0 < b
        ctx.rewrite(_spec(ctx, divr_zero, b0))
        ctx.rewrite(_spec(ctx, modr_zero, b0))
        ctx.split()
        with ctx.focus():
            _ring(ctx)
        with ctx.focus():
            ctx.exact(positive)
    with ctx.focus():
        k0 = ctx.intro()
        ih = ctx.intro()
        r0, q0 = modr(b0, k0), divr(b0, k0)
        total, below = ctx.and_left(ih), ctx.and_right(ih)  # b·q + r = k, S(r) ≤ b
        ctx.rewrite(_spec(ctx, divr_succ, b0, k0))
        ctx.rewrite(_spec(ctx, modr_succ, b0, k0))
        strict, wrap = ctx.cases(ctx.mp(_spec(ctx, le_lt_or_eq, succ(r0), b0), below))
        with ctx.focus():  # S(r) < b: no wrap, the remainder grows
            differ = ctx.have(Ne(succ(r0), b0))
            with ctx.focus():
                h = ctx.intro()
                looped = ctx.subst(h, strict)  # b < b
                ctx.exact(ctx.mp(_spec(ctx, lt_irrefl, b0), looped))
            ctx.rewrite(ctx.mp(_spec(ctx, eqb_of_ne, succ(r0), b0), differ))
            ctx.rewrite(_spec(ctx, ite_zero, succ(q0), q0))
            ctx.rewrite(_spec(ctx, ite_zero, zero, succ(r0)))
            ctx.split()
            with ctx.focus():
                ctx.rewrite(_spec(ctx, add_succ, mul(b0, q0), r0))
                ctx.rewrite(total)
                ctx.rfl()
            with ctx.focus():
                ctx.exact(strict)
        with ctx.focus():  # S(r) = b: wrap to 0 and count one more b
            ctx.rewrite(ctx.mp(_spec(ctx, eqb_of_eq, succ(r0), b0), wrap))
            ctx.rewrite(_spec(ctx, ite_succ, zero, succ(q0), q0))
            ctx.rewrite(_spec(ctx, ite_succ, zero, zero, succ(r0)))
            ctx.split()
            with ctx.focus():
                ctx.exact(ctx.mp(ctx.mp(_spec(ctx, div_step, b0, q0, r0, k0), total), wrap))
            with ctx.focus():
                ctx.exact(positive)


@mod_theory.theorem
def div_mod_spec() -> Prop:
    return ForAll(
        [n, b],
        Ne(b, zero) >> (Eq(add(mul(b, div(n, b)), mod(n, b)), n) & lt(mod(n, b), b)),
    )


@mod_theory.proof(div_mod_spec)
def _prove_div_mod_spec(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    b0 = ctx.intro()
    nonzero = ctx.intro()
    ctx.rewrite(_spec(ctx, div, n0, b0))
    ctx.rewrite(_spec(ctx, mod, n0, b0))
    ctx.exact(ctx.spec(ctx.mp(_spec(ctx, divr_modr_spec, b0), nonzero), n0))


@mod_theory.theorem
def div_add_mod() -> Prop:
    return ForAll([n, b], Ne(b, zero) >> Eq(add(mul(b, div(n, b)), mod(n, b)), n))


@mod_theory.proof(div_add_mod)
def _prove_div_add_mod(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    b0 = ctx.intro()
    ctx.exact(ctx.and_left(ctx.mp(_spec(ctx, div_mod_spec, n0, b0), ctx.intro())))


@mod_theory.theorem
def mod_lt() -> Prop:
    return ForAll([n, b], Ne(b, zero) >> lt(mod(n, b), b))


@mod_theory.proof(mod_lt)
def _prove_mod_lt(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    b0 = ctx.intro()
    ctx.exact(ctx.and_right(ctx.mp(_spec(ctx, div_mod_spec, n0, b0), ctx.intro())))


@mod_theory.theorem
def mod_zero_right() -> Prop:
    return ForAll(n, Eq(mod(n, zero), n))


@mod_theory.proof(mod_zero_right)
def _prove_mod_zero_right(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.rewrite(_spec(ctx, mod, n0, zero))
    lemma = ctx.have(ForAll(n, Eq(modr(zero, n), n)))
    with ctx.focus():
        ctx.induction()
        with ctx.focus():
            ctx.exact(_spec(ctx, modr_zero, zero))
        with ctx.focus():
            k0 = ctx.intro()
            ih = ctx.intro()
            ctx.rewrite(_spec(ctx, modr_succ, zero, k0))
            ctx.rewrite(ih)
            never = _spec(ctx, succ_ne_zero, k0)
            ctx.rewrite(ctx.mp(_spec(ctx, eqb_of_ne, succ(k0), zero), never))
            ctx.exact(_spec(ctx, ite_zero, zero, succ(k0)))
    ctx.exact(ctx.spec(lemma, n0))


@mod_theory.theorem
def div_zero_right() -> Prop:
    return ForAll(n, Eq(div(n, zero), zero))


@mod_theory.proof(div_zero_right)
def _prove_div_zero_right(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.rewrite(_spec(ctx, div, n0, zero))
    lemma = ctx.have(ForAll(n, Eq(divr(zero, n), zero)))
    with ctx.focus():
        ctx.induction()
        with ctx.focus():
            ctx.exact(_spec(ctx, divr_zero, zero))
        with ctx.focus():
            k0 = ctx.intro()
            ih = ctx.intro()
            ctx.rewrite(_spec(ctx, divr_succ, zero, k0))
            r0 = modr(zero, k0)
            never = _spec(ctx, succ_ne_zero, r0)
            ctx.rewrite(ctx.mp(_spec(ctx, eqb_of_ne, succ(r0), zero), never))
            ctx.rewrite(_spec(ctx, ite_zero, succ(divr(zero, k0)), divr(zero, k0)))
            ctx.exact(ih)
    ctx.exact(ctx.spec(lemma, n0))


@mod_theory.theorem
def eq_zero_or_pos() -> Prop:
    return ForAll(n, Eq(n, zero) | lt(zero, n))


@mod_theory.proof(eq_zero_or_pos)
def _prove_eq_zero_or_pos(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ctx.left()
        ctx.rfl()
    with ctx.focus():
        k0 = ctx.intro()
        ctx.intro()
        ctx.right()
        ctx.exact(ctx.mp(_spec(ctx, succ_le_succ, zero, k0), _spec(ctx, le_zero, k0)))


@mod_theory.theorem
def mod_unique() -> Prop:
    return ForAll(
        [b, q, r, n],
        lt(r, b) >> (Eq(add(mul(b, q), r), n) >> (Eq(mod(n, b), r) & Eq(div(n, b), q))),
    )


@mod_theory.proof(mod_unique)
def _prove_mod_unique(ctx: ProofContext) -> None:
    b0 = ctx.intro()
    q0 = ctx.intro()
    r0 = ctx.intro()
    n0 = ctx.intro()
    below = ctx.intro()
    total = ctx.intro()
    nonzero = ctx.have(Ne(b0, zero))
    with ctx.focus():  # r < b, so b ≠ 0
        h = ctx.intro()
        at_zero = ctx.subst(h, below)  # S(r) ≤ 0
        ctx.exact(ctx.mp(_spec(ctx, not_succ_le_zero, r0), at_zero))
    spec = ctx.mp(_spec(ctx, div_mod_spec, n0, b0), nonzero)
    same = ctx.trans(total, ctx.symm(ctx.and_left(spec)))  # b·q + r = b·div + mod
    unique = _spec(ctx, div_mod_unique, b0, q0, r0, div(n0, b0), mod(n0, b0))
    both = ctx.mp(ctx.mp(ctx.mp(unique, below), ctx.and_right(spec)), same)
    ctx.exact(ctx.and_intro(ctx.symm(ctx.and_right(both)), ctx.symm(ctx.and_left(both))))


@mod_theory.theorem
def mod_of_lt() -> Prop:
    return ForAll([n, b], lt(n, b) >> Eq(mod(n, b), n))


@mod_theory.proof(mod_of_lt)
def _prove_mod_of_lt(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    b0 = ctx.intro()
    below = ctx.intro()
    total = ctx.have(Eq(add(mul(b0, zero), n0), n0))
    with ctx.focus():
        _ring(ctx)
    unique = _spec(ctx, mod_unique, b0, zero, n0, n0)
    ctx.exact(ctx.and_left(ctx.mp(ctx.mp(unique, below), total)))


@mod_theory.theorem
def mod_add_mul() -> Prop:
    return ForAll([a, b, k], Eq(mod(add(a, mul(b, k)), b), mod(a, b)))


@mod_theory.proof(mod_add_mul)
def _prove_mod_add_mul(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    b0 = ctx.intro()
    k0 = ctx.intro()
    zero_b, positive = ctx.cases(_spec(ctx, eq_zero_or_pos, b0))
    with ctx.focus():  # b = 0: a + 0·k = a
        ctx.rewrite(zero_b)
        ctx.rewrite(_spec(ctx, zero_mul, k0))
        ctx.rewrite(_spec(ctx, add_zero, a0))
        ctx.rfl()
    with ctx.focus():  # a + b·k = b·(div(a, b) + k) + mod(a, b)
        nonzero = ctx.have(Ne(b0, zero))
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(ctx.mp(_spec(ctx, not_succ_le_zero, zero), ctx.subst(h, positive)))
        spec = ctx.mp(_spec(ctx, div_mod_spec, a0, b0), nonzero)
        q0, r0 = div(a0, b0), mod(a0, b0)
        regroup = prove_equal(  # b·(q + k) + r = (b·q + r) + b·k
            ctx, add(mul(b0, add(q0, k0)), r0), add(add(mul(b0, q0), r0), mul(b0, k0))
        )
        shifted = ctx.trans(regroup, ctx.congr(ctx.and_left(spec), (x, add(x, mul(b0, k0)))))
        unique = _spec(ctx, mod_unique, b0, add(q0, k0), r0, add(a0, mul(b0, k0)))
        ctx.exact(ctx.and_left(ctx.mp(ctx.mp(unique, ctx.and_right(spec)), shifted)))


@mod_theory.theorem
def mod_zero_left() -> Prop:
    return ForAll(b, Eq(mod(zero, b), zero))


@mod_theory.proof(mod_zero_left)
def _prove_mod_zero_left(ctx: ProofContext) -> None:
    b0 = ctx.intro()
    ctx.rewrite(_spec(ctx, mod, zero, b0))
    ctx.exact(_spec(ctx, modr_zero, b0))


@mod_theory.theorem
def mod_self() -> Prop:
    return ForAll(b, Eq(mod(b, b), zero))


@mod_theory.proof(mod_self)
def _prove_mod_self(ctx: ProofContext) -> None:
    b0 = ctx.intro()
    moved = _spec(ctx, mod_add_mul, zero, b0, one)  # mod(0 + b·1, b) = mod(0, b)
    norm = ctx.have(Eq(add(zero, mul(b0, one)), b0))
    with ctx.focus():
        _ring(ctx)
    moved = ctx.subst(norm, moved)  # mod(b, b) = mod(0, b)
    ctx.exact(ctx.trans(moved, _spec(ctx, mod_zero_left, b0)))


# --- divisibility as a computation -------------------------------------------------------


@mod_theory.theorem
def dvd_of_mod_eq_zero() -> Prop:
    return ForAll([a, d], Eq(mod(a, d), zero) >> dvd(d, a))


@mod_theory.proof(dvd_of_mod_eq_zero)
def _prove_dvd_of_mod_eq_zero(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    d0 = ctx.intro()
    h = ctx.intro()
    zero_d, positive = ctx.cases(_spec(ctx, eq_zero_or_pos, d0))
    with ctx.focus():  # d = 0: mod(a, 0) = a = 0
        is_zero = ctx.trans(ctx.symm(_spec(ctx, mod_zero_right, a0)), ctx.subst(zero_d, h))
        ctx.rewrite(zero_d)
        ctx.rewrite(is_zero)
        ctx.exact(_spec(ctx, dvd_zero, zero))
    with ctx.focus():
        nonzero = ctx.have(Ne(d0, zero))
        with ctx.focus():
            e = ctx.intro()
            ctx.exact(ctx.mp(_spec(ctx, not_succ_le_zero, zero), ctx.subst(e, positive)))
        total = ctx.mp(_spec(ctx, div_add_mod, a0, d0), nonzero)  # d·q + mod = a
        total = ctx.subst(h, total)  # d·q + 0 = a
        ctx.exists(div(a0, d0))
        ctx.exact(ctx.trans(ctx.symm(_spec(ctx, add_zero, mul(d0, div(a0, d0)))), total))


@mod_theory.theorem
def mod_eq_zero_of_dvd() -> Prop:
    return ForAll([a, d], dvd(d, a) >> Eq(mod(a, d), zero))


@mod_theory.proof(mod_eq_zero_of_dvd)
def _prove_mod_eq_zero_of_dvd(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    d0 = ctx.intro()
    k0, hk = ctx.obtain(ctx.intro())  # d·k = a
    zero_d, positive = ctx.cases(_spec(ctx, eq_zero_or_pos, d0))
    with ctx.focus():  # a = 0·k = 0
        at_zero = ctx.trans(ctx.symm(ctx.subst(zero_d, hk)), _spec(ctx, zero_mul, k0))  # a = 0
        ctx.rewrite(at_zero)
        ctx.exact(_spec(ctx, mod_zero_left, d0))
    with ctx.focus():
        total = ctx.have(Eq(add(mul(d0, k0), zero), a0))
        with ctx.focus():
            ctx.rewrite(_spec(ctx, add_zero, mul(d0, k0)))
            ctx.exact(hk)
        unique = _spec(ctx, mod_unique, d0, k0, zero, a0)
        ctx.exact(ctx.and_left(ctx.mp(ctx.mp(unique, positive), total)))


@mod_theory.theorem
def dvdb_of_dvd() -> Prop:
    return ForAll([d, a], dvd(d, a) >> Eq(dvdb(d, a), one))


@mod_theory.proof(dvdb_of_dvd)
def _prove_dvdb_of_dvd(ctx: ProofContext) -> None:
    d0 = ctx.intro()
    a0 = ctx.intro()
    h = ctx.intro()
    ctx.rewrite(_spec(ctx, dvdb, d0, a0))
    ctx.rewrite(ctx.mp(_spec(ctx, mod_eq_zero_of_dvd, a0, d0), h))
    ctx.exact(_spec(ctx, eqb_self, zero))


@mod_theory.theorem
def dvdb_of_not_dvd() -> Prop:
    return ForAll([d, a], ~dvd(d, a) >> Eq(dvdb(d, a), zero))


@mod_theory.proof(dvdb_of_not_dvd)
def _prove_dvdb_of_not_dvd(ctx: ProofContext) -> None:
    d0 = ctx.intro()
    a0 = ctx.intro()
    h = ctx.intro()
    differ = ctx.have(Ne(mod(a0, d0), zero))
    with ctx.focus():
        e = ctx.intro()
        ctx.exact(ctx.mp(h, ctx.mp(_spec(ctx, dvd_of_mod_eq_zero, a0, d0), e)))
    ctx.rewrite(_spec(ctx, dvdb, d0, a0))
    ctx.exact(ctx.mp(_spec(ctx, eqb_of_ne, mod(a0, d0), zero), differ))


# --- LaTeX display (tooling-spec §5.3) --------------------------------------------------

typeset(sub, r"#1 \mathbin{\dot{-}} #2")
typeset(mod, r"#1 \bmod #2")
typeset(div, r"\lfloor #1 / #2 \rfloor")
