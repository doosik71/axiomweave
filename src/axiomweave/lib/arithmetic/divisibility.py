"""Multiplication, divisibility and division on the natural numbers (language-spec §14.7).

`dvd(m, n)` is an abbreviation outside the kernel, like `le` and `lt` (§14.6):
it builds `∃k:Nat. m · k = n`. Division is the theorem `exists_div_mod`
(with `div_mod_unique`), not a function symbol, so no constants or axioms are
added and every theorem depends only on the standard `arith` axioms.
"""

from axiomweave import Eq, Exists, ForAll, Ne, Prop, Term, Theory, Var
from axiomweave.core.expressions import _fresh_name
from axiomweave.errors import AxwTypeError
from axiomweave.language.notation import typeset
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.arithmetic.order import (
    add_eq_self,
    add_eq_zero_right,
    add_left_cancel,
    le,
    le_antisymm,
    le_lt_or_eq,
    le_trans,
    lt,
    lt_irrefl,
    lt_or_ge,
    order,
)
from axiomweave.lib.arithmetic.peano import (
    Nat,
    add,
    add_assoc,
    add_comm,
    add_succ,
    add_zero,
    mul,
    mul_add,
    mul_assoc,
    mul_comm,
    mul_one,
    mul_succ,
    mul_zero,
    one_mul,
    succ,
    succ_add,
    succ_inj,
    succ_ne_zero,
    zero,
    zero_add,
    zero_mul,
)


def dvd(m: Term, n: Term) -> Prop:
    """m ∣ n, written ∃k:Nat. m · k = n (the bound variable avoids m's and n's names)."""
    for t in (m, n):
        if not isinstance(t, Term) or t.sort != Nat:
            raise AxwTypeError(f"dvd expects terms of sort Nat, got {t!r}")
    taken = {name for t in (m, n) for name, _ in t.free_vars()}
    k = Var("k" if "k" not in taken else _fresh_name("k", taken), Nat)
    return Exists(k, Eq(mul(m, k), n))


divisibility = Theory("arith.divisibility", imports=[order])

a, b, c, d, m, n = (Var(name, Nat) for name in ("a", "b", "c", "d", "m", "n"))
q, r, q1, q2, r1, r2 = (Var(name, Nat) for name in ("q", "r", "q1", "q2", "r1", "r2"))
z = Var("z", Nat)
one = succ(zero)


def _spec(ctx: ProofContext, decl: object, *terms: Term) -> Fact:
    return ctx.spec(ctx.thm(decl), *terms)


def _absurd(ctx: ProofContext, bottom: Fact) -> None:
    ctx.exact(ctx.absurd(bottom, ctx.goals[0].target))


# --- auxiliary arithmetic -------------------------------------------------------------


@divisibility.theorem
def add_eq_zero_left() -> Prop:
    return ForAll([m, n], Eq(add(m, n), zero) >> Eq(m, zero))


@divisibility.proof(add_eq_zero_left)
def _prove_add_eq_zero_left(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    swapped = ctx.trans(_spec(ctx, add_comm, n0, m0), h)  # n + m = 0
    ctx.exact(ctx.mp(_spec(ctx, add_eq_zero_right, n0, m0), swapped))


@divisibility.theorem
def add_right_cancel() -> Prop:
    return ForAll([a, m, n], Eq(add(m, a), add(n, a)) >> Eq(m, n))


@divisibility.proof(add_right_cancel)
def _prove_add_right_cancel(ctx: ProofContext) -> None:
    a0, m0, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    h = ctx.intro()
    left = ctx.trans(_spec(ctx, add_comm, a0, m0), ctx.trans(h, _spec(ctx, add_comm, n0, a0)))
    ctx.exact(ctx.mp(_spec(ctx, add_left_cancel, a0, m0, n0), left))  # from a + m = a + n


@divisibility.theorem
def mul_eq_zero() -> Prop:
    return ForAll([m, n], Eq(mul(m, n), zero) >> (Eq(m, zero) | Eq(n, zero)))


@divisibility.proof(mul_eq_zero)
def _prove_mul_eq_zero(ctx: ProofContext) -> None:
    m0 = ctx.intro()
    ctx.induction()  # on n, as a case split
    with ctx.focus():  # n = 0
        ctx.intro()
        ctx.right()
        ctx.rfl()
    with ctx.focus():  # m · S(x) = m · x + m = 0 gives m = 0
        x = ctx.intro()
        ctx.intro()
        h = ctx.intro()
        ctx.left()
        expanded = ctx.trans(ctx.symm(_spec(ctx, mul_succ, m0, x)), h)
        ctx.exact(ctx.mp(_spec(ctx, add_eq_zero_right, mul(m0, x), m0), expanded))


@divisibility.theorem
def mul_left_cancel() -> Prop:
    return ForAll([a, m, n], Ne(a, zero) >> (Eq(mul(a, m), mul(a, n)) >> Eq(m, n)))


@divisibility.proof(mul_left_cancel)
def _prove_mul_left_cancel(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    ctx.induction()  # on m, with n still universal
    with ctx.focus():  # a · 0 = a · n → 0 = n
        n0 = ctx.intro()
        ha, h = ctx.intro(), ctx.intro()
        product_zero = ctx.trans(ctx.symm(h), _spec(ctx, mul_zero, a0))  # a · n = 0
        left, right = ctx.cases(ctx.mp(_spec(ctx, mul_eq_zero, a0, n0), product_zero))
        with ctx.focus():
            _absurd(ctx, ctx.mp(ha, left))
        with ctx.focus():
            ctx.exact(ctx.symm(right))
    with ctx.focus():
        x = ctx.intro()
        ih = ctx.intro()  # ∀n. a ≠ 0 → a · x = a · n → x = n
        ctx.induction()  # on n, as a case split
        with ctx.focus():  # a · S(x) = a · 0 is impossible
            ha, h = ctx.intro(), ctx.intro()
            sum_zero = ctx.trans(
                ctx.symm(_spec(ctx, mul_succ, a0, x)), ctx.trans(h, _spec(ctx, mul_zero, a0))
            )  # a · x + a = 0
            _absurd(
                ctx, ctx.mp(ha, ctx.mp(_spec(ctx, add_eq_zero_right, mul(a0, x), a0), sum_zero))
            )
        with ctx.focus():  # a · x + a = a · y + a → x = y
            y = ctx.intro()
            ctx.intro()
            ha, h = ctx.intro(), ctx.intro()
            sums = ctx.trans(
                ctx.symm(_spec(ctx, mul_succ, a0, x)), ctx.trans(h, _spec(ctx, mul_succ, a0, y))
            )
            products = ctx.mp(_spec(ctx, add_right_cancel, a0, mul(a0, x), mul(a0, y)), sums)
            same = ctx.mp(ctx.mp(ctx.spec(ih, y), ha), products)
            ctx.exact(ctx.congr(same, (z, succ(z))))


@divisibility.theorem
def eq_one_of_mul_eq_one() -> Prop:
    return ForAll([m, n], Eq(mul(m, n), one) >> Eq(m, one))


@divisibility.proof(eq_one_of_mul_eq_one)
def _prove_eq_one_of_mul_eq_one(ctx: ProofContext) -> None:
    ctx.induction()  # on m, as a case split
    with ctx.focus():  # 0 · n = 1 is impossible
        n0 = ctx.intro()
        h = ctx.intro()
        bad = ctx.trans(ctx.symm(_spec(ctx, zero_mul, n0)), h)  # 0 = 1
        _absurd(ctx, ctx.mp(_spec(ctx, succ_ne_zero, zero), ctx.symm(bad)))
    with ctx.focus():
        x = ctx.intro()
        ctx.intro()
        ctx.induction()  # on n, as a case split
        with ctx.focus():  # S(x) · 0 = 1 is impossible
            h = ctx.intro()
            bad = ctx.trans(ctx.symm(_spec(ctx, mul_zero, succ(x))), h)
            _absurd(ctx, ctx.mp(_spec(ctx, succ_ne_zero, zero), ctx.symm(bad)))
        with ctx.focus():  # S(x) · y + S(x) = 1 gives S(S(x) · y + x) = S(0)
            y = ctx.intro()
            ctx.intro()
            h = ctx.intro()
            head = mul(succ(x), y)
            expanded = ctx.trans(ctx.symm(_spec(ctx, mul_succ, succ(x), y)), h)
            shifted = ctx.trans(ctx.symm(_spec(ctx, add_succ, head, x)), expanded)
            inner = ctx.mp(_spec(ctx, succ_inj, add(head, x), zero), shifted)  # S(x)·y + x = 0
            x_zero = ctx.mp(_spec(ctx, add_eq_zero_right, head, x), inner)
            ctx.exact(ctx.congr(x_zero, (z, succ(z))))


@divisibility.theorem
def pos_of_ne_zero() -> Prop:
    return ForAll(n, Ne(n, zero) >> lt(zero, n))


@divisibility.proof(pos_of_ne_zero)
def _prove_pos_of_ne_zero(ctx: ProofContext) -> None:
    ctx.induction()  # on n, as a case split
    with ctx.focus():  # 0 ≠ 0 is false
        h = ctx.intro()
        _absurd(ctx, ctx.mp(h, ctx.refl(zero)))
    with ctx.focus():  # 1 + x = S(x)
        x = ctx.intro()
        ctx.intro()
        ctx.intro()
        ctx.exists(x)
        shifted = ctx.congr(_spec(ctx, zero_add, x), (z, succ(z)))  # S(0 + x) = S(x)
        ctx.exact(ctx.trans(_spec(ctx, succ_add, zero, x), shifted))


# --- multiplication and order ---------------------------------------------------------


@divisibility.theorem
def le_mul_succ() -> Prop:
    return ForAll([m, n], le(m, mul(m, succ(n))))


@divisibility.proof(le_mul_succ)
def _prove_le_mul_succ(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    ctx.exists(mul(m0, n0))
    ctx.rewrite(_spec(ctx, mul_succ, m0, n0))  # m + m · n = m · n + m
    ctx.exact(_spec(ctx, add_comm, m0, mul(m0, n0)))


@divisibility.theorem
def mul_le_mul_left() -> Prop:
    return ForAll([c, m, n], le(m, n) >> le(mul(c, m), mul(c, n)))


@divisibility.proof(mul_le_mul_left)
def _prove_mul_le_mul_left(ctx: ProofContext) -> None:
    c0, m0 = ctx.intro(), ctx.intro()
    ctx.intro()
    j, e = ctx.obtain(ctx.intro())  # m + j = n
    ctx.exists(mul(c0, j))
    ctx.rewrite(_spec(ctx, mul_add, c0, m0, j), reverse=True)  # c · (m + j) = c · n
    ctx.rewrite(e)
    ctx.rfl()


@divisibility.theorem
def le_of_mul_le_mul_left() -> Prop:
    return ForAll([c, m, n], Ne(c, zero) >> (le(mul(c, m), mul(c, n)) >> le(m, n)))


@divisibility.proof(le_of_mul_le_mul_left)
def _prove_le_of_mul_le_mul_left(ctx: ProofContext) -> None:
    c0, m0, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    hc, h = ctx.intro(), ctx.intro()
    below, above = ctx.cases(_spec(ctx, lt_or_ge, n0, m0))
    with ctx.focus():  # n < m contradicts c · m ≤ c · n
        j, e = ctx.obtain(below)  # S(n) + j = m
        k, f = ctx.obtain(h)  # c · m + k = c · n
        m_eq = ctx.trans(
            ctx.symm(e),
            ctx.trans(_spec(ctx, succ_add, n0, j), ctx.symm(_spec(ctx, add_succ, n0, j))),
        )  # m = n + S(j)
        cn, cj = mul(c0, n0), mul(c0, succ(j))
        cm = ctx.trans(ctx.congr(m_eq, (z, mul(c0, z))), _spec(ctx, mul_add, c0, n0, succ(j)))
        moved = ctx.trans(ctx.symm(ctx.congr(cm, (z, add(z, k)))), f)  # (cn + cj) + k = cn
        regrouped = ctx.trans(ctx.symm(_spec(ctx, add_assoc, cn, cj, k)), moved)
        rest = ctx.mp(_spec(ctx, add_eq_self, cn, add(cj, k)), regrouped)  # cj + k = 0
        cj_zero = ctx.mp(_spec(ctx, add_eq_zero_left, cj, k), rest)  # c · S(j) = 0
        left, right = ctx.cases(ctx.mp(_spec(ctx, mul_eq_zero, c0, succ(j)), cj_zero))
        with ctx.focus():
            _absurd(ctx, ctx.mp(hc, left))
        with ctx.focus():
            _absurd(ctx, ctx.mp(_spec(ctx, succ_ne_zero, j), right))
    with ctx.focus():
        ctx.exact(above)


# --- divisibility ---------------------------------------------------------------------


@divisibility.theorem
def dvd_refl() -> Prop:
    return ForAll(n, dvd(n, n))


@divisibility.proof(dvd_refl)
def _prove_dvd_refl(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.exists(one)
    ctx.exact(_spec(ctx, mul_one, n0))


@divisibility.theorem
def dvd_zero() -> Prop:
    return ForAll(n, dvd(n, zero))


@divisibility.proof(dvd_zero)
def _prove_dvd_zero(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.exists(zero)
    ctx.exact(_spec(ctx, mul_zero, n0))


@divisibility.theorem
def one_dvd() -> Prop:
    return ForAll(n, dvd(one, n))


@divisibility.proof(one_dvd)
def _prove_one_dvd(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.exists(n0)
    ctx.exact(_spec(ctx, one_mul, n0))


@divisibility.theorem
def eq_zero_of_zero_dvd() -> Prop:
    return ForAll(n, dvd(zero, n) >> Eq(n, zero))


@divisibility.proof(eq_zero_of_zero_dvd)
def _prove_eq_zero_of_zero_dvd(ctx: ProofContext) -> None:
    ctx.intro()
    k, e = ctx.obtain(ctx.intro())  # 0 · k = n
    ctx.exact(ctx.trans(ctx.symm(e), _spec(ctx, zero_mul, k)))


@divisibility.theorem
def dvd_mul_right() -> Prop:
    return ForAll([a, b], dvd(a, mul(a, b)))


@divisibility.proof(dvd_mul_right)
def _prove_dvd_mul_right(ctx: ProofContext) -> None:
    ctx.intro()
    b0 = ctx.intro()
    ctx.exists(b0)
    ctx.rfl()


@divisibility.theorem
def dvd_mul_left() -> Prop:
    return ForAll([a, b], dvd(a, mul(b, a)))


@divisibility.proof(dvd_mul_left)
def _prove_dvd_mul_left(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    ctx.exists(b0)
    ctx.exact(_spec(ctx, mul_comm, a0, b0))


@divisibility.theorem
def dvd_trans() -> Prop:
    return ForAll([a, b, c], dvd(a, b) >> (dvd(b, c) >> dvd(a, c)))


@divisibility.proof(dvd_trans)
def _prove_dvd_trans(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    ctx.intro()
    ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    k1, e1 = ctx.obtain(h1)  # a · k1 = b
    k2, e2 = ctx.obtain(h2)  # b · k2 = c
    ctx.exists(mul(k1, k2))
    ctx.rewrite(_spec(ctx, mul_assoc, a0, k1, k2), reverse=True)  # (a · k1) · k2 = c
    ctx.rewrite(e1)
    ctx.exact(e2)


@divisibility.theorem
def dvd_mul_of_dvd() -> Prop:
    return ForAll([a, b, c], dvd(a, b) >> dvd(a, mul(b, c)))


@divisibility.proof(dvd_mul_of_dvd)
def _prove_dvd_mul_of_dvd(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    ctx.intro()
    c0 = ctx.intro()
    k, e = ctx.obtain(ctx.intro())  # a · k = b
    ctx.exists(mul(k, c0))
    ctx.rewrite(_spec(ctx, mul_assoc, a0, k, c0), reverse=True)  # (a · k) · c = b · c
    ctx.rewrite(e)
    ctx.rfl()


@divisibility.theorem
def dvd_add() -> Prop:
    return ForAll([a, m, n], dvd(a, m) >> (dvd(a, n) >> dvd(a, add(m, n))))


@divisibility.proof(dvd_add)
def _prove_dvd_add(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    ctx.intro()
    ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    k1, e1 = ctx.obtain(h1)  # a · k1 = m
    k2, e2 = ctx.obtain(h2)  # a · k2 = n
    ctx.exists(add(k1, k2))
    ctx.rewrite(_spec(ctx, mul_add, a0, k1, k2))  # a · k1 + a · k2 = m + n
    ctx.rewrite(e1)
    ctx.rewrite(e2)
    ctx.rfl()


@divisibility.theorem
def dvd_add_right() -> Prop:
    return ForAll([a, m, n], dvd(a, m) >> (dvd(a, add(m, n)) >> dvd(a, n)))


@divisibility.proof(dvd_add_right)
def _prove_dvd_add_right(ctx: ProofContext) -> None:
    ctx.induction()  # on a, as a case split
    with ctx.focus():  # 0 ∣ m + n forces n = 0
        m0, n0 = ctx.intro(), ctx.intro()
        ctx.intro()
        h2 = ctx.intro()
        sum_zero = ctx.mp(_spec(ctx, eq_zero_of_zero_dvd, add(m0, n0)), h2)
        n_zero = ctx.mp(_spec(ctx, add_eq_zero_right, m0, n0), sum_zero)
        ctx.exists(zero)
        ctx.exact(ctx.trans(_spec(ctx, mul_zero, zero), ctx.symm(n_zero)))
    with ctx.focus():  # a = S(x) ≠ 0: a · k1 ≤ a · k2, so k1 ≤ k2 and n = a · (k2 - k1)
        x = ctx.intro()
        ctx.intro()
        m0, n0 = ctx.intro(), ctx.intro()
        h1, h2 = ctx.intro(), ctx.intro()
        a0 = succ(x)
        k1, e1 = ctx.obtain(h1)  # a · k1 = m
        k2, e2 = ctx.obtain(h2)  # a · k2 = m + n
        bound = ctx.have(le(mul(a0, k1), mul(a0, k2)))
        with ctx.focus():
            ctx.exists(n0)
            ctx.rewrite(e1)
            ctx.exact(ctx.symm(e2))
        law = _spec(ctx, le_of_mul_le_mul_left, a0, k1, k2)
        j, ej = ctx.obtain(ctx.mp(ctx.mp(law, _spec(ctx, succ_ne_zero, x)), bound))  # k1 + j = k2
        ctx.exists(j)
        split = ctx.trans(
            ctx.congr(ctx.symm(ej), (z, mul(a0, z))), _spec(ctx, mul_add, a0, k1, j)
        )  # a · k2 = a · k1 + a · j
        sums = ctx.subst(e1, ctx.trans(ctx.symm(e2), split))  # m + n = m + a · j
        ctx.exact(ctx.symm(ctx.mp(_spec(ctx, add_left_cancel, m0, n0, mul(a0, j)), sums)))


@divisibility.theorem
def dvd_antisymm() -> Prop:
    return ForAll([m, n], dvd(m, n) >> (dvd(n, m) >> Eq(m, n)))


@divisibility.proof(dvd_antisymm)
def _prove_dvd_antisymm(ctx: ProofContext) -> None:
    ctx.induction()  # on m, as a case split
    with ctx.focus():  # 0 ∣ n gives n = 0
        n0 = ctx.intro()
        h1 = ctx.intro()
        ctx.intro()
        ctx.exact(ctx.symm(ctx.mp(_spec(ctx, eq_zero_of_zero_dvd, n0), h1)))
    with ctx.focus():  # m = S(x) ≠ 0: m · (k1 · k2) = m · 1, so k1 = 1
        x = ctx.intro()
        ctx.intro()
        ctx.intro()
        h1, h2 = ctx.intro(), ctx.intro()
        m0 = succ(x)
        k1, e1 = ctx.obtain(h1)  # m · k1 = n
        k2, e2 = ctx.obtain(h2)  # n · k2 = m
        back = ctx.trans(ctx.congr(e1, (z, mul(z, k2))), e2)  # (m · k1) · k2 = m
        loop = ctx.trans(ctx.symm(_spec(ctx, mul_assoc, m0, k1, k2)), back)
        units = ctx.trans(loop, ctx.symm(_spec(ctx, mul_one, m0)))  # m · (k1 · k2) = m · 1
        law = _spec(ctx, mul_left_cancel, m0, mul(k1, k2), one)
        product = ctx.mp(ctx.mp(law, _spec(ctx, succ_ne_zero, x)), units)  # k1 · k2 = 1
        k1_one = ctx.mp(_spec(ctx, eq_one_of_mul_eq_one, k1, k2), product)
        scaled = ctx.trans(ctx.congr(ctx.symm(k1_one), (z, mul(m0, z))), e1)  # m · 1 = n
        ctx.exact(ctx.trans(ctx.symm(_spec(ctx, mul_one, m0)), scaled))


@divisibility.theorem
def le_of_dvd() -> Prop:
    return ForAll([m, n], Ne(n, zero) >> (dvd(m, n) >> le(m, n)))


@divisibility.proof(le_of_dvd)
def _prove_le_of_dvd(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    hn = ctx.intro()
    k, e = ctx.obtain(ctx.intro())  # m · k = n
    i = Var("i", Nat)
    cases = ctx.have(ForAll(i, Eq(mul(m0, i), n0) >> le(m0, n0)))
    with ctx.focus():  # split on the factor i = 0 or i = S(i')
        ctx.induction()
        with ctx.focus():  # m · 0 = n contradicts n ≠ 0
            h = ctx.intro()
            bad = ctx.trans(ctx.symm(_spec(ctx, mul_zero, m0)), h)  # 0 = n
            _absurd(ctx, ctx.mp(hn, ctx.symm(bad)))
        with ctx.focus():  # m ≤ m · S(i) = n
            i0 = ctx.intro()
            ctx.intro()
            h = ctx.intro()
            ctx.exact(ctx.subst(h, _spec(ctx, le_mul_succ, m0, i0)))
    ctx.exact(ctx.mp(ctx.spec(cases, k), e))


# --- division with remainder ----------------------------------------------------------


@divisibility.theorem
def exists_div_mod() -> Prop:
    return ForAll(
        [n, d],
        Ne(d, zero) >> Exists(q, Exists(r, Eq(add(mul(d, q), r), n) & lt(r, d))),
    )


@divisibility.proof(exists_div_mod)
def _prove_exists_div_mod(ctx: ProofContext) -> None:
    ctx.induction()  # on n, with d still universal
    with ctx.focus():  # 0 = d · 0 + 0
        d0 = ctx.intro()
        hd = ctx.intro()
        ctx.exists(zero)
        ctx.exists(zero)
        ctx.split()
        with ctx.focus():
            ctx.rewrite(_spec(ctx, add_zero, mul(d0, zero)))
            ctx.exact(_spec(ctx, mul_zero, d0))
        with ctx.focus():
            ctx.exact(ctx.mp(_spec(ctx, pos_of_ne_zero, d0), hd))
    with ctx.focus():  # from x = d · q + r with r < d: S(r) < d, or S(r) = d
        ctx.intro()
        ih = ctx.intro()
        d0 = ctx.intro()
        hd = ctx.intro()
        q0, rest = ctx.obtain(ctx.mp(ctx.spec(ih, d0), hd))
        r0, both = ctx.obtain(rest)
        eq, bound = ctx.and_left(both), ctx.and_right(both)  # d · q + r = x, S(r) ≤ d
        dq = mul(d0, q0)
        step = ctx.trans(_spec(ctx, add_succ, dq, r0), ctx.congr(eq, (z, succ(z))))
        # step: d · q + S(r) = S(x)
        strict, same = ctx.cases(ctx.mp(_spec(ctx, le_lt_or_eq, succ(r0), d0), bound))
        with ctx.focus():  # S(x) = d · q + S(r)
            ctx.exists(q0)
            ctx.exists(succ(r0))
            ctx.split()
            with ctx.focus():
                ctx.exact(step)
            with ctx.focus():
                ctx.exact(strict)
        with ctx.focus():  # S(x) = d · S(q) + 0
            ctx.exists(succ(q0))
            ctx.exists(zero)
            ctx.split()
            with ctx.focus():
                ctx.rewrite(_spec(ctx, add_zero, mul(d0, succ(q0))))
                ctx.rewrite(_spec(ctx, mul_succ, d0, q0))  # d · q + d = S(x)
                widened = ctx.congr(ctx.symm(same), (z, add(dq, z)))  # d · q + d = d · q + S(r)
                ctx.exact(ctx.trans(widened, step))
            with ctx.focus():
                ctx.exact(ctx.mp(_spec(ctx, pos_of_ne_zero, d0), hd))


@divisibility.theorem
def quot_le_of_mul_add_eq() -> Prop:
    return ForAll(
        [d, q1, r1, q2, r2],
        lt(r2, d) >> (Eq(add(mul(d, q1), r1), add(mul(d, q2), r2)) >> le(q1, q2)),
    )


@divisibility.proof(quot_le_of_mul_add_eq)
def _prove_quot_le_of_mul_add_eq(ctx: ProofContext) -> None:
    d0, a1, b1, a2, b2 = (ctx.intro() for _ in range(5))  # d, q1, r1, q2, r2
    hr, h = ctx.intro(), ctx.intro()
    below, above = ctx.cases(_spec(ctx, lt_or_ge, a2, a1))
    with ctx.focus():  # q2 < q1 forces d ≤ r2, against r2 < d
        j, e = ctx.obtain(below)  # S(q2) + j = q1
        q1_eq = ctx.trans(
            ctx.symm(e),
            ctx.trans(_spec(ctx, succ_add, a2, j), ctx.symm(_spec(ctx, add_succ, a2, j))),
        )  # q1 = q2 + S(j)
        dq2, dj = mul(d0, a2), mul(d0, succ(j))
        dq1 = ctx.trans(
            ctx.congr(q1_eq, (z, mul(d0, z))), _spec(ctx, mul_add, d0, a2, succ(j))
        )  # d · q1 = d · q2 + d · S(j)
        moved = ctx.trans(ctx.symm(ctx.congr(dq1, (z, add(z, b1)))), h)
        regrouped = ctx.trans(ctx.symm(_spec(ctx, add_assoc, dq2, dj, b1)), moved)
        rest = ctx.mp(_spec(ctx, add_left_cancel, dq2, add(dj, b1), b2), regrouped)
        # rest: d · S(j) + r1 = r2
        reach = ctx.have(le(d0, b2))
        with ctx.focus():  # d + (d · j + r1) = r2
            ctx.exists(add(mul(d0, j), b1))
            ctx.rewrite(_spec(ctx, add_assoc, d0, mul(d0, j), b1), reverse=True)
            ctx.rewrite(_spec(ctx, add_comm, d0, mul(d0, j)))
            ctx.rewrite(_spec(ctx, mul_succ, d0, j), reverse=True)
            ctx.exact(rest)
        loop = ctx.mp(ctx.mp(_spec(ctx, le_trans, succ(b2), d0, b2), hr), reach)  # r2 < r2
        _absurd(ctx, ctx.mp(_spec(ctx, lt_irrefl, b2), loop))
    with ctx.focus():
        ctx.exact(above)


@divisibility.theorem
def div_mod_unique() -> Prop:
    return ForAll(
        [d, q1, r1, q2, r2],
        lt(r1, d)
        >> (
            lt(r2, d) >> (Eq(add(mul(d, q1), r1), add(mul(d, q2), r2)) >> (Eq(q1, q2) & Eq(r1, r2)))
        ),
    )


@divisibility.proof(div_mod_unique)
def _prove_div_mod_unique(ctx: ProofContext) -> None:
    d0, a1, b1, a2, b2 = (ctx.intro() for _ in range(5))  # d, q1, r1, q2, r2
    hr1, hr2, h = ctx.intro(), ctx.intro(), ctx.intro()
    up = ctx.mp(ctx.mp(_spec(ctx, quot_le_of_mul_add_eq, d0, a1, b1, a2, b2), hr2), h)
    down = ctx.mp(ctx.mp(_spec(ctx, quot_le_of_mul_add_eq, d0, a2, b2, a1, b1), hr1), ctx.symm(h))
    quotients = ctx.mp(ctx.mp(_spec(ctx, le_antisymm, a1, a2), up), down)  # q1 = q2
    aligned = ctx.subst(quotients, h)  # d · q2 + r1 = d · q2 + r2
    remainders = ctx.mp(_spec(ctx, add_left_cancel, mul(d0, a2), b1, b2), aligned)
    ctx.exact(ctx.and_intro(quotients, remainders))


# --- LaTeX display (tooling-spec §5.3) --------------------------------------------------

typeset(dvd, r"#1 \mid #2", args=(Nat, Nat))
