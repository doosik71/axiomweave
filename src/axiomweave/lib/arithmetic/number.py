"""The standard theory `arith.number`: Bézout, Gauss's lemma and the lcm (language-spec §14.15).

Bézout's identity needs subtraction over the integers. Over the naturals it is
stated with the two signs as a disjunction:
∃x y. a·x = b·y + gcd(a, b) ∨ b·y = a·x + gcd(a, b). It is proved by strong
induction on b along Euclid's step `gcd_rec`; each step swaps the two forms.
"""

from axiomweave import Eq, Exists, ForAll, Ne, Prop, Term, Theory, Var
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.language.ring import prove_equal
from axiomweave.lib.arithmetic.congruence import congruence, div_add_mod_any
from axiomweave.lib.arithmetic.divisibility import (
    dvd,
    dvd_add_right,
    dvd_mul_left,
    dvd_mul_of_dvd,
    dvd_mul_right,
    dvd_zero,
    eq_zero_of_zero_dvd,
    mul_left_cancel,
)
from axiomweave.lib.arithmetic.gcd import (
    coprime,
    gcd,
    gcd_comm,
    gcd_dvd_left,
    gcd_dvd_right,
    gcd_eq_zero,
    gcd_mul_right,
    gcd_rec,
    gcd_self,
    gcd_theory,
    gcd_zero_right,
)
from axiomweave.lib.arithmetic.modular import (
    div,
    div_add_mod,
    divr_zero,
    eq_zero_or_pos,
    mod,
    mod_eq_zero_of_dvd,
    mod_lt,
)
from axiomweave.lib.arithmetic.order import not_succ_le_zero
from axiomweave.lib.arithmetic.peano import (
    Nat,
    add,
    mul,
    mul_comm,
    numeral,
    zero,
)
from axiomweave.lib.arithmetic.prime import strong_induction

number = Theory("arith.number", imports=[gcd_theory, congruence])

one = numeral(1)
a, b, c, g, m, n, x, y, z = (
    Var(name, Nat) for name in ("a", "b", "c", "g", "m", "n", "x", "y", "z")
)
P = Prop.symbol("P", Nat)

lcm = number.define("lcm", [Nat, Nat], Nat, lambda a, b: div(mul(a, b), gcd(a, b)))


def _spec(ctx: ProofContext, decl: object, *terms: Term) -> Fact:
    return ctx.spec(ctx.thm(decl), *terms)


def _chain(ctx: ProofContext, *facts: Fact) -> Fact:
    result = facts[0]
    for fact in facts[1:]:
        result = ctx.trans(result, fact)
    return result


def _nonzero(ctx: ProofContext, t: Term, positive: Fact) -> Fact:
    differ = ctx.have(Ne(t, zero))
    with ctx.focus():
        h = ctx.intro()
        ctx.exact(ctx.mp(_spec(ctx, not_succ_le_zero, zero), ctx.subst(h, positive)))
    return differ


def _bezout(a: Term, b: Term) -> Prop:
    return Exists(
        x,
        Exists(
            y,
            Eq(mul(a, x), add(mul(b, y), gcd(a, b))) | Eq(mul(b, y), add(mul(a, x), gcd(a, b))),
        ),
    )


# --- division by a divisor ----------------------------------------------------------------------


@number.theorem
def div_zero_left() -> Prop:
    return ForAll(b, Eq(div(zero, b), zero))


@number.proof(div_zero_left)
def _prove_div_zero_left(ctx: ProofContext) -> None:
    b0 = ctx.intro()
    ctx.rewrite(_spec(ctx, div, zero, b0))
    ctx.exact(_spec(ctx, divr_zero, b0))


@number.theorem
def mul_div_of_dvd() -> Prop:
    return ForAll([g, a], dvd(g, a) >> Eq(mul(g, div(a, g)), a))


@number.proof(mul_div_of_dvd)
def _prove_mul_div_of_dvd(ctx: ProofContext) -> None:
    g0, a0 = ctx.intro(), ctx.intro()
    remainder = ctx.mp(_spec(ctx, mod_eq_zero_of_dvd, a0, g0), ctx.intro())  # mod(a, g) = 0
    total = ctx.subst(remainder, _spec(ctx, div_add_mod_any, a0, g0))  # g·div + 0 = a
    drop = prove_equal(ctx, mul(g0, div(a0, g0)), add(mul(g0, div(a0, g0)), zero))
    ctx.exact(ctx.trans(drop, total))


@number.theorem
def dvd_of_mul_dvd_mul_left() -> Prop:
    return ForAll([g, a, b], Ne(g, zero) >> (dvd(mul(g, a), mul(g, b)) >> dvd(a, b)))


@number.proof(dvd_of_mul_dvd_mul_left)
def _prove_dvd_of_mul_dvd_mul_left(ctx: ProofContext) -> None:
    g0, a0, b0 = ctx.intro(), ctx.intro(), ctx.intro()
    nonzero = ctx.intro()
    k0, hk = ctx.obtain(ctx.intro())  # (g·a)·k = g·b
    regroup = prove_equal(ctx, mul(g0, mul(a0, k0)), mul(mul(g0, a0), k0))
    cancel = _spec(ctx, mul_left_cancel, g0, mul(a0, k0), b0)
    ctx.exists(k0)
    ctx.exact(ctx.mp(ctx.mp(cancel, nonzero), ctx.trans(regroup, hk)))


# --- Bézout and Gauss ------------------------------------------------------------------------------


@number.theorem
def bezout() -> Prop:
    """∃x y. a·x = b·y + gcd(a, b) ∨ b·y = a·x + gcd(a, b)."""
    return ForAll([b, a], _bezout(a, b))


@number.proof(bezout)
def _prove_bezout(ctx: ProofContext) -> None:
    ctx.apply(ctx.thm(strong_induction, {P: ((z,), ForAll(a, _bezout(a, z)))}))
    b0 = ctx.intro()
    ih = ctx.intro()  # ∀m. m < b → ∀a. bezout(a, m)
    a0 = ctx.intro()
    at_zero, positive = ctx.cases(_spec(ctx, eq_zero_or_pos, b0))
    with ctx.focus():  # b = 0: a·1 = 0·0 + gcd(a, 0)
        ctx.rewrite(at_zero)
        ctx.exists(one)
        ctx.exists(zero)
        ctx.left()
        ctx.rewrite(_spec(ctx, gcd_zero_right, a0))
        left, right = ctx.goals[0].target.sides
        ctx.exact(prove_equal(ctx, left, right))
    with ctx.focus():  # b > 0: use the pair (b, a mod b)
        nonzero = _nonzero(ctx, b0, positive)
        q0, r0 = div(a0, b0), mod(a0, b0)
        g0 = gcd(a0, b0)
        below = ctx.mp(_spec(ctx, mod_lt, a0, b0), nonzero)  # r < b
        inner = ctx.spec(ctx.mp(ctx.spec(ih, r0), below), b0)  # bezout(b, r)
        same_gcd = ctx.symm(ctx.mp(_spec(ctx, gcd_rec, a0, b0), nonzero))  # gcd(b, r) = g
        x1, hx = ctx.obtain(inner)
        y1, hy = ctx.obtain(hx)
        hy = ctx.subst(same_gcd, hy)
        total = ctx.mp(_spec(ctx, div_add_mod, a0, b0), nonzero)  # b·q + r = a
        bq = mul(b0, q0)
        ctx.exists(y1)
        ctx.exists(add(mul(q0, y1), x1))
        first, second = ctx.cases(hy)
        with ctx.focus():  # b·x = r·y + g, so b·(q·y + x) = a·y + g
            ctx.right()
            ctx.exact(
                _chain(
                    ctx,
                    prove_equal(ctx, mul(b0, add(mul(q0, y1), x1)), add(mul(bq, y1), mul(b0, x1))),
                    ctx.congr(first, (z, add(mul(bq, y1), z))),
                    prove_equal(
                        ctx,
                        add(mul(bq, y1), add(mul(r0, y1), g0)),
                        add(mul(add(bq, r0), y1), g0),
                    ),
                    ctx.congr(total, (z, add(mul(z, y1), g0))),
                )
            )
        with ctx.focus():  # r·y = b·x + g, so a·y = b·(q·y + x) + g
            ctx.left()
            ctx.exact(
                _chain(
                    ctx,
                    ctx.symm(ctx.congr(total, (z, mul(z, y1)))),
                    prove_equal(ctx, mul(add(bq, r0), y1), add(mul(bq, y1), mul(r0, y1))),
                    ctx.congr(second, (z, add(mul(bq, y1), z))),
                    prove_equal(
                        ctx,
                        add(mul(bq, y1), add(mul(b0, x1), g0)),
                        add(mul(b0, add(mul(q0, y1), x1)), g0),
                    ),
                )
            )


@number.theorem
def gauss_lemma() -> Prop:
    """coprime(a, b) → a ∣ b·c → a ∣ c."""
    return ForAll([a, b, c], coprime(a, b) >> (dvd(a, mul(b, c)) >> dvd(a, c)))


@number.proof(gauss_lemma)
def _prove_gauss_lemma(ctx: ProofContext) -> None:
    a0, b0, c0 = ctx.intro(), ctx.intro(), ctx.intro()
    unit = ctx.intro()  # gcd(a, b) = 1
    divides = ctx.intro()  # a ∣ b·c
    x1, hx = ctx.obtain(_spec(ctx, bezout, b0, a0))
    y1, hy = ctx.obtain(hx)
    hy = ctx.subst(unit, hy)
    bc = mul(b0, c0)
    a_bcy = ctx.mp(_spec(ctx, dvd_mul_of_dvd, a0, bc, y1), divides)  # a ∣ (b·c)·y
    a_axc = _spec(ctx, dvd_mul_right, a0, mul(x1, c0))  # a ∣ a·(x·c)
    first, second = ctx.cases(hy)
    with ctx.focus():  # a·x = b·y + 1: a·(x·c) = (b·c)·y + c
        scaled = _chain(
            ctx,
            prove_equal(ctx, mul(a0, mul(x1, c0)), mul(mul(a0, x1), c0)),
            ctx.congr(first, (z, mul(z, c0))),
            prove_equal(ctx, mul(add(mul(b0, y1), one), c0), add(mul(bc, y1), c0)),
        )
        whole = ctx.subst(scaled, a_axc)  # a ∣ (b·c)·y + c
        rule = _spec(ctx, dvd_add_right, a0, mul(bc, y1), c0)
        ctx.exact(ctx.mp(ctx.mp(rule, a_bcy), whole))
    with ctx.focus():  # b·y = a·x + 1: (b·c)·y = a·(x·c) + c
        scaled = _chain(
            ctx,
            prove_equal(ctx, mul(bc, y1), mul(mul(b0, y1), c0)),
            ctx.congr(second, (z, mul(z, c0))),
            prove_equal(ctx, mul(add(mul(a0, x1), one), c0), add(mul(a0, mul(x1, c0)), c0)),
        )
        whole = ctx.subst(scaled, a_bcy)  # a ∣ a·(x·c) + c
        rule = _spec(ctx, dvd_add_right, a0, mul(a0, mul(x1, c0)), c0)
        ctx.exact(ctx.mp(ctx.mp(rule, a_axc), whole))


@number.theorem
def coprime_div_gcd() -> Prop:
    """gcd(a, b) ≠ 0 → coprime(a / gcd(a, b), b / gcd(a, b))."""
    return ForAll([a, b], Ne(gcd(a, b), zero) >> coprime(div(a, gcd(a, b)), div(b, gcd(a, b))))


@number.proof(coprime_div_gcd)
def _prove_coprime_div_gcd(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    nonzero = ctx.intro()
    g0 = gcd(a0, b0)
    a1, b1 = div(a0, g0), div(b0, g0)
    back_a = ctx.mp(_spec(ctx, mul_div_of_dvd, g0, a0), _spec(ctx, gcd_dvd_left, a0, b0))
    back_b = ctx.mp(_spec(ctx, mul_div_of_dvd, g0, b0), _spec(ctx, gcd_dvd_right, a0, b0))
    # gcd(a1·g, b1·g) = gcd(a1, b1)·g, and a1·g = a, b1·g = b
    scaled = _spec(ctx, gcd_mul_right, a1, b1, g0)
    swap_a = ctx.trans(_spec(ctx, mul_comm, a1, g0), back_a)  # a1·g = a
    swap_b = ctx.trans(_spec(ctx, mul_comm, b1, g0), back_b)
    scaled = ctx.subst(swap_a, scaled)
    scaled = ctx.subst(swap_b, scaled)  # g = gcd(a1, b1)·g
    as_products = _chain(
        ctx,
        prove_equal(ctx, mul(g0, gcd(a1, b1)), mul(gcd(a1, b1), g0)),
        ctx.symm(scaled),
        prove_equal(ctx, g0, mul(g0, one)),
    )  # g·gcd(a1, b1) = g·1
    ctx.exact(
        ctx.mp(ctx.mp(_spec(ctx, mul_left_cancel, g0, gcd(a1, b1), one), nonzero), as_products)
    )


# --- the least common multiple ------------------------------------------------------------------


@number.theorem
def gcd_mul_lcm() -> Prop:
    return ForAll([a, b], Eq(mul(gcd(a, b), lcm(a, b)), mul(a, b)))


@number.proof(gcd_mul_lcm)
def _prove_gcd_mul_lcm(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    g0 = gcd(a0, b0)
    ctx.rewrite(_spec(ctx, lcm, a0, b0))
    g_ab = ctx.mp(_spec(ctx, dvd_mul_of_dvd, g0, a0, b0), _spec(ctx, gcd_dvd_left, a0, b0))
    ctx.exact(ctx.mp(_spec(ctx, mul_div_of_dvd, g0, mul(a0, b0)), g_ab))


@number.theorem
def lcm_eq() -> Prop:
    """gcd(a, b) ≠ 0 → lcm(a, b) = a·(b / gcd(a, b))."""
    return ForAll([a, b], Ne(gcd(a, b), zero) >> Eq(lcm(a, b), mul(a, div(b, gcd(a, b)))))


@number.proof(lcm_eq)
def _prove_lcm_eq(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    nonzero = ctx.intro()
    g0 = gcd(a0, b0)
    back_b = ctx.mp(_spec(ctx, mul_div_of_dvd, g0, b0), _spec(ctx, gcd_dvd_right, a0, b0))
    other = _chain(  # g·(a·(b/g)) = a·(g·(b/g)) = a·b
        ctx,
        prove_equal(ctx, mul(g0, mul(a0, div(b0, g0))), mul(a0, mul(g0, div(b0, g0)))),
        ctx.congr(back_b, (z, mul(a0, z))),
    )
    both = ctx.trans(_spec(ctx, gcd_mul_lcm, a0, b0), ctx.symm(other))
    cancel = _spec(ctx, mul_left_cancel, g0, lcm(a0, b0), mul(a0, div(b0, g0)))
    ctx.exact(ctx.mp(ctx.mp(cancel, nonzero), both))


def _both_zero(ctx: ProofContext, a0: Term, b0: Term, at_zero: Fact) -> tuple[Fact, Fact]:
    both = ctx.mp(_spec(ctx, gcd_eq_zero, a0, b0), at_zero)
    return ctx.and_left(both), ctx.and_right(both)


@number.theorem
def lcm_comm() -> Prop:
    return ForAll([a, b], Eq(lcm(a, b), lcm(b, a)))


@number.proof(lcm_comm)
def _prove_lcm_comm(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    ctx.rewrite(_spec(ctx, lcm, a0, b0))
    ctx.rewrite(_spec(ctx, lcm, b0, a0))
    ctx.rewrite(_spec(ctx, gcd_comm, a0, b0))
    ctx.rewrite(_spec(ctx, mul_comm, a0, b0))
    ctx.rfl()


@number.theorem
def dvd_lcm_left() -> Prop:
    return ForAll([a, b], dvd(a, lcm(a, b)))


@number.proof(dvd_lcm_left)
def _prove_dvd_lcm_left(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    g0 = gcd(a0, b0)
    at_zero, positive = ctx.cases(_spec(ctx, eq_zero_or_pos, g0))
    with ctx.focus():  # a = b = 0: lcm(0, 0) = 0 / 0 = 0
        a_zero, _ = _both_zero(ctx, a0, b0, at_zero)
        ctx.rewrite(_spec(ctx, lcm, a0, b0))
        ctx.rewrite(at_zero)
        ctx.rewrite(a_zero)
        ctx.rewrite(prove_equal(ctx, mul(zero, b0), zero))
        ctx.rewrite(_spec(ctx, div_zero_left, zero))
        ctx.exact(_spec(ctx, dvd_zero, zero))
    with ctx.focus():
        nonzero = _nonzero(ctx, g0, positive)
        ctx.rewrite(ctx.mp(_spec(ctx, lcm_eq, a0, b0), nonzero))
        ctx.exact(_spec(ctx, dvd_mul_right, a0, div(b0, g0)))


@number.theorem
def dvd_lcm_right() -> Prop:
    return ForAll([a, b], dvd(b, lcm(a, b)))


@number.proof(dvd_lcm_right)
def _prove_dvd_lcm_right(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    ctx.rewrite(_spec(ctx, lcm_comm, a0, b0))
    ctx.exact(_spec(ctx, dvd_lcm_left, b0, a0))


@number.theorem
def lcm_dvd() -> Prop:
    """a ∣ m → b ∣ m → lcm(a, b) ∣ m."""
    return ForAll([a, b, m], dvd(a, m) >> (dvd(b, m) >> dvd(lcm(a, b), m)))


@number.proof(lcm_dvd)
def _prove_lcm_dvd(ctx: ProofContext) -> None:
    a0, b0, m0 = ctx.intro(), ctx.intro(), ctx.intro()
    a_m, b_m = ctx.intro(), ctx.intro()
    g0 = gcd(a0, b0)
    at_zero, positive = ctx.cases(_spec(ctx, eq_zero_or_pos, g0))
    with ctx.focus():  # a = 0, so m = 0
        a_zero, _ = _both_zero(ctx, a0, b0, at_zero)
        m_zero = ctx.mp(_spec(ctx, eq_zero_of_zero_dvd, m0), ctx.subst(a_zero, a_m))
        ctx.rewrite(m_zero)
        ctx.exact(_spec(ctx, dvd_zero, lcm(a0, b0)))
    with ctx.focus():
        nonzero = _nonzero(ctx, g0, positive)
        a1, b1 = div(a0, g0), div(b0, g0)
        back_a = ctx.mp(_spec(ctx, mul_div_of_dvd, g0, a0), _spec(ctx, gcd_dvd_left, a0, b0))
        back_b = ctx.mp(_spec(ctx, mul_div_of_dvd, g0, b0), _spec(ctx, gcd_dvd_right, a0, b0))
        s0, hs = ctx.obtain(a_m)  # a·s = m
        # b ∣ a·s, i.e. g·b1 ∣ g·(a1·s), so b1 ∣ a1·s and then b1 ∣ s (coprime)
        b_as = ctx.subst(ctx.symm(hs), b_m)  # b ∣ a·s
        regroup = ctx.symm(
            _chain(
                ctx,
                prove_equal(ctx, mul(g0, mul(a1, s0)), mul(mul(g0, a1), s0)),
                ctx.congr(back_a, (z, mul(z, s0))),
            )
        )  # a·s = g·(a1·s)
        b_g = ctx.subst(regroup, b_as)
        where = (z, dvd(z, mul(g0, mul(a1, s0))))  # only the left b, not the one in gcd(a, b)
        b_g = ctx.subst(ctx.symm(back_b), b_g, where)  # g·b1 ∣ g·(a1·s)
        cancel = _spec(ctx, dvd_of_mul_dvd_mul_left, g0, b1, mul(a1, s0))
        b1_a1s = ctx.mp(ctx.mp(cancel, nonzero), b_g)
        unit = ctx.mp(_spec(ctx, coprime_div_gcd, a0, b0), nonzero)  # gcd(a1, b1) = 1
        unit = ctx.trans(_spec(ctx, gcd_comm, b1, a1), unit)  # gcd(b1, a1) = 1
        b1_s = ctx.mp(ctx.mp(_spec(ctx, gauss_lemma, b1, a1, s0), unit), b1_a1s)
        t0, ht = ctx.obtain(b1_s)  # b1·t = s
        ctx.rewrite(ctx.mp(_spec(ctx, lcm_eq, a0, b0), nonzero))  # lcm = a·b1
        ctx.exists(t0)
        ctx.exact(
            _chain(
                ctx,
                prove_equal(ctx, mul(mul(a0, b1), t0), mul(a0, mul(b1, t0))),
                ctx.congr(ht, (z, mul(a0, z))),
                hs,
            )
        )


@number.theorem
def lcm_self() -> Prop:
    return ForAll(a, Eq(lcm(a, a), a))


@number.proof(lcm_self)
def _prove_lcm_self(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    ctx.rewrite(_spec(ctx, lcm, a0, a0))
    ctx.rewrite(_spec(ctx, gcd_self, a0))
    a_aa = _spec(ctx, dvd_mul_left, a0, a0)  # a ∣ a·a
    back = ctx.mp(_spec(ctx, mul_div_of_dvd, a0, mul(a0, a0)), a_aa)  # a·((a·a)/a) = a·a
    at_zero, positive = ctx.cases(_spec(ctx, eq_zero_or_pos, a0))
    with ctx.focus():
        ctx.rewrite(at_zero)
        ctx.rewrite(prove_equal(ctx, mul(zero, zero), zero))
        ctx.exact(_spec(ctx, div_zero_left, zero))
    with ctx.focus():
        nonzero = _nonzero(ctx, a0, positive)
        same = ctx.trans(back, prove_equal(ctx, mul(a0, a0), mul(a0, a0)))
        cancel = _spec(ctx, mul_left_cancel, a0, div(mul(a0, a0), a0), a0)
        ctx.exact(ctx.mp(ctx.mp(cancel, nonzero), same))


@number.theorem
def coprime_mul_dvd() -> Prop:
    """coprime(a, b) → a ∣ n → b ∣ n → a·b ∣ n."""
    return ForAll([a, b, n], coprime(a, b) >> (dvd(a, n) >> (dvd(b, n) >> dvd(mul(a, b), n))))


@number.proof(coprime_mul_dvd)
def _prove_coprime_mul_dvd(ctx: ProofContext) -> None:
    a0, b0, _ = ctx.intro(), ctx.intro(), ctx.intro()
    unit = ctx.intro()
    a_n, b_n = ctx.intro(), ctx.intro()
    s0, hs = ctx.obtain(a_n)  # a·s = n
    b_as = ctx.subst(ctx.symm(hs), b_n)  # b ∣ a·s
    unit_ba = ctx.trans(_spec(ctx, gcd_comm, b0, a0), unit)
    b_s = ctx.mp(ctx.mp(_spec(ctx, gauss_lemma, b0, a0, s0), unit_ba), b_as)
    t0, ht = ctx.obtain(b_s)  # b·t = s
    ctx.exists(t0)
    ctx.exact(
        _chain(
            ctx,
            prove_equal(ctx, mul(mul(a0, b0), t0), mul(a0, mul(b0, t0))),
            ctx.congr(ht, (z, mul(a0, z))),
            hs,
        )
    )
