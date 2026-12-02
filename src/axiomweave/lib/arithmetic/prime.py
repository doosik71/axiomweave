"""Strong induction, greatest common divisors and primes (language-spec §14.8).

`is_gcd(g, a, b)` and `prime(p)` are abbreviations outside the kernel, like
`le` and `dvd`. The gcd is a relation with an existence theorem (Euclid's
algorithm by strong induction), not a function symbol, so no constants or
axioms are added and every theorem depends only on the standard `arith` axioms.
Euclid's lemma is proved by scaling a gcd (`is_gcd_mul_right`) instead of
Bézout's identity, which needs subtraction or integers. Infinitely many primes
follow from a common multiple of 1..n (in place of n!) plus one.
"""

from collections.abc import Callable

from axiomweave import Eq, Exists, ForAll, Ne, Prop, Term, Theory, Var
from axiomweave.core.expressions import _fresh_name
from axiomweave.errors import AxwTypeError
from axiomweave.language.notation import typeset
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.arithmetic.divisibility import (
    div_mod_unique,
    divisibility,
    dvd,
    dvd_add,
    dvd_add_right,
    dvd_antisymm,
    dvd_mul_left,
    dvd_mul_of_dvd,
    dvd_mul_right,
    dvd_refl,
    dvd_trans,
    dvd_zero,
    eq_zero_of_zero_dvd,
    exists_div_mod,
    le_of_dvd,
    mul_eq_zero,
    pos_of_ne_zero,
)
from axiomweave.lib.arithmetic.order import (
    le,
    le_antisymm,
    le_lt_or_eq,
    le_of_lt,
    le_of_succ_le_succ,
    le_refl,
    le_succ_of_le,
    le_trans,
    le_zero,
    lt,
    lt_irrefl,
    lt_or_ge,
    lt_succ,
    not_lt_zero,
    not_succ_le_zero,
    succ_le_succ,
)
from axiomweave.lib.arithmetic.peano import (
    Nat,
    add,
    add_mul,
    add_succ,
    add_zero,
    mul,
    mul_right_comm,
    numeral,
    one_mul,
    succ,
    succ_ne_zero,
    zero,
    zero_mul,
)

one, two = numeral(1), numeral(2)


def _fresh(base: str, *terms: Term) -> Term:
    for t in terms:
        if not isinstance(t, Term) or t.sort != Nat:
            raise AxwTypeError(f"expected terms of sort Nat, got {t!r}")
    taken = {name for t in terms for name, _ in t.free_vars()}
    return Var(base if base not in taken else _fresh_name(base, taken), Nat)


def is_gcd(g: Term, a: Term, b: Term) -> Prop:
    """g is a gcd of a and b: g ∣ a ∧ g ∣ b ∧ ∀d. d ∣ a → d ∣ b → d ∣ g."""
    d = _fresh("d", g, a, b)
    return dvd(g, a) & (dvd(g, b) & ForAll(d, dvd(d, a) >> (dvd(d, b) >> dvd(d, g))))


def prime(p: Term) -> Prop:
    """p is prime: 2 ≤ p ∧ ∀m. m ∣ p → m = 1 ∨ m = p."""
    m = _fresh("m", p)
    return le(two, p) & ForAll(m, dvd(m, p) >> (Eq(m, one) | Eq(m, p)))


prime_theory = Theory("arith.prime", imports=[divisibility])

a, b, g, h, k, m, n, p = (Var(name, Nat) for name in ("a", "b", "g", "h", "k", "m", "n", "p"))
q, r, x, y = (Var(name, Nat) for name in ("q", "r", "x", "y"))
hole = Var("z", Nat)
P = Prop.symbol("P", Nat)


def _spec(ctx: ProofContext, decl: object, *terms: Term) -> Fact:
    return ctx.spec(ctx.thm(decl), *terms)


def _absurd(ctx: ProofContext, bottom: Fact) -> None:
    ctx.exact(ctx.absurd(bottom, ctx.goals[0].target))


def _parts(fact: Fact, ctx: ProofContext) -> tuple[Fact, Fact, Fact]:
    """The three conjuncts of is_gcd(g, a, b)."""
    rest = ctx.and_right(fact)
    return ctx.and_left(fact), ctx.and_left(rest), ctx.and_right(rest)


def _divide(ctx: ProofContext, n0: Term, x0: Term) -> tuple[Term, Term, Fact, Fact]:
    """Divide n0 by S(x0): (q, r, S(x0) · q + r = n0, r < S(x0))."""
    nonzero = _spec(ctx, succ_ne_zero, x0)
    q0, rest = ctx.obtain(ctx.mp(_spec(ctx, exists_div_mod, n0, succ(x0)), nonzero))
    r0, both = ctx.obtain(rest)
    return q0, r0, ctx.and_left(both), ctx.and_right(both)


# --- strong induction and decidability ------------------------------------------------


@prime_theory.theorem
def strong_induction() -> Prop:
    return ForAll(n, ForAll(m, lt(m, n) >> P(m)) >> P(n)) >> ForAll(n, P(n))


@prime_theory.proof(strong_induction)
def _prove_strong_induction(ctx: ProofContext) -> None:
    step = ctx.intro()  # ∀n. (∀m. m < n → P(m)) → P(n)
    below = ctx.have(ForAll(x, ForAll(y, lt(y, x) >> P(y))))
    with ctx.focus():  # every m below x has P, by induction on x
        ctx.induction()
        with ctx.focus():
            y0 = ctx.intro()
            _absurd(ctx, ctx.mp(_spec(ctx, not_lt_zero, y0), ctx.intro()))
        with ctx.focus():
            x0 = ctx.intro()
            ih = ctx.intro()
            y0 = ctx.intro()
            hy = ctx.intro()  # S(y) ≤ S(x)
            weak = ctx.mp(_spec(ctx, le_of_succ_le_succ, y0, x0), hy)
            strict, same = ctx.cases(ctx.mp(_spec(ctx, le_lt_or_eq, y0, x0), weak))
            with ctx.focus():
                ctx.exact(ctx.mp(ctx.spec(ih, y0), strict))
            with ctx.focus():
                ctx.rewrite(same)
                ctx.exact(ctx.mp(ctx.spec(step, x0), ih))
    n0 = ctx.intro()
    ctx.exact(ctx.mp(ctx.spec(below, succ(n0), n0), _spec(ctx, lt_succ, n0)))


@prime_theory.theorem
def dvd_or_not_dvd() -> Prop:
    return ForAll([m, n], dvd(m, n) | ~dvd(m, n))


@prime_theory.proof(dvd_or_not_dvd)
def _prove_dvd_or_not_dvd(ctx: ProofContext) -> None:
    ctx.induction()  # on m, as a case split
    with ctx.focus():  # 0 ∣ n exactly when n = 0
        ctx.induction()
        with ctx.focus():
            ctx.left()
            ctx.exact(_spec(ctx, dvd_zero, zero))
        with ctx.focus():
            y0 = ctx.intro()
            ctx.intro()
            ctx.right()
            h0 = ctx.intro()
            n_zero = ctx.mp(_spec(ctx, eq_zero_of_zero_dvd, succ(y0)), h0)
            _absurd(ctx, ctx.mp(_spec(ctx, succ_ne_zero, y0), n_zero))
    with ctx.focus():  # m = S(x): look at the remainder of n / m
        x0 = ctx.intro()
        ctx.intro()
        n0 = ctx.intro()
        d0 = succ(x0)
        q0, r0, eq, bound = _divide(ctx, n0, x0)
        i = Var("i", Nat)
        by_rest = ctx.have(
            ForAll(i, Eq(add(mul(d0, q0), i), n0) >> (lt(i, d0) >> (dvd(d0, n0) | ~dvd(d0, n0))))
        )
        with ctx.focus():
            ctx.induction()  # on the remainder, as a case split
            with ctx.focus():  # remainder 0: m · q = n
                e0 = ctx.intro()
                ctx.intro()
                ctx.left()
                ctx.exists(q0)
                ctx.exact(ctx.trans(ctx.symm(_spec(ctx, add_zero, mul(d0, q0))), e0))
            with ctx.focus():  # remainder S(i): m · k = n would make it 0
                i0 = ctx.intro()
                ctx.intro()
                e1, b1 = ctx.intro(), ctx.intro()
                ctx.right()
                k0, ek = ctx.obtain(ctx.intro())  # m · k = n
                tail = ctx.trans(ctx.symm(ek), ctx.symm(_spec(ctx, add_zero, mul(d0, k0))))
                same = ctx.trans(e1, tail)  # m · q + S(i) = m · k + 0
                positive = ctx.mp(_spec(ctx, pos_of_ne_zero, d0), _spec(ctx, succ_ne_zero, x0))
                law = _spec(ctx, div_mod_unique, d0, q0, succ(i0), k0, zero)
                both = ctx.mp(ctx.mp(ctx.mp(law, b1), positive), same)
                _absurd(ctx, ctx.mp(_spec(ctx, succ_ne_zero, i0), ctx.and_right(both)))
        ctx.exact(ctx.mp(ctx.mp(ctx.spec(by_rest, r0), eq), bound))


@prime_theory.theorem
def lt_two_cases() -> Prop:
    return ForAll(m, lt(m, two) >> (Eq(m, zero) | Eq(m, one)))


@prime_theory.proof(lt_two_cases)
def _prove_lt_two_cases(ctx: ProofContext) -> None:
    m0 = ctx.intro()
    h0 = ctx.intro()  # S(m) ≤ 2
    weak = ctx.mp(_spec(ctx, le_of_succ_le_succ, m0, one), h0)  # m ≤ 1
    strict, same = ctx.cases(ctx.mp(_spec(ctx, le_lt_or_eq, m0, one), weak))
    with ctx.focus():  # S(m) ≤ 1 gives m ≤ 0
        ctx.left()
        at_most = ctx.mp(_spec(ctx, le_of_succ_le_succ, m0, zero), strict)
        ctx.exact(
            ctx.mp(ctx.mp(_spec(ctx, le_antisymm, m0, zero), at_most), _spec(ctx, le_zero, m0))
        )
    with ctx.focus():
        ctx.right()
        ctx.exact(same)


# --- greatest common divisors ---------------------------------------------------------


@prime_theory.theorem
def is_gcd_zero() -> Prop:
    return ForAll(a, is_gcd(a, a, zero))


@prime_theory.proof(is_gcd_zero)
def _prove_is_gcd_zero(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    ctx.split()
    with ctx.focus():
        ctx.exact(_spec(ctx, dvd_refl, a0))
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.exact(_spec(ctx, dvd_zero, a0))
        with ctx.focus():
            ctx.intro()
            h0 = ctx.intro()
            ctx.intro()
            ctx.exact(h0)


@prime_theory.theorem
def is_gcd_comm() -> Prop:
    return ForAll([g, a, b], is_gcd(g, a, b) >> is_gcd(g, b, a))


@prime_theory.proof(is_gcd_comm)
def _prove_is_gcd_comm(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.intro()
    ga, gb, univ = _parts(ctx.intro(), ctx)
    ctx.split()
    with ctx.focus():
        ctx.exact(gb)
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.exact(ga)
        with ctx.focus():
            d0 = ctx.intro()
            db, da = ctx.intro(), ctx.intro()
            ctx.exact(ctx.mp(ctx.mp(ctx.spec(univ, d0), da), db))


@prime_theory.theorem
def is_gcd_unique() -> Prop:
    return ForAll([g, h, a, b], is_gcd(g, a, b) >> (is_gcd(h, a, b) >> Eq(g, h)))


@prime_theory.proof(is_gcd_unique)
def _prove_is_gcd_unique(ctx: ProofContext) -> None:
    g0, h0 = ctx.intro(), ctx.intro()
    ctx.intro()
    ctx.intro()
    ga, gb, g_univ = _parts(ctx.intro(), ctx)
    ha, hb, h_univ = _parts(ctx.intro(), ctx)
    g_h = ctx.mp(ctx.mp(ctx.spec(h_univ, g0), ga), gb)  # g ∣ h
    h_g = ctx.mp(ctx.mp(ctx.spec(g_univ, h0), ha), hb)  # h ∣ g
    ctx.exact(ctx.mp(ctx.mp(_spec(ctx, dvd_antisymm, g0, h0), g_h), h_g))


@prime_theory.theorem
def is_gcd_of_mul_add() -> Prop:
    return ForAll([g, a, b, q, r], is_gcd(g, b, r) >> (Eq(add(mul(b, q), r), a) >> is_gcd(g, a, b)))


@prime_theory.proof(is_gcd_of_mul_add)
def _prove_is_gcd_of_mul_add(ctx: ProofContext) -> None:
    g0, _, b0, q0, r0 = (ctx.intro() for _ in range(5))
    gb, gr, univ = _parts(ctx.intro(), ctx)
    e = ctx.intro()  # b · q + r = a
    bq = mul(b0, q0)
    ctx.split()
    with ctx.focus():  # g ∣ b · q + r = a
        gbq = ctx.mp(_spec(ctx, dvd_mul_of_dvd, g0, b0, q0), gb)
        ctx.exact(ctx.subst(e, ctx.mp(ctx.mp(_spec(ctx, dvd_add, g0, bq, r0), gbq), gr)))
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.exact(gb)
        with ctx.focus():  # d ∣ a and d ∣ b give d ∣ r, so d ∣ g
            d0 = ctx.intro()
            da, db = ctx.intro(), ctx.intro()
            dbq = ctx.mp(_spec(ctx, dvd_mul_of_dvd, d0, b0, q0), db)
            dr = ctx.mp(
                ctx.mp(_spec(ctx, dvd_add_right, d0, bq, r0), dbq), ctx.subst(ctx.symm(e), da)
            )
            ctx.exact(ctx.mp(ctx.mp(ctx.spec(univ, d0), db), dr))


@prime_theory.theorem
def is_gcd_rem() -> Prop:
    return ForAll([g, a, b, q, r], is_gcd(g, a, b) >> (Eq(add(mul(b, q), r), a) >> is_gcd(g, b, r)))


@prime_theory.proof(is_gcd_rem)
def _prove_is_gcd_rem(ctx: ProofContext) -> None:
    g0, _, b0, q0, r0 = (ctx.intro() for _ in range(5))
    ga, gb, univ = _parts(ctx.intro(), ctx)
    e = ctx.intro()  # b · q + r = a
    bq = mul(b0, q0)
    ctx.split()
    with ctx.focus():
        ctx.exact(gb)
    with ctx.focus():
        ctx.split()
        with ctx.focus():  # g ∣ b · q and g ∣ b · q + r give g ∣ r
            gbq = ctx.mp(_spec(ctx, dvd_mul_of_dvd, g0, b0, q0), gb)
            sums = ctx.subst(ctx.symm(e), ga)
            ctx.exact(ctx.mp(ctx.mp(_spec(ctx, dvd_add_right, g0, bq, r0), gbq), sums))
        with ctx.focus():  # d ∣ b and d ∣ r give d ∣ a, so d ∣ g
            d0 = ctx.intro()
            db, dr = ctx.intro(), ctx.intro()
            dbq = ctx.mp(_spec(ctx, dvd_mul_of_dvd, d0, b0, q0), db)
            da = ctx.subst(e, ctx.mp(ctx.mp(_spec(ctx, dvd_add, d0, bq, r0), dbq), dr))
            ctx.exact(ctx.mp(ctx.mp(ctx.spec(univ, d0), da), db))


@prime_theory.theorem
def exists_gcd() -> Prop:
    return ForAll([a, b], Exists(g, is_gcd(g, a, b)))


@prime_theory.proof(exists_gcd)
def _prove_exists_gcd(ctx: ProofContext) -> None:
    motive = ForAll(x, Exists(g, is_gcd(g, x, y)))  # P(y), by strong induction on y
    every = ctx.have(ForAll(y, motive))
    with ctx.focus():
        ctx.apply(ctx.thm(strong_induction, {P: ((y,), motive)}))
        ctx.induction()  # on the second argument, as a case split
        with ctx.focus():  # gcd(x, 0) = x
            ctx.intro()
            x0 = ctx.intro()
            ctx.exists(x0)
            ctx.exact(_spec(ctx, is_gcd_zero, x0))
        with ctx.focus():  # gcd(x, S(w)) = gcd(S(w), x mod S(w)), Euclid's step
            w0 = ctx.intro()
            ctx.intro()
            ih = ctx.intro()  # ∀m. m < S(w) → ∀x. ∃g. is_gcd(g, x, m)
            x0 = ctx.intro()
            q0, r0, eq, bound = _divide(ctx, x0, w0)
            g0, hg = ctx.obtain(ctx.spec(ctx.mp(ctx.spec(ih, r0), bound), succ(w0)))
            ctx.exists(g0)
            law = _spec(ctx, is_gcd_of_mul_add, g0, x0, succ(w0), q0, r0)
            ctx.exact(ctx.mp(ctx.mp(law, hg), eq))
    a0, b0 = ctx.intro(), ctx.intro()
    ctx.exact(ctx.spec(every, b0, a0))


@prime_theory.theorem
def is_gcd_mul_right() -> Prop:
    return ForAll([g, a, b, k], is_gcd(g, a, b) >> is_gcd(mul(g, k), mul(a, k), mul(b, k)))


@prime_theory.proof(is_gcd_mul_right)
def _prove_is_gcd_mul_right(ctx: ProofContext) -> None:
    g0, a0, b0, k0 = (ctx.intro() for _ in range(4))
    motive = ForAll([x, h], is_gcd(h, x, y) >> is_gcd(mul(h, k0), mul(x, k0), mul(y, k0)))
    every = ctx.have(ForAll(y, motive))
    with ctx.focus():  # strong induction on the second argument, following Euclid
        ctx.apply(ctx.thm(strong_induction, {P: ((y,), motive)}))
        ctx.induction()
        with ctx.focus():  # a gcd of x and 0 is x
            ctx.intro()
            x0, h0 = ctx.intro(), ctx.intro()
            hg = ctx.intro()
            unique = _spec(ctx, is_gcd_unique, h0, x0, x0, zero)
            ctx.rewrite(ctx.mp(ctx.mp(unique, hg), _spec(ctx, is_gcd_zero, x0)))  # h = x
            ctx.rewrite(_spec(ctx, zero_mul, k0))
            ctx.exact(_spec(ctx, is_gcd_zero, mul(x0, k0)))
        with ctx.focus():  # x = S(w) · q + r with r < S(w)
            w0 = ctx.intro()
            ctx.intro()
            ih = ctx.intro()
            x0, h0 = ctx.intro(), ctx.intro()
            hg = ctx.intro()
            d0 = succ(w0)
            q0, r0, eq, bound = _divide(ctx, x0, w0)
            rest = ctx.mp(ctx.mp(_spec(ctx, is_gcd_rem, h0, x0, d0, q0, r0), hg), eq)
            scaled = ctx.mp(ctx.spec(ctx.mp(ctx.spec(ih, r0), bound), d0, h0), rest)
            spread = _spec(ctx, add_mul, mul(d0, q0), r0, k0)  # (dq + r)k = (dq)k + rk
            moved = ctx.trans(ctx.symm(spread), ctx.congr(eq, (hole, mul(hole, k0))))
            swapped = ctx.congr(
                ctx.symm(_spec(ctx, mul_right_comm, d0, q0, k0)), (hole, add(hole, mul(r0, k0)))
            )  # (dk)q + rk = (dq)k + rk
            law = _spec(
                ctx, is_gcd_of_mul_add, mul(h0, k0), mul(x0, k0), mul(d0, k0), q0, mul(r0, k0)
            )
            ctx.exact(ctx.mp(ctx.mp(law, scaled), ctx.trans(swapped, moved)))
    ctx.exact(ctx.mp(ctx.spec(every, b0, a0, g0), ctx.intro()))


# --- primes ---------------------------------------------------------------------------


@prime_theory.theorem
def not_prime_zero() -> Prop:
    return ~prime(zero)


@prime_theory.proof(not_prime_zero)
def _prove_not_prime_zero(ctx: ProofContext) -> None:
    ctx.exact(ctx.mp(_spec(ctx, not_succ_le_zero, one), ctx.and_left(ctx.intro())))


@prime_theory.theorem
def not_prime_one() -> Prop:
    return ~prime(one)


@prime_theory.proof(not_prime_one)
def _prove_not_prime_one(ctx: ProofContext) -> None:
    two_le_one = ctx.and_left(ctx.intro())  # S(1) ≤ S(0)
    one_le_zero = ctx.mp(_spec(ctx, le_of_succ_le_succ, one, zero), two_le_one)
    ctx.exact(ctx.mp(_spec(ctx, not_succ_le_zero, zero), one_le_zero))


@prime_theory.theorem
def prime_two() -> Prop:
    return prime(two)


@prime_theory.proof(prime_two)
def _prove_prime_two(ctx: ProofContext) -> None:
    ctx.split()
    with ctx.focus():
        ctx.exact(_spec(ctx, le_refl, two))
    with ctx.focus():  # m ∣ 2 gives m ≤ 2, and m = 0 is impossible
        m0 = ctx.intro()
        h0 = ctx.intro()
        bound = ctx.mp(ctx.mp(_spec(ctx, le_of_dvd, m0, two), _spec(ctx, succ_ne_zero, one)), h0)
        strict, same = ctx.cases(ctx.mp(_spec(ctx, le_lt_or_eq, m0, two), bound))
        with ctx.focus():
            m_zero, m_one = ctx.cases(ctx.mp(_spec(ctx, lt_two_cases, m0), strict))
            with ctx.focus():
                two_zero = ctx.mp(_spec(ctx, eq_zero_of_zero_dvd, two), ctx.subst(m_zero, h0))
                _absurd(ctx, ctx.mp(_spec(ctx, succ_ne_zero, one), two_zero))
            with ctx.focus():
                ctx.left()
                ctx.exact(m_one)
        with ctx.focus():
            ctx.right()
            ctx.exact(same)


@prime_theory.theorem
def exists_divisor_or_none() -> Prop:
    found = Exists(m, lt(m, k) & (le(two, m) & dvd(m, n)))
    none = ForAll(m, lt(m, k) >> (le(two, m) >> ~dvd(m, n)))
    return ForAll([n, k], found | none)


@prime_theory.proof(exists_divisor_or_none)
def _prove_exists_divisor_or_none(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.induction()  # on the bound k
    with ctx.focus():  # nothing is below 0
        ctx.right()
        m0 = ctx.intro()
        _absurd(ctx, ctx.mp(_spec(ctx, not_lt_zero, m0), ctx.intro()))
    with ctx.focus():
        x0 = ctx.intro()
        found, none = ctx.cases(ctx.intro())
        with ctx.focus():  # a divisor below x is below S(x)
            ctx.left()
            m1, hm = ctx.obtain(found)
            ctx.exists(m1)
            ctx.split()
            with ctx.focus():
                ctx.exact(ctx.mp(_spec(ctx, le_succ_of_le, succ(m1), x0), ctx.and_left(hm)))
            with ctx.focus():
                ctx.exact(ctx.and_right(hm))

        def none_below_succ(at_x: Callable[[Fact, Fact], None]) -> None:
            """∀m. m < S(x) → 2 ≤ m → ¬ m ∣ n, given the case m = x."""
            ctx.right()
            m0 = ctx.intro()
            hm, h2 = ctx.intro(), ctx.intro()
            weak = ctx.mp(_spec(ctx, le_of_succ_le_succ, m0, x0), hm)
            strict, same = ctx.cases(ctx.mp(_spec(ctx, le_lt_or_eq, m0, x0), weak))
            with ctx.focus():
                ctx.exact(ctx.mp(ctx.mp(ctx.spec(none, m0), strict), h2))
            with ctx.focus():
                at_x(same, h2)

        with ctx.focus():  # decide whether x itself is a divisor with 2 ≤ x
            small, big = ctx.cases(_spec(ctx, lt_or_ge, x0, two))
            with ctx.focus():  # x < 2 contradicts 2 ≤ m = x

                def below_two(same: Fact, h2: Fact) -> None:
                    reach = ctx.subst(same, h2)  # 2 ≤ x
                    loop = ctx.mp(ctx.mp(_spec(ctx, le_trans, succ(x0), two, x0), small), reach)
                    _absurd(ctx, ctx.mp(_spec(ctx, lt_irrefl, x0), loop))

                none_below_succ(below_two)
            with ctx.focus():
                yes, no = ctx.cases(_spec(ctx, dvd_or_not_dvd, x0, n0))
                with ctx.focus():
                    ctx.left()
                    ctx.exists(x0)
                    ctx.split()
                    with ctx.focus():
                        ctx.exact(_spec(ctx, lt_succ, x0))
                    with ctx.focus():
                        ctx.exact(ctx.and_intro(big, yes))
                with ctx.focus():

                    def not_x(same: Fact, h2: Fact) -> None:
                        ctx.rewrite(same)
                        ctx.exact(no)

                    none_below_succ(not_x)


@prime_theory.theorem
def exists_prime_dvd() -> Prop:
    return ForAll(n, le(two, n) >> Exists(p, prime(p) & dvd(p, n)))


@prime_theory.proof(exists_prime_dvd)
def _prove_exists_prime_dvd(ctx: ProofContext) -> None:
    motive = le(two, y) >> Exists(p, prime(p) & dvd(p, y))
    ctx.apply(ctx.thm(strong_induction, {P: ((y,), motive)}))
    n0 = ctx.intro()
    ih = ctx.intro()  # ∀m. m < n → 2 ≤ m → ∃p. prime(p) ∧ p ∣ n
    h2 = ctx.intro()
    found, none = ctx.cases(_spec(ctx, exists_divisor_or_none, n0, n0))
    with ctx.focus():  # a divisor 2 ≤ m < n: a prime factor of m divides n
        m1, hm = ctx.obtain(found)
        below, rest = ctx.and_left(hm), ctx.and_right(hm)
        p1, hp = ctx.obtain(ctx.mp(ctx.mp(ctx.spec(ih, m1), below), ctx.and_left(rest)))
        ctx.exists(p1)
        chain = _spec(ctx, dvd_trans, p1, m1, n0)
        divides = ctx.mp(ctx.mp(chain, ctx.and_right(hp)), ctx.and_right(rest))
        ctx.exact(ctx.and_intro(ctx.and_left(hp), divides))
    with ctx.focus():  # no divisor 2 ≤ m < n: n is prime
        ctx.exists(n0)
        ctx.split()
        with ctx.focus():
            ctx.split()
            with ctx.focus():
                ctx.exact(h2)
            with ctx.focus():
                m0 = ctx.intro()
                hd = ctx.intro()
                n_ne = ctx.have(Ne(n0, zero))
                with ctx.focus():
                    e = ctx.intro()
                    ctx.exact(ctx.mp(_spec(ctx, not_succ_le_zero, one), ctx.subst(e, h2)))
                bound = ctx.mp(ctx.mp(_spec(ctx, le_of_dvd, m0, n0), n_ne), hd)
                strict, same = ctx.cases(ctx.mp(_spec(ctx, le_lt_or_eq, m0, n0), bound))
                with ctx.focus():
                    small, big = ctx.cases(_spec(ctx, lt_or_ge, m0, two))
                    with ctx.focus():
                        m_zero, m_one = ctx.cases(ctx.mp(_spec(ctx, lt_two_cases, m0), small))
                        with ctx.focus():  # 0 ∣ n forces n = 0
                            n_zero = ctx.mp(
                                _spec(ctx, eq_zero_of_zero_dvd, n0), ctx.subst(m_zero, hd)
                            )
                            _absurd(ctx, ctx.mp(n_ne, n_zero))
                        with ctx.focus():
                            ctx.left()
                            ctx.exact(m_one)
                    with ctx.focus():
                        _absurd(ctx, ctx.mp(ctx.mp(ctx.mp(ctx.spec(none, m0), strict), big), hd))
                with ctx.focus():
                    ctx.right()
                    ctx.exact(same)
        with ctx.focus():
            ctx.exact(_spec(ctx, dvd_refl, n0))


@prime_theory.theorem
def prime_dvd_mul() -> Prop:
    return ForAll([p, a, b], prime(p) >> (dvd(p, mul(a, b)) >> (dvd(p, a) | dvd(p, b))))


@prime_theory.proof(prime_dvd_mul)
def _prove_prime_dvd_mul(ctx: ProofContext) -> None:
    p0, a0, b0 = ctx.intro(), ctx.intro(), ctx.intro()
    hp, hd = ctx.intro(), ctx.intro()
    g0, hg = ctx.obtain(_spec(ctx, exists_gcd, p0, a0))  # g = gcd(p, a)
    gp, ga, _ = _parts(hg, ctx)
    g_one, g_p = ctx.cases(ctx.mp(ctx.spec(ctx.and_right(hp), g0), gp))
    with ctx.focus():  # gcd(p, a) = 1: gcd(p · b, a · b) = b, and p divides both
        ctx.right()
        scaled = ctx.mp(_spec(ctx, is_gcd_mul_right, one, p0, a0, b0), ctx.subst(g_one, hg))
        _, _, univ = _parts(scaled, ctx)
        both = ctx.mp(ctx.mp(ctx.spec(univ, p0), _spec(ctx, dvd_mul_right, p0, b0)), hd)
        ctx.exact(ctx.subst(_spec(ctx, one_mul, b0), both))  # p ∣ 1 · b
    with ctx.focus():  # gcd(p, a) = p divides a
        ctx.left()
        ctx.exact(ctx.subst(g_p, ga))


# --- infinitely many primes -----------------------------------------------------------


@prime_theory.theorem
def exists_common_multiple() -> Prop:
    return ForAll(n, Exists(k, Ne(k, zero) & ForAll(m, le(one, m) >> (le(m, n) >> dvd(m, k)))))


@prime_theory.proof(exists_common_multiple)
def _prove_exists_common_multiple(ctx: ProofContext) -> None:
    ctx.induction()  # on n; the multiple plays the role of n!
    with ctx.focus():  # 1 is a multiple of every m with 1 ≤ m ≤ 0 (there are none)
        ctx.exists(one)
        ctx.split()
        with ctx.focus():
            ctx.exact(_spec(ctx, succ_ne_zero, zero))
        with ctx.focus():
            m0 = ctx.intro()
            h1, h2 = ctx.intro(), ctx.intro()
            m_zero = ctx.mp(ctx.mp(_spec(ctx, le_antisymm, m0, zero), h2), _spec(ctx, le_zero, m0))
            one_le_zero = ctx.subst(m_zero, h1)
            _absurd(ctx, ctx.mp(_spec(ctx, not_succ_le_zero, zero), one_le_zero))
    with ctx.focus():  # f · S(x) works for S(x)
        x0 = ctx.intro()
        f0, hf = ctx.obtain(ctx.intro())
        f_ne, univ = ctx.and_left(hf), ctx.and_right(hf)
        ctx.exists(mul(f0, succ(x0)))
        ctx.split()
        with ctx.focus():  # f · S(x) = 0 forces f = 0 or S(x) = 0
            product_zero = ctx.intro()
            f_zero, s_zero = ctx.cases(ctx.mp(_spec(ctx, mul_eq_zero, f0, succ(x0)), product_zero))
            with ctx.focus():
                ctx.exact(ctx.mp(f_ne, f_zero))
            with ctx.focus():
                ctx.exact(ctx.mp(_spec(ctx, succ_ne_zero, x0), s_zero))
        with ctx.focus():
            m0 = ctx.intro()
            h1, h2 = ctx.intro(), ctx.intro()  # 1 ≤ m, m ≤ S(x)
            strict, same = ctx.cases(ctx.mp(_spec(ctx, le_lt_or_eq, m0, succ(x0)), h2))
            with ctx.focus():  # m ≤ x: m ∣ f ∣ f · S(x)
                at_most = ctx.mp(_spec(ctx, le_of_succ_le_succ, m0, x0), strict)
                divides = ctx.mp(ctx.mp(ctx.spec(univ, m0), h1), at_most)
                ctx.exact(ctx.mp(_spec(ctx, dvd_mul_of_dvd, m0, f0, succ(x0)), divides))
            with ctx.focus():  # m = S(x) ∣ f · S(x)
                ctx.rewrite(same)
                ctx.exact(_spec(ctx, dvd_mul_left, succ(x0), f0))


@prime_theory.theorem
def exists_prime_gt() -> Prop:
    return ForAll(n, Exists(p, lt(n, p) & prime(p)))


@prime_theory.proof(exists_prime_gt)
def _prove_exists_prime_gt(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    f0, hf = ctx.obtain(_spec(ctx, exists_common_multiple, n0))  # every 1 ≤ m ≤ n divides f
    f_ne, univ = ctx.and_left(hf), ctx.and_right(hf)
    one_le_f = ctx.mp(_spec(ctx, pos_of_ne_zero, f0), f_ne)
    two_le = ctx.mp(_spec(ctx, succ_le_succ, one, f0), one_le_f)  # 2 ≤ S(f)
    p0, hp = ctx.obtain(ctx.mp(_spec(ctx, exists_prime_dvd, succ(f0)), two_le))
    is_prime, divides = ctx.and_left(hp), ctx.and_right(hp)  # p ∣ S(f)
    beyond = ctx.have(lt(n0, p0))
    with ctx.focus():
        below, above = ctx.cases(_spec(ctx, lt_or_ge, n0, p0))
        with ctx.focus():
            ctx.exact(below)
        with ctx.focus():  # p ≤ n: p ∣ f and p ∣ f + 1, so p ∣ 1, against 2 ≤ p
            two_le_p = ctx.and_left(is_prime)
            one_le_p = ctx.mp(_spec(ctx, le_of_lt, one, p0), two_le_p)
            p_f = ctx.mp(ctx.mp(ctx.spec(univ, p0), one_le_p), above)
            plus_one = ctx.trans(
                _spec(ctx, add_succ, f0, zero),
                ctx.congr(_spec(ctx, add_zero, f0), (hole, succ(hole))),
            )  # f + 1 = S(f)
            p_sum = ctx.subst(ctx.symm(plus_one), divides)  # p ∣ f + 1
            p_one = ctx.mp(ctx.mp(_spec(ctx, dvd_add_right, p0, f0, one), p_f), p_sum)
            p_le_one = ctx.mp(
                ctx.mp(_spec(ctx, le_of_dvd, p0, one), _spec(ctx, succ_ne_zero, zero)), p_one
            )
            two_le_one = ctx.mp(ctx.mp(_spec(ctx, le_trans, two, p0, one), two_le_p), p_le_one)
            one_le_zero = ctx.mp(_spec(ctx, le_of_succ_le_succ, one, zero), two_le_one)
            _absurd(ctx, ctx.mp(_spec(ctx, not_succ_le_zero, zero), one_le_zero))
    ctx.exists(p0)
    ctx.exact(ctx.and_intro(beyond, is_prime))


# --- LaTeX display (tooling-spec §5.3) --------------------------------------------------

typeset(prime, r"\operatorname{prime}(#1)", args=(Nat,))
