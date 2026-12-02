"""The standard theory `arith.function`: functions defined by recursion (language-spec §14.10).

`fact` and `pow` are primitive recursive definitions (logic-spec §17), so the
theory declares no constants or axioms of its own. Every theorem depends only on
the standard `arith` axioms. The infinitude of primes is proved again here with
the factorial, as Euclid's argument is usually told: a prime factor of n! + 1
cannot be at most n.
"""

from axiomweave import Eq, Exists, ForAll, Ne, Prop, Term, Theory, Var
from axiomweave.language.notation import typeset
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.arithmetic.divisibility import (
    dvd,
    dvd_add_right,
    dvd_mul_left,
    dvd_mul_right,
    dvd_trans,
    le_of_dvd,
    mul_eq_zero,
    pos_of_ne_zero,
)
from axiomweave.lib.arithmetic.order import (
    le,
    le_lt_or_eq,
    le_of_lt,
    le_of_succ_le_succ,
    le_trans,
    lt,
    lt_or_ge,
    not_succ_le_zero,
    succ_le_succ,
)
from axiomweave.lib.arithmetic.peano import (
    Nat,
    add,
    add_succ,
    add_zero,
    mul,
    mul_assoc,
    mul_one,
    numeral,
    one_mul,
    succ,
    succ_ne_zero,
    zero,
)
from axiomweave.lib.arithmetic.prime import exists_prime_dvd, prime, prime_theory

function = Theory("arith.function", imports=[prime_theory])

one, two = numeral(1), numeral(2)
a, b, k, m, n, p = (Var(name, Nat) for name in ("a", "b", "k", "m", "n", "p"))
hole = Var("z", Nat)

fact = function.define_rec(
    "fact", [], Nat, zero=lambda: numeral(1), succ=lambda n, rec: mul(succ(n), rec)
)
power = function.define_rec(
    "pow", [Nat], Nat, zero=lambda m: numeral(1), succ=lambda m, n, rec: mul(rec, m)
)


def _spec(ctx: ProofContext, decl: object, *terms: Term) -> Fact:
    return ctx.spec(ctx.thm(decl), *terms)


def _absurd(ctx: ProofContext, bottom: Fact) -> None:
    ctx.exact(ctx.absurd(bottom, ctx.goals[0].target))


# --- defining equations as theorems ---------------------------------------------------


@function.theorem
def fact_zero() -> Prop:
    return Eq(fact(zero), one)


@function.proof(fact_zero)
def _prove_fact_zero(ctx: ProofContext) -> None:
    ctx.exact(ctx.and_left(ctx.thm(fact)))


@function.theorem
def fact_succ() -> Prop:
    return ForAll(n, Eq(fact(succ(n)), mul(succ(n), fact(n))))


@function.proof(fact_succ)
def _prove_fact_succ(ctx: ProofContext) -> None:
    ctx.exact(ctx.and_right(ctx.thm(fact)))


@function.theorem
def pow_zero() -> Prop:
    return ForAll(m, Eq(power(m, zero), one))


@function.proof(pow_zero)
def _prove_pow_zero(ctx: ProofContext) -> None:
    ctx.exact(ctx.and_left(ctx.thm(power)))


@function.theorem
def pow_succ() -> Prop:
    return ForAll([m, n], Eq(power(m, succ(n)), mul(power(m, n), m)))


@function.proof(pow_succ)
def _prove_pow_succ(ctx: ProofContext) -> None:
    ctx.exact(ctx.and_right(ctx.thm(power)))


# --- the factorial ------------------------------------------------------------------------


@function.theorem
def fact_ne_zero() -> Prop:
    return ForAll(n, Ne(fact(n), zero))


@function.proof(fact_ne_zero)
def _prove_fact_ne_zero(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():  # 0! = 1 ≠ 0
        ctx.rewrite(ctx.thm(fact_zero))
        ctx.norm_num()
    with ctx.focus():  # (k + 1)! = (k + 1) · k! and neither factor is 0
        k0 = ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(_spec(ctx, fact_succ, k0))
        h = ctx.intro()
        first, second = ctx.cases(ctx.mp(_spec(ctx, mul_eq_zero, succ(k0), fact(k0)), h))
        with ctx.focus():
            ctx.exact(ctx.mp(_spec(ctx, succ_ne_zero, k0), first))
        with ctx.focus():
            ctx.exact(ctx.mp(ih, second))


@function.theorem
def dvd_fact() -> Prop:
    return ForAll([m, n], le(one, m) >> (le(m, n) >> dvd(m, fact(n))))


@function.proof(dvd_fact)
def _prove_dvd_fact(ctx: ProofContext) -> None:
    m0 = ctx.intro()
    ctx.induction()
    with ctx.focus():  # 1 ≤ m ≤ 0 is impossible
        positive = ctx.intro()
        at_most = ctx.intro()
        one_le_zero = ctx.mp(ctx.mp(_spec(ctx, le_trans, one, m0, zero), positive), at_most)
        _absurd(ctx, ctx.mp(_spec(ctx, not_succ_le_zero, zero), one_le_zero))
    with ctx.focus():
        k0 = ctx.intro()
        ih = ctx.intro()
        positive = ctx.intro()
        at_most = ctx.intro()  # m ≤ k + 1
        ctx.rewrite(_spec(ctx, fact_succ, k0))  # m ∣ (k + 1) · k!
        below, equal = ctx.cases(ctx.mp(_spec(ctx, le_lt_or_eq, m0, succ(k0)), at_most))
        with ctx.focus():  # m ≤ k, so m ∣ k! ∣ (k + 1) · k!
            m_le_k = ctx.mp(_spec(ctx, le_of_succ_le_succ, m0, k0), below)
            m_fact = ctx.mp(ctx.mp(ih, positive), m_le_k)
            step = _spec(ctx, dvd_mul_left, fact(k0), succ(k0))
            ctx.exact(
                ctx.mp(
                    ctx.mp(_spec(ctx, dvd_trans, m0, fact(k0), mul(succ(k0), fact(k0))), m_fact),
                    step,
                )
            )
        with ctx.focus():  # m = k + 1 divides (k + 1) · k!
            ctx.rewrite(equal)
            ctx.exact(_spec(ctx, dvd_mul_right, succ(k0), fact(k0)))


@function.theorem
def exists_prime_gt_fact() -> Prop:
    return ForAll(n, Exists(p, lt(n, p) & prime(p)))


@function.proof(exists_prime_gt_fact)
def _prove_exists_prime_gt_fact(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    f0 = fact(n0)
    one_le_f = ctx.mp(_spec(ctx, pos_of_ne_zero, f0), _spec(ctx, fact_ne_zero, n0))
    two_le = ctx.mp(_spec(ctx, succ_le_succ, one, f0), one_le_f)  # 2 ≤ n! + 1
    p0, hp = ctx.obtain(ctx.mp(_spec(ctx, exists_prime_dvd, succ(f0)), two_le))
    is_prime, divides = ctx.and_left(hp), ctx.and_right(hp)  # p ∣ n! + 1
    beyond = ctx.have(lt(n0, p0))
    with ctx.focus():
        below, above = ctx.cases(_spec(ctx, lt_or_ge, n0, p0))
        with ctx.focus():
            ctx.exact(below)
        with ctx.focus():  # p ≤ n: p ∣ n! and p ∣ n! + 1, so p ∣ 1, against 2 ≤ p
            two_le_p = ctx.and_left(is_prime)
            one_le_p = ctx.mp(_spec(ctx, le_of_lt, one, p0), two_le_p)
            p_f = ctx.mp(ctx.mp(_spec(ctx, dvd_fact, p0, n0), one_le_p), above)
            plus_one = ctx.trans(
                _spec(ctx, add_succ, f0, zero),
                ctx.congr(_spec(ctx, add_zero, f0), (hole, succ(hole))),
            )  # n! + 1 = S(n!)
            p_sum = ctx.subst(ctx.symm(plus_one), divides)
            p_one = ctx.mp(ctx.mp(_spec(ctx, dvd_add_right, p0, f0, one), p_f), p_sum)
            p_le_one = ctx.mp(
                ctx.mp(_spec(ctx, le_of_dvd, p0, one), _spec(ctx, succ_ne_zero, zero)), p_one
            )
            two_le_one = ctx.mp(ctx.mp(_spec(ctx, le_trans, two, p0, one), two_le_p), p_le_one)
            one_le_zero = ctx.mp(_spec(ctx, le_of_succ_le_succ, one, zero), two_le_one)
            _absurd(ctx, ctx.mp(_spec(ctx, not_succ_le_zero, zero), one_le_zero))
    ctx.exists(p0)
    ctx.exact(ctx.and_intro(beyond, is_prime))


# --- powers -------------------------------------------------------------------------------


@function.theorem
def pow_one() -> Prop:
    return ForAll(m, Eq(power(m, one), m))


@function.proof(pow_one)
def _prove_pow_one(ctx: ProofContext) -> None:
    m0 = ctx.intro()
    ctx.rewrite(_spec(ctx, pow_succ, m0, zero))  # m^0 · m = m
    ctx.rewrite(_spec(ctx, pow_zero, m0))
    ctx.exact(_spec(ctx, one_mul, m0))


@function.theorem
def pow_add() -> Prop:
    return ForAll([m, a, b], Eq(power(m, add(a, b)), mul(power(m, a), power(m, b))))


@function.proof(pow_add)
def _prove_pow_add(ctx: ProofContext) -> None:
    m0 = ctx.intro()
    a0 = ctx.intro()
    ctx.induction()
    with ctx.focus():  # m^(a + 0) = m^a · 1
        ctx.rewrite(_spec(ctx, add_zero, a0))
        ctx.rewrite(_spec(ctx, pow_zero, m0))
        ctx.exact(ctx.symm(_spec(ctx, mul_one, power(m0, a0))))
    with ctx.focus():  # m^(a + S b) = m^(a + b) · m = (m^a · m^b) · m = m^a · (m^b · m)
        b0 = ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(_spec(ctx, add_succ, a0, b0))
        ctx.rewrite(_spec(ctx, pow_succ, m0, add(a0, b0)))
        ctx.rewrite(_spec(ctx, pow_succ, m0, b0))
        ctx.rewrite(ih)
        ctx.exact(_spec(ctx, mul_assoc, power(m0, a0), power(m0, b0), m0))


# --- LaTeX display (tooling-spec §5.3) --------------------------------------------------

typeset(fact, r"#1!")
typeset(power, r"#1^{#2}")
