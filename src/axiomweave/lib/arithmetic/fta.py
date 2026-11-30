"""The standard theory `arith.fta`: the fundamental theorem of arithmetic (language-spec §14.17).

Existence: every n ≠ 0 is the product of its prime powers,
    fprod(n, n + 1) = Π_{i ≤ n} fac(n, i) = n,   fac(n, i) = i^{v_i(n)} if i is prime, else 1.
Uniqueness is `val_mul` and `val_unique` of `arith.factor`: the exponent of each
prime in a product is determined. The product needs a primality test, `primeb`,
which searches for a divisor 2 ≤ d < p (`nodiv`) and is decided by `primeb_cases`.
"""

from collections.abc import Callable

from axiomweave import Eq, Exists, ForAll, Ne, Prop, Term, Theory, Var
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.language.ring import prove_equal
from axiomweave.lib.arithmetic.divisibility import (
    add_eq_zero_left,
    dvd,
    dvd_refl,
    eq_zero_of_zero_dvd,
    le_of_dvd,
    mul_le_mul_left,
)
from axiomweave.lib.arithmetic.factor import (
    factor,
    pow_ne_zero,
    val,
    val_eq_zero_of_not_dvd,
    val_mul,
    val_one,
    val_unique,
)
from axiomweave.lib.arithmetic.functions import pow_add, pow_one, pow_succ, pow_zero, power
from axiomweave.lib.arithmetic.modular import (
    dvdb,
    dvdb_of_dvd,
    dvdb_of_not_dvd,
    eq_zero_or_pos,
    ite,
    ite_succ,
    ite_zero,
    sg,
    sg_succ,
    sg_zero,
    sub,
    sub_self,
    sub_zero,
    succ_of_ne_zero,
    succ_sub_succ,
    zero_sub,
)
from axiomweave.lib.arithmetic.order import (
    add_left_cancel,
    le,
    le_lt_or_eq,
    le_of_succ_le_succ,
    le_refl,
    le_succ,
    le_trans,
    lt,
    lt_irrefl,
    lt_of_lt_of_le,
    lt_or_ge,
    not_succ_le_zero,
)
from axiomweave.lib.arithmetic.peano import (
    Nat,
    add,
    add_succ,
    add_zero,
    mul,
    mul_one,
    numeral,
    succ,
    succ_inj,
    succ_ne_zero,
    zero,
    zero_add,
)
from axiomweave.lib.arithmetic.prime import (
    dvd_or_not_dvd,
    exists_prime_dvd,
    prime,
    strong_induction,
)

fta = Theory("arith.fta", imports=[factor])

one, two = numeral(1), numeral(2)
e, i, k, m, n, p, q, z = (Var(name, Nat) for name in ("e", "i", "k", "m", "n", "p", "q", "z"))
P = Prop.symbol("P", Nat)

nodiv = fta.define_rec(
    "nodiv",
    [Nat],
    Nat,
    zero=lambda p: numeral(1),
    succ=lambda p, k, rec: ite(dvdb(succ(succ(k)), p), zero, rec),
)
primeb = fta.define(
    "primeb", [Nat], Nat, lambda p: ite(sg(sub(p, numeral(1))), nodiv(p, sub(p, numeral(2))), zero)
)
fac = fta.define(
    "fac", [Nat, Nat], Nat, lambda n, i: ite(primeb(i), power(i, val(i, n)), numeral(1))
)
fprod = fta.define_rec(
    "fprod", [Nat], Nat, zero=lambda n: numeral(1), succ=lambda n, k, rec: mul(rec, fac(n, k))
)


def _spec(ctx: ProofContext, decl: object, *terms: Term) -> Fact:
    return ctx.spec(ctx.thm(decl), *terms)


def _absurd(ctx: ProofContext, bottom: Fact) -> None:
    ctx.exact(ctx.absurd(bottom, ctx.goals[0].target))


def _chain(ctx: ProofContext, *facts: Fact) -> Fact:
    result = facts[0]
    for fact in facts[1:]:
        result = ctx.trans(result, fact)
    return result


def _ring(ctx: ProofContext) -> None:
    left, right = ctx.goals[0].target.sides
    ctx.exact(prove_equal(ctx, left, right))


def _ne_zero(ctx: ProofContext, t: Term, two_le: Fact) -> Fact:
    """t ≠ 0 from 2 ≤ t."""
    differ = ctx.have(Ne(t, zero))
    with ctx.focus():
        h = ctx.intro()
        ctx.exact(ctx.mp(_spec(ctx, not_succ_le_zero, one), ctx.subst(h, two_le)))
    return differ


def _not_two_le_one(ctx: ProofContext, two_le_one: Fact) -> Fact:
    """⊥ from 2 ≤ 1."""
    one_le_zero = ctx.mp(_spec(ctx, le_of_succ_le_succ, one, zero), two_le_one)
    return ctx.mp(_spec(ctx, not_succ_le_zero, zero), one_le_zero)


def _equations(
    name: str, definition: object, statements: tuple[Prop, Prop]
) -> tuple[object, object]:
    handles = []
    for suffix, statement, right in (("zero", statements[0], False), ("succ", statements[1], True)):
        handle = fta.theorem(_function(statement, f"{name}_{suffix}"))
        fta.proof(handle)(_take(definition, right))
        handles.append(handle)
    return handles[0], handles[1]


def _function(statement: Prop, name: str) -> Callable[[], Prop]:
    def function_() -> Prop:
        return statement

    function_.__name__ = name
    return function_


def _take(definition: object, right: bool) -> Callable[[ProofContext], None]:
    def proof(ctx: ProofContext) -> None:
        both = ctx.thm(definition)
        ctx.exact(ctx.and_right(both) if right else ctx.and_left(both))

    return proof


nodiv_zero, nodiv_succ = _equations(
    "nodiv",
    nodiv,
    (
        ForAll(p, Eq(nodiv(p, zero), one)),
        ForAll([p, k], Eq(nodiv(p, succ(k)), ite(dvdb(succ(succ(k)), p), zero, nodiv(p, k)))),
    ),
)
fprod_zero, fprod_succ = _equations(
    "fprod",
    fprod,
    (
        ForAll(n, Eq(fprod(n, zero), one)),
        ForAll([n, k], Eq(fprod(n, succ(k)), mul(fprod(n, k), fac(n, k)))),
    ),
)


# --- the primality test -----------------------------------------------------------------------------


@fta.theorem
def nodiv_cases() -> Prop:
    """nodiv(p, k) = 1 when no S(S(e)) with e < k divides p, else 0."""
    return ForAll(
        [p, k],
        (Eq(nodiv(p, k), one) & ForAll(e, lt(e, k) >> ~dvd(succ(succ(e)), p)))
        | (Eq(nodiv(p, k), zero) & Exists(e, lt(e, k) & dvd(succ(succ(e)), p))),
    )


@fta.proof(nodiv_cases)
def _prove_nodiv_cases(ctx: ProofContext) -> None:
    p0 = ctx.intro()
    ctx.induction()
    with ctx.focus():
        ctx.left()
        ctx.split()
        with ctx.focus():
            ctx.exact(_spec(ctx, nodiv_zero, p0))
        with ctx.focus():
            e0 = ctx.intro()
            _absurd(ctx, ctx.mp(_spec(ctx, not_succ_le_zero, e0), ctx.intro()))
    with ctx.focus():
        k0 = ctx.intro()
        ih = ctx.intro()
        d0 = succ(succ(k0))
        yes, no = ctx.cases(_spec(ctx, dvd_or_not_dvd, d0, p0))
        with ctx.focus():  # S(S k) ∣ p: nodiv is 0 with the witness k
            ctx.right()
            ctx.rewrite(_spec(ctx, nodiv_succ, p0, k0))
            ctx.rewrite(ctx.mp(_spec(ctx, dvdb_of_dvd, d0, p0), yes))
            ctx.split()
            with ctx.focus():
                ctx.exact(_spec(ctx, ite_succ, zero, zero, nodiv(p0, k0)))
            with ctx.focus():
                ctx.exists(k0)
                ctx.split()
                with ctx.focus():
                    ctx.exact(_spec(ctx, le_refl, succ(k0)))
                with ctx.focus():
                    ctx.exact(yes)
        with ctx.focus():
            ctx.rewrite(_spec(ctx, nodiv_succ, p0, k0))
            ctx.rewrite(ctx.mp(_spec(ctx, dvdb_of_not_dvd, d0, p0), no))
            ctx.rewrite(_spec(ctx, ite_zero, zero, nodiv(p0, k0)))
            none, some = ctx.cases(ih)
            with ctx.focus():
                ctx.left()
                ctx.split()
                with ctx.focus():
                    ctx.exact(ctx.and_left(none))
                with ctx.focus():
                    e0 = ctx.intro()
                    below = ctx.mp(_spec(ctx, le_of_succ_le_succ, e0, k0), ctx.intro())
                    smaller, same = ctx.cases(ctx.mp(_spec(ctx, le_lt_or_eq, e0, k0), below))
                    with ctx.focus():
                        ctx.exact(ctx.mp(ctx.spec(ctx.and_right(none), e0), smaller))
                    with ctx.focus():
                        ctx.rewrite(same)
                        ctx.exact(no)
            with ctx.focus():
                ctx.right()
                ctx.split()
                with ctx.focus():
                    ctx.exact(ctx.and_left(some))
                with ctx.focus():
                    e0, he = ctx.obtain(ctx.and_right(some))
                    ctx.exists(e0)
                    wider = _spec(ctx, lt_of_lt_of_le, e0, k0, succ(k0))
                    below = ctx.mp(ctx.mp(wider, ctx.and_left(he)), _spec(ctx, le_succ, k0))
                    ctx.exact(ctx.and_intro(below, ctx.and_right(he)))


@fta.theorem
def primeb_zero() -> Prop:
    return Eq(primeb(zero), zero)


@fta.proof(primeb_zero)
def _prove_primeb_zero(ctx: ProofContext) -> None:
    ctx.rewrite(_spec(ctx, primeb, zero))
    ctx.rewrite(_spec(ctx, zero_sub, one))
    ctx.rewrite(ctx.thm(sg_zero))
    ctx.exact(_spec(ctx, ite_zero, nodiv(zero, sub(zero, two)), zero))


@fta.theorem
def primeb_one() -> Prop:
    return Eq(primeb(one), zero)


@fta.proof(primeb_one)
def _prove_primeb_one(ctx: ProofContext) -> None:
    ctx.rewrite(_spec(ctx, primeb, one))
    ctx.rewrite(_spec(ctx, sub_self, one))
    ctx.rewrite(ctx.thm(sg_zero))
    ctx.exact(_spec(ctx, ite_zero, nodiv(one, sub(one, two)), zero))


@fta.theorem
def primeb_add_two() -> Prop:
    return ForAll(k, Eq(primeb(succ(succ(k))), nodiv(succ(succ(k)), k)))


@fta.proof(primeb_add_two)
def _prove_primeb_add_two(ctx: ProofContext) -> None:
    k0 = ctx.intro()
    q0 = succ(succ(k0))
    ctx.rewrite(_spec(ctx, primeb, q0))
    ctx.rewrite(_spec(ctx, succ_sub_succ, succ(k0), zero))  # S(S k) - 1 = S k - 0
    ctx.rewrite(_spec(ctx, sub_zero, succ(k0)))
    ctx.rewrite(_spec(ctx, sg_succ, k0))
    ctx.rewrite(_spec(ctx, succ_sub_succ, succ(k0), one))  # S(S k) - 2 = S k - 1
    ctx.rewrite(_spec(ctx, succ_sub_succ, k0, zero))
    ctx.rewrite(_spec(ctx, sub_zero, k0))
    ctx.exact(_spec(ctx, ite_succ, zero, nodiv(q0, k0), zero))


@fta.theorem
def primeb_cases() -> Prop:
    """Primality is decided by primeb."""
    return ForAll(p, (Eq(primeb(p), one) & prime(p)) | (Eq(primeb(p), zero) & ~prime(p)))


@fta.proof(primeb_cases)
def _prove_primeb_cases(ctx: ProofContext) -> None:
    p0 = ctx.intro()
    small, large = ctx.cases(_spec(ctx, lt_or_ge, p0, two))
    with ctx.focus():  # p = 0 or p = 1: not prime and primeb(p) = 0
        count = ctx.interval_cases(small)
        for rule in (primeb_zero, primeb_one)[:count]:
            with ctx.focus():
                ctx.right()
                ctx.split()
                with ctx.focus():
                    ctx.exact(ctx.thm(rule))
                with ctx.focus():
                    hp = ctx.intro()
                    target_two = ctx.and_left(hp).prop
                    ctx.have(target_two)
                    with ctx.focus():
                        ctx.exact(ctx.and_left(hp))
                    ctx.decide()  # 2 ≤ 0 and 2 ≤ 1 are false
    with ctx.focus():  # p = S(S k)
        k0, hk = ctx.obtain(large)  # 2 + k = p
        ctx.rewrite(hk, reverse=True)
        ctx.rewrite(prove_equal(ctx, add(two, k0), succ(succ(k0))))
        q0 = succ(succ(k0))
        ctx.rewrite(_spec(ctx, primeb_add_two, k0))
        q_ne = _spec(ctx, succ_ne_zero, succ(k0))
        none, some = ctx.cases(_spec(ctx, nodiv_cases, q0, k0))
        with ctx.focus():  # no divisor 2 ≤ d < q: q is prime
            ctx.left()
            ctx.split()
            with ctx.focus():
                ctx.exact(ctx.and_left(none))
            with ctx.focus():
                ctx.split()
                with ctx.focus():
                    ctx.exists(k0)
                    _ring(ctx)
                with ctx.focus():
                    m0 = ctx.intro()
                    hm = ctx.intro()
                    bound = ctx.mp(ctx.mp(_spec(ctx, le_of_dvd, m0, q0), q_ne), hm)
                    smaller, same = ctx.cases(ctx.mp(_spec(ctx, le_lt_or_eq, m0, q0), bound))
                    with ctx.focus():
                        _divisor_is_one(ctx, m0, q0, k0, hm, smaller, ctx.and_right(none), q_ne)
                    with ctx.focus():
                        ctx.right()
                        ctx.exact(same)
        with ctx.focus():  # a divisor S(S e) with e < k: q is not prime
            ctx.right()
            ctx.split()
            with ctx.focus():
                ctx.exact(ctx.and_left(some))
            with ctx.focus():
                hp = ctx.intro()
                e0, he = ctx.obtain(ctx.and_right(some))
                d0 = succ(succ(e0))
                options = ctx.mp(ctx.spec(ctx.and_right(hp), d0), ctx.and_right(he))
                unit, whole = ctx.cases(options)
                with ctx.focus():  # S(S e) = 1 gives S e = 0
                    inner = ctx.mp(_spec(ctx, succ_inj, succ(e0), zero), unit)
                    ctx.exact(ctx.mp(_spec(ctx, succ_ne_zero, e0), inner))
                with ctx.focus():  # S(S e) = S(S k) gives e = k, against e < k
                    inner = ctx.mp(_spec(ctx, succ_inj, succ(e0), succ(k0)), whole)
                    same = ctx.mp(_spec(ctx, succ_inj, e0, k0), inner)
                    looped = ctx.subst(same, ctx.and_left(he))
                    ctx.exact(ctx.mp(_spec(ctx, lt_irrefl, k0), looped))


def _divisor_is_one(
    ctx: ProofContext,
    m0: Term,
    q0: Term,
    k0: Term,
    hm: Fact,
    smaller: Fact,
    none: Fact,
    q_ne: Fact,
) -> None:
    """m ∣ q, m < q = S(S k) and no S(S e) with e < k divides q: m = 1 (left disjunct)."""
    at_zero, positive = ctx.cases(_spec(ctx, eq_zero_or_pos, m0))
    with ctx.focus():  # 0 ∣ q gives q = 0
        q_zero = ctx.mp(_spec(ctx, eq_zero_of_zero_dvd, q0), ctx.subst(at_zero, hm))
        _absurd(ctx, ctx.mp(q_ne, q_zero))
    with ctx.focus():
        unit, above = ctx.cases(ctx.mp(_spec(ctx, le_lt_or_eq, one, m0), positive))
        with ctx.focus():  # 2 ≤ m: m = S(S e) with e < k divides q
            e0, he = ctx.obtain(unit)  # 2 + e = m
            as_succ = ctx.trans(prove_equal(ctx, succ(succ(e0)), add(two, e0)), he)  # S(S e) = m
            divides = ctx.subst(ctx.symm(as_succ), hm)
            below = ctx.subst(ctx.symm(as_succ), smaller)  # S(S(S e)) ≤ S(S k)
            below = ctx.mp(_spec(ctx, le_of_succ_le_succ, succ(succ(e0)), succ(k0)), below)
            below = ctx.mp(_spec(ctx, le_of_succ_le_succ, succ(e0), k0), below)  # e < k
            _absurd(ctx, ctx.mp(ctx.mp(ctx.spec(none, e0), below), divides))
        with ctx.focus():
            ctx.left()
            ctx.exact(ctx.symm(above))


@fta.theorem
def primeb_of_prime() -> Prop:
    return ForAll(p, prime(p) >> Eq(primeb(p), one))


@fta.proof(primeb_of_prime)
def _prove_primeb_of_prime(ctx: ProofContext) -> None:
    p0 = ctx.intro()
    hp = ctx.intro()
    yes, no = ctx.cases(_spec(ctx, primeb_cases, p0))
    with ctx.focus():
        ctx.exact(ctx.and_left(yes))
    with ctx.focus():
        _absurd(ctx, ctx.mp(ctx.and_right(no), hp))


@fta.theorem
def primeb_of_not_prime() -> Prop:
    return ForAll(p, ~prime(p) >> Eq(primeb(p), zero))


@fta.proof(primeb_of_not_prime)
def _prove_primeb_of_not_prime(ctx: ProofContext) -> None:
    p0 = ctx.intro()
    hp = ctx.intro()
    yes, no = ctx.cases(_spec(ctx, primeb_cases, p0))
    with ctx.focus():
        _absurd(ctx, ctx.mp(hp, ctx.and_right(yes)))
    with ctx.focus():
        ctx.exact(ctx.and_left(no))


# --- the factors ------------------------------------------------------------------------------------------


@fta.theorem
def fac_of_prime() -> Prop:
    return ForAll([n, i], prime(i) >> Eq(fac(n, i), power(i, val(i, n))))


@fta.proof(fac_of_prime)
def _prove_fac_of_prime(ctx: ProofContext) -> None:
    n0, i0 = ctx.intro(), ctx.intro()
    ctx.rewrite(_spec(ctx, fac, n0, i0))
    ctx.rewrite(ctx.mp(_spec(ctx, primeb_of_prime, i0), ctx.intro()))
    ctx.exact(_spec(ctx, ite_succ, zero, power(i0, val(i0, n0)), one))


@fta.theorem
def fac_of_not_prime() -> Prop:
    return ForAll([n, i], ~prime(i) >> Eq(fac(n, i), one))


@fta.proof(fac_of_not_prime)
def _prove_fac_of_not_prime(ctx: ProofContext) -> None:
    n0, i0 = ctx.intro(), ctx.intro()
    ctx.rewrite(_spec(ctx, fac, n0, i0))
    ctx.rewrite(ctx.mp(_spec(ctx, primeb_of_not_prime, i0), ctx.intro()))
    ctx.exact(_spec(ctx, ite_zero, power(i0, val(i0, n0)), one))


@fta.theorem
def val_self() -> Prop:
    return ForAll(p, prime(p) >> Eq(val(p, p), one))


@fta.proof(val_self)
def _prove_val_self(ctx: ProofContext) -> None:
    p0 = ctx.intro()
    hp = ctx.intro()
    two_le = ctx.and_left(hp)
    p_ne = _ne_zero(ctx, p0, two_le)
    one_power = ctx.symm(_spec(ctx, pow_one, p0))  # p = p^1, only on the left of the bar
    divides = ctx.subst(one_power, _spec(ctx, dvd_refl, p0), (z, dvd(z, p0)))  # p^1 | p
    not_more = ctx.have(~dvd(power(p0, succ(one)), p0))
    with ctx.focus():  # p^2 = p·p ≤ p, but 2p ≤ p·p, so p + p ≤ p and p = 0
        h = ctx.intro()
        square = ctx.trans(
            _spec(ctx, pow_succ, p0, one), ctx.congr(_spec(ctx, pow_one, p0), (z, mul(z, p0)))
        )
        at_most = ctx.subst(
            square, ctx.mp(ctx.mp(_spec(ctx, le_of_dvd, power(p0, succ(one)), p0), p_ne), h)
        )
        double = ctx.mp(_spec(ctx, mul_le_mul_left, p0, two, p0), two_le)  # p·2 ≤ p·p
        double = ctx.mp(
            ctx.mp(_spec(ctx, le_trans, mul(p0, two), mul(p0, p0), p0), double), at_most
        )
        w0, hw = ctx.obtain(double)  # p·2 + w = p
        both = _chain(
            ctx,
            prove_equal(ctx, add(p0, add(p0, w0)), add(mul(p0, two), w0)),
            hw,
            prove_equal(ctx, p0, add(p0, zero)),
        )  # p + (p + w) = p + 0
        rest = ctx.mp(_spec(ctx, add_left_cancel, p0, add(p0, w0), zero), both)
        ctx.exact(ctx.mp(p_ne, ctx.mp(_spec(ctx, add_eq_zero_left, p0, w0), rest)))
    unique = _spec(ctx, val_unique, p0, p0, one)
    ctx.exact(ctx.mp(ctx.mp(ctx.mp(ctx.mp(unique, p_ne), two_le), divides), not_more))


@fta.theorem
def val_prime_ne() -> Prop:
    """Distinct primes: v_q(p) = 0."""
    return ForAll([q, p], prime(q) >> (prime(p) >> (Ne(q, p) >> Eq(val(q, p), zero))))


@fta.proof(val_prime_ne)
def _prove_val_prime_ne(ctx: ProofContext) -> None:
    q0, p0 = ctx.intro(), ctx.intro()
    hq, hp, differ = ctx.intro(), ctx.intro(), ctx.intro()
    not_dvd = ctx.have(~dvd(q0, p0))
    with ctx.focus():
        h = ctx.intro()
        unit, whole = ctx.cases(ctx.mp(ctx.spec(ctx.and_right(hp), q0), h))
        with ctx.focus():  # q = 1 against 2 ≤ q
            ctx.exact(_not_two_le_one(ctx, ctx.subst(unit, ctx.and_left(hq))))
        with ctx.focus():
            ctx.exact(ctx.mp(differ, whole))
    ctx.exact(ctx.mp(_spec(ctx, val_eq_zero_of_not_dvd, q0, p0), not_dvd))


def _prime_ne_zero(ctx: ProofContext, p0: Term, hp: Fact) -> Fact:
    return _ne_zero(ctx, p0, ctx.and_left(hp))


@fta.theorem
def fac_mul_ne() -> Prop:
    """For a prime p, m ≠ 0 and k ≠ p: fac(p·m, k) = fac(m, k)."""
    return ForAll(
        [p, m, k],
        prime(p) >> (Ne(m, zero) >> (Ne(k, p) >> Eq(fac(mul(p, m), k), fac(m, k)))),
    )


@fta.proof(fac_mul_ne)
def _prove_fac_mul_ne(ctx: ProofContext) -> None:
    p0, m0, k0 = ctx.intro(), ctx.intro(), ctx.intro()
    hp, hm, differ = ctx.intro(), ctx.intro(), ctx.intro()
    yes, no = ctx.cases(_spec(ctx, primeb_cases, k0))
    with ctx.focus():  # k prime: v_k(p·m) = v_k(p) + v_k(m) = v_k(m)
        hk = ctx.and_right(yes)
        ctx.rewrite(ctx.mp(_spec(ctx, fac_of_prime, mul(p0, m0), k0), hk))
        ctx.rewrite(ctx.mp(_spec(ctx, fac_of_prime, m0, k0), hk))
        split = _spec(ctx, val_mul, k0, p0, m0)
        ctx.rewrite(ctx.mp(ctx.mp(ctx.mp(split, hk), _prime_ne_zero(ctx, p0, hp)), hm))
        zero_part = ctx.mp(ctx.mp(ctx.mp(_spec(ctx, val_prime_ne, k0, p0), hk), hp), differ)
        ctx.rewrite(zero_part)
        ctx.rewrite(_spec(ctx, zero_add, val(k0, m0)))
        ctx.rfl()
    with ctx.focus():
        hk = ctx.and_right(no)
        ctx.rewrite(ctx.mp(_spec(ctx, fac_of_not_prime, mul(p0, m0), k0), hk))
        ctx.rewrite(ctx.mp(_spec(ctx, fac_of_not_prime, m0, k0), hk))
        ctx.rfl()


@fta.theorem
def fac_mul_self() -> Prop:
    """For a prime p and m ≠ 0: fac(p·m, p) = fac(m, p)·p."""
    return ForAll([p, m], prime(p) >> (Ne(m, zero) >> Eq(fac(mul(p, m), p), mul(fac(m, p), p))))


@fta.proof(fac_mul_self)
def _prove_fac_mul_self(ctx: ProofContext) -> None:
    p0, m0 = ctx.intro(), ctx.intro()
    hp, hm = ctx.intro(), ctx.intro()
    ctx.rewrite(ctx.mp(_spec(ctx, fac_of_prime, mul(p0, m0), p0), hp))
    ctx.rewrite(ctx.mp(_spec(ctx, fac_of_prime, m0, p0), hp))
    split = _spec(ctx, val_mul, p0, p0, m0)
    ctx.rewrite(ctx.mp(ctx.mp(ctx.mp(split, hp), _prime_ne_zero(ctx, p0, hp)), hm))
    ctx.rewrite(ctx.mp(_spec(ctx, val_self, p0), hp))
    ctx.rewrite(_spec(ctx, pow_add, p0, one, val(p0, m0)))
    ctx.rewrite(_spec(ctx, pow_one, p0))
    _ring(ctx)


@fta.theorem
def fac_large() -> Prop:
    """Indices beyond m contribute 1: m ≠ 0 → m < i → fac(m, i) = 1."""
    return ForAll([m, i], Ne(m, zero) >> (lt(m, i) >> Eq(fac(m, i), one)))


@fta.proof(fac_large)
def _prove_fac_large(ctx: ProofContext) -> None:
    m0, i0 = ctx.intro(), ctx.intro()
    hm, beyond = ctx.intro(), ctx.intro()
    yes, no = ctx.cases(_spec(ctx, primeb_cases, i0))
    with ctx.focus():  # i ∤ m since i > m, so v_i(m) = 0
        ctx.rewrite(ctx.mp(_spec(ctx, fac_of_prime, m0, i0), ctx.and_right(yes)))
        not_dvd = ctx.have(~dvd(i0, m0))
        with ctx.focus():
            h = ctx.intro()
            bound = ctx.mp(ctx.mp(_spec(ctx, le_of_dvd, i0, m0), hm), h)
            looped = ctx.mp(ctx.mp(_spec(ctx, lt_of_lt_of_le, m0, i0, m0), beyond), bound)
            ctx.exact(ctx.mp(_spec(ctx, lt_irrefl, m0), looped))
        ctx.rewrite(ctx.mp(_spec(ctx, val_eq_zero_of_not_dvd, i0, m0), not_dvd))
        ctx.exact(_spec(ctx, pow_zero, i0))
    with ctx.focus():
        ctx.exact(ctx.mp(_spec(ctx, fac_of_not_prime, m0, i0), ctx.and_right(no)))


# --- the product -----------------------------------------------------------------------------------------


@fta.theorem
def fprod_mul_le() -> Prop:
    """Below p the factor p·m changes nothing: k ≤ p → fprod(p·m, k) = fprod(m, k)."""
    return ForAll(
        [p, m, k],
        prime(p) >> (Ne(m, zero) >> (le(k, p) >> Eq(fprod(mul(p, m), k), fprod(m, k)))),
    )


@fta.proof(fprod_mul_le)
def _prove_fprod_mul_le(ctx: ProofContext) -> None:
    p0, m0 = ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():
        for _ in range(3):
            ctx.intro()
        ctx.rewrite(_spec(ctx, fprod_zero, mul(p0, m0)))
        ctx.rewrite(_spec(ctx, fprod_zero, m0))
        ctx.rfl()
    with ctx.focus():
        k0 = ctx.intro()
        ih = ctx.intro()
        hp, hm, at_most = ctx.intro(), ctx.intro(), ctx.intro()  # S k ≤ p
        k_le = ctx.mp(
            ctx.mp(_spec(ctx, le_trans, k0, succ(k0), p0), _spec(ctx, le_succ, k0)), at_most
        )
        ctx.rewrite(_spec(ctx, fprod_succ, mul(p0, m0), k0))
        ctx.rewrite(_spec(ctx, fprod_succ, m0, k0))
        ctx.rewrite(ctx.mp(ctx.mp(ctx.mp(ih, hp), hm), k_le))
        differ = ctx.have(Ne(k0, p0))
        with ctx.focus():
            h = ctx.intro()
            ctx.exact(ctx.mp(_spec(ctx, lt_irrefl, p0), ctx.subst(h, at_most)))
        ctx.rewrite(ctx.mp(ctx.mp(ctx.mp(_spec(ctx, fac_mul_ne, p0, m0, k0), hp), hm), differ))
        ctx.rfl()


@fta.theorem
def fprod_mul_lt() -> Prop:
    """Past p the factor p·m adds one p: p < k → fprod(p·m, k) = fprod(m, k)·p."""
    return ForAll(
        [p, m, k],
        prime(p) >> (Ne(m, zero) >> (lt(p, k) >> Eq(fprod(mul(p, m), k), mul(fprod(m, k), p)))),
    )


@fta.proof(fprod_mul_lt)
def _prove_fprod_mul_lt(ctx: ProofContext) -> None:
    p0, m0 = ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():  # p < 0 is impossible
        for _ in range(2):
            ctx.intro()
        _absurd(ctx, ctx.mp(_spec(ctx, not_succ_le_zero, p0), ctx.intro()))
    with ctx.focus():
        k0 = ctx.intro()
        ih = ctx.intro()
        hp, hm, below = ctx.intro(), ctx.intro(), ctx.intro()  # S p ≤ S k
        p_le_k = ctx.mp(_spec(ctx, le_of_succ_le_succ, p0, k0), below)
        smaller, same = ctx.cases(ctx.mp(_spec(ctx, le_lt_or_eq, p0, k0), p_le_k))
        with ctx.focus():  # p < k: the new factor is unchanged
            ctx.rewrite(_spec(ctx, fprod_succ, mul(p0, m0), k0))
            ctx.rewrite(_spec(ctx, fprod_succ, m0, k0))
            ctx.rewrite(ctx.mp(ctx.mp(ctx.mp(ih, hp), hm), smaller))
            differ = ctx.have(Ne(k0, p0))
            with ctx.focus():
                h = ctx.intro()
                ctx.exact(ctx.mp(_spec(ctx, lt_irrefl, p0), ctx.subst(h, smaller)))
            ctx.rewrite(ctx.mp(ctx.mp(ctx.mp(_spec(ctx, fac_mul_ne, p0, m0, k0), hp), hm), differ))
            _ring(ctx)
        with ctx.focus():  # k = p: the factor at p gains one p
            ctx.rewrite(same, reverse=True)
            ctx.rewrite(_spec(ctx, fprod_succ, mul(p0, m0), p0))
            ctx.rewrite(_spec(ctx, fprod_succ, m0, p0))
            earlier = _spec(ctx, fprod_mul_le, p0, m0, p0)
            ctx.rewrite(ctx.mp(ctx.mp(ctx.mp(earlier, hp), hm), _spec(ctx, le_refl, p0)))
            ctx.rewrite(ctx.mp(ctx.mp(_spec(ctx, fac_mul_self, p0, m0), hp), hm))
            _ring(ctx)


@fta.theorem
def fprod_extend() -> Prop:
    """Extending the range past m adds only factors 1."""
    return ForAll([m, k], Ne(m, zero) >> Eq(fprod(m, add(succ(m), k)), fprod(m, succ(m))))


@fta.proof(fprod_extend)
def _prove_fprod_extend(ctx: ProofContext) -> None:
    m0 = ctx.intro()
    ctx.induction()
    with ctx.focus():
        ctx.intro()
        ctx.rewrite(_spec(ctx, add_zero, succ(m0)))
        ctx.rfl()
    with ctx.focus():
        k0 = ctx.intro()
        ih = ctx.intro()
        hm = ctx.intro()
        top = add(succ(m0), k0)
        ctx.rewrite(_spec(ctx, add_succ, succ(m0), k0))
        ctx.rewrite(_spec(ctx, fprod_succ, m0, top))
        ctx.rewrite(ctx.mp(ih, hm))
        beyond = ctx.have(lt(m0, top))
        with ctx.focus():
            ctx.exists(k0)
            ctx.rfl()
        ctx.rewrite(ctx.mp(ctx.mp(_spec(ctx, fac_large, m0, top), hm), beyond))
        ctx.exact(_spec(ctx, mul_one, fprod(m0, succ(m0))))


@fta.theorem
def fprod_one() -> Prop:
    return Eq(fprod(one, succ(one)), one)


@fta.proof(fprod_one)
def _prove_fprod_one(ctx: ProofContext) -> None:
    ctx.rewrite(_spec(ctx, fprod_succ, one, one))
    ctx.rewrite(_spec(ctx, fprod_succ, one, zero))
    ctx.rewrite(_spec(ctx, fprod_zero, one))
    for index, rule in ((zero, primeb_zero), (one, primeb_one)):
        ctx.rewrite(_spec(ctx, fac, one, index))
        ctx.rewrite(ctx.thm(rule))
        ctx.rewrite(_spec(ctx, ite_zero, power(index, val(index, one)), one))
    ctx.norm_num()


@fta.theorem
def factorization() -> Prop:
    """Existence: n ≠ 0 → Π_{i ≤ n} fac(n, i) = n."""
    return ForAll(n, Ne(n, zero) >> Eq(fprod(n, succ(n)), n))


@fta.proof(factorization)
def _prove_factorization(ctx: ProofContext) -> None:
    motive = Ne(z, zero) >> Eq(fprod(z, succ(z)), z)
    ctx.apply(ctx.thm(strong_induction, {P: ((z,), motive)}))
    n0 = ctx.intro()
    ih = ctx.intro()  # ∀m. m < n → m ≠ 0 → fprod(m, S m) = m
    ctx.intro()
    small, large = ctx.cases(_spec(ctx, lt_or_ge, n0, two))
    with ctx.focus():  # n = 0 contradicts n ≠ 0; n = 1 is fprod_one
        count = ctx.interval_cases(small)
        with ctx.focus():
            ctx.decide()  # the copy 0 ≠ 0 of the hypothesis is false
        if count == 2:
            with ctx.focus():
                ctx.exact(ctx.thm(fprod_one))
    with ctx.focus():  # n = p·m with p prime
        p0, hp = ctx.obtain(ctx.mp(_spec(ctx, exists_prime_dvd, n0), large))
        is_prime = ctx.and_left(hp)
        m0, hm = ctx.obtain(ctx.and_right(hp))  # p·m = n
        d0, hd = ctx.obtain(ctx.and_left(is_prime))  # 2 + d = p
        n_ne = _ne_zero(ctx, n0, large)
        m_ne = ctx.have(Ne(m0, zero))
        with ctx.focus():
            h = ctx.intro()
            n_zero = _chain(
                ctx,
                ctx.symm(hm),
                ctx.congr(h, (z, mul(p0, z))),
                prove_equal(ctx, mul(p0, zero), zero),
            )
            ctx.exact(ctx.mp(n_ne, n_zero))
        j0, hj = succ_of_ne_zero(ctx, m0, m_ne)  # m = S j
        # m < n:  S m + (j + d·m) = (2 + d)·m = p·m = n
        m_lt = ctx.have(lt(m0, n0))
        with ctx.focus():
            ctx.exists(add(j0, mul(d0, m0)))
            ctx.exact(
                _chain(
                    ctx,
                    ctx.congr(hj, (z, add(succ(z), add(j0, mul(d0, z))))),
                    prove_equal(
                        ctx,
                        add(succ(succ(j0)), add(j0, mul(d0, succ(j0)))),
                        mul(add(two, d0), succ(j0)),
                    ),
                    ctx.congr(ctx.symm(hj), (z, mul(add(two, d0), z))),
                    ctx.congr(hd, (z, mul(z, m0))),
                    hm,
                )
            )
        smaller = ctx.mp(ctx.mp(ctx.spec(ih, m0), m_lt), m_ne)  # fprod(m, S m) = m
        # p < S(p·m): p ≤ p·m
        p_lt = ctx.have(lt(p0, succ(mul(p0, m0))))
        with ctx.focus():
            ctx.exists(mul(p0, j0))
            ctx.exact(
                _chain(
                    ctx,
                    prove_equal(ctx, add(succ(p0), mul(p0, j0)), succ(mul(p0, succ(j0)))),
                    ctx.congr(ctx.symm(hj), (z, succ(mul(p0, z)))),
                )
            )
        # S(p·m) = S m + (1 + d)·m
        stretch = _chain(
            ctx,
            prove_equal(ctx, add(succ(m0), mul(add(one, d0), m0)), succ(mul(add(two, d0), m0))),
            ctx.congr(hd, (z, succ(mul(z, m0)))),
        )
        extended = ctx.mp(_spec(ctx, fprod_extend, m0, mul(add(one, d0), m0)), m_ne)
        extended = ctx.subst(stretch, extended)  # fprod(m, S(p·m)) = fprod(m, S m)
        split = _spec(ctx, fprod_mul_lt, p0, m0, succ(mul(p0, m0)))
        split = ctx.mp(ctx.mp(ctx.mp(split, is_prime), m_ne), p_lt)
        total = _chain(
            ctx,
            split,  # fprod(p·m, S(p·m)) = fprod(m, S(p·m))·p
            ctx.congr(extended, (z, mul(z, p0))),
            ctx.congr(smaller, (z, mul(z, p0))),
            prove_equal(ctx, mul(m0, p0), mul(p0, m0)),
        )
        ctx.rewrite(hm, reverse=True)
        ctx.exact(total)


@fta.theorem
def val_pow_self() -> Prop:
    """For a prime p: v_p(p^k) = k."""
    return ForAll([p, k], prime(p) >> Eq(val(p, power(p, k)), k))


@fta.proof(val_pow_self)
def _prove_val_pow_self(ctx: ProofContext) -> None:
    p0 = ctx.intro()
    ctx.induction()
    with ctx.focus():  # v_p(1) = 0
        hp = ctx.intro()
        ctx.rewrite(_spec(ctx, pow_zero, p0))
        ctx.exact(ctx.mp(_spec(ctx, val_one, p0), ctx.and_left(hp)))
    with ctx.focus():  # v_p(p^k · p) = v_p(p^k) + v_p(p) = k + 1
        k0 = ctx.intro()
        ih = ctx.intro()
        hp = ctx.intro()
        p_ne = _prime_ne_zero(ctx, p0, hp)
        big_ne = ctx.mp(_spec(ctx, pow_ne_zero, p0, k0), p_ne)
        ctx.rewrite(_spec(ctx, pow_succ, p0, k0))
        split = _spec(ctx, val_mul, p0, power(p0, k0), p0)
        ctx.rewrite(ctx.mp(ctx.mp(ctx.mp(split, hp), big_ne), p_ne))
        ctx.rewrite(ctx.mp(ih, hp))
        ctx.rewrite(ctx.mp(_spec(ctx, val_self, p0), hp))
        _ring(ctx)


@fta.theorem
def fprod_congr() -> Prop:
    """Equal multiplicities give equal products."""
    a, b = Var("a", Nat), Var("b", Nat)
    return ForAll(
        [a, b],
        ForAll(p, prime(p) >> Eq(val(p, a), val(p, b))) >> ForAll(k, Eq(fprod(a, k), fprod(b, k))),
    )


@fta.proof(fprod_congr)
def _prove_fprod_congr(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    same = ctx.intro()
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(_spec(ctx, fprod_zero, a0))
        ctx.rewrite(_spec(ctx, fprod_zero, b0))
        ctx.rfl()
    with ctx.focus():
        k0 = ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(_spec(ctx, fprod_succ, a0, k0))
        ctx.rewrite(_spec(ctx, fprod_succ, b0, k0))
        ctx.rewrite(ih)
        yes, no = ctx.cases(_spec(ctx, primeb_cases, k0))
        with ctx.focus():
            hk = ctx.and_right(yes)
            ctx.rewrite(ctx.mp(_spec(ctx, fac_of_prime, a0, k0), hk))
            ctx.rewrite(ctx.mp(_spec(ctx, fac_of_prime, b0, k0), hk))
            ctx.rewrite(ctx.mp(ctx.spec(same, k0), hk))
            ctx.rfl()
        with ctx.focus():
            hk = ctx.and_right(no)
            ctx.rewrite(ctx.mp(_spec(ctx, fac_of_not_prime, a0, k0), hk))
            ctx.rewrite(ctx.mp(_spec(ctx, fac_of_not_prime, b0, k0), hk))
            ctx.rfl()


@fta.theorem
def eq_of_val_eq() -> Prop:
    """Uniqueness: nonzero numbers with the same exponent of every prime are equal."""
    a, b = Var("a", Nat), Var("b", Nat)
    return ForAll(
        [a, b],
        Ne(a, zero)
        >> (Ne(b, zero) >> (ForAll(p, prime(p) >> Eq(val(p, a), val(p, b))) >> Eq(a, b))),
    )


@fta.proof(eq_of_val_eq)
def _prove_eq_of_val_eq(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    a_ne, b_ne, same = ctx.intro(), ctx.intro(), ctx.intro()
    top = add(succ(a0), b0)
    swap = prove_equal(ctx, top, add(succ(b0), a0))
    a_ext = ctx.mp(_spec(ctx, fprod_extend, a0, b0), a_ne)  # fprod(a, top) = fprod(a, S a)
    b_ext = ctx.mp(_spec(ctx, fprod_extend, b0, a0), b_ne)  # fprod(b, S b + a) = fprod(b, S b)
    ctx.exact(
        _chain(
            ctx,
            ctx.symm(ctx.mp(_spec(ctx, factorization, a0), a_ne)),
            ctx.symm(a_ext),
            ctx.spec(ctx.mp(_spec(ctx, fprod_congr, a0, b0), same), top),
            ctx.congr(swap, (z, fprod(b0, z))),
            b_ext,
            ctx.mp(_spec(ctx, factorization, b0), b_ne),
        )
    )
