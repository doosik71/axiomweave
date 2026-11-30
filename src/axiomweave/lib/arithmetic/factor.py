"""The standard theory `arith.factor`: the multiplicity of a prime (language-spec §14.16).

`val(p, n)` is the exponent of p in n, the largest j with p^j ∣ n. Like `gcd`
it is a bounded search (primitive recursion cannot divide n by p repeatedly):
`vmax(p, n, k)` is the largest j ≤ k with p^j ∣ n, and `val(p, n) = vmax(p, n, n)`,
which suffices because j < p^j ≤ n for 2 ≤ p and n ≠ 0.

`val_unique` characterizes the multiplicity, and `val_mul` shows that it is
additive for a prime p: v_p(a·b) = v_p(a) + v_p(b). That is the uniqueness half of
the fundamental theorem of arithmetic: the exponents of a factorization are
determined by n.
"""

from axiomweave import Eq, ForAll, Ne, Prop, Term, Theory, Var
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.language.ring import prove_equal
from axiomweave.lib.arithmetic.divisibility import (
    dvd,
    dvd_mul_right,
    dvd_trans,
    le_of_dvd,
    mul_eq_zero,
    mul_left_cancel,
    one_dvd,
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
)
from axiomweave.lib.arithmetic.number import number
from axiomweave.lib.arithmetic.order import (
    le,
    le_antisymm,
    le_lt_or_eq,
    le_of_lt,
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
from axiomweave.lib.arithmetic.peano import Nat, add, mul, numeral, succ, succ_ne_zero, zero
from axiomweave.lib.arithmetic.prime import dvd_or_not_dvd, prime, prime_dvd_mul

factor = Theory("arith.factor", imports=[number])

one, two = numeral(1), numeral(2)
a, b, j, k, m, n, p, z = (Var(name, Nat) for name in ("a", "b", "j", "k", "m", "n", "p", "z"))

vmax = factor.define_rec(
    "vmax",
    [Nat, Nat],
    Nat,
    zero=lambda p, n: zero,
    succ=lambda p, n, k, rec: ite(dvdb(power(p, succ(k)), n), succ(k), rec),
)
val = factor.define("val", [Nat, Nat], Nat, lambda p, n: vmax(p, n, n))


def _spec(ctx: ProofContext, decl: object, *terms: Term) -> Fact:
    return ctx.spec(ctx.thm(decl), *terms)


def _absurd(ctx: ProofContext, bottom: Fact) -> None:
    ctx.exact(ctx.absurd(bottom, ctx.goals[0].target))


def _chain(ctx: ProofContext, *facts: Fact) -> Fact:
    result = facts[0]
    for fact in facts[1:]:
        result = ctx.trans(result, fact)
    return result


# --- powers ---------------------------------------------------------------------------------------


@factor.theorem
def pow_dvd_pow() -> Prop:
    return ForAll([m, a, b], le(a, b) >> dvd(power(m, a), power(m, b)))


@factor.proof(pow_dvd_pow)
def _prove_pow_dvd_pow(ctx: ProofContext) -> None:
    m0, a0, _ = ctx.intro(), ctx.intro(), ctx.intro()
    k0, hk = ctx.obtain(ctx.intro())  # a + k = b
    ctx.rewrite(hk, reverse=True)
    ctx.rewrite(_spec(ctx, pow_add, m0, a0, k0))
    ctx.exact(_spec(ctx, dvd_mul_right, power(m0, a0), power(m0, k0)))


@factor.theorem
def pow_ne_zero() -> Prop:
    return ForAll([m, k], Ne(m, zero) >> Ne(power(m, k), zero))


@factor.proof(pow_ne_zero)
def _prove_pow_ne_zero(ctx: ProofContext) -> None:
    m0 = ctx.intro()
    ctx.induction()
    with ctx.focus():  # m^0 = 1 ≠ 0
        ctx.intro()
        ctx.rewrite(_spec(ctx, pow_zero, m0))
        ctx.norm_num()
    with ctx.focus():  # m^(k+1) = m^k · m and neither factor is 0
        k0 = ctx.intro()
        ih = ctx.intro()
        nonzero = ctx.intro()
        ctx.rewrite(_spec(ctx, pow_succ, m0, k0))
        h = ctx.intro()
        first, second = ctx.cases(ctx.mp(_spec(ctx, mul_eq_zero, power(m0, k0), m0), h))
        with ctx.focus():
            ctx.exact(ctx.mp(ctx.mp(ih, nonzero), first))
        with ctx.focus():
            ctx.exact(ctx.mp(nonzero, second))


@factor.theorem
def lt_pow_self() -> Prop:
    """2 ≤ p → j < p^j."""
    return ForAll([p, j], le(two, p) >> lt(j, power(p, j)))


@factor.proof(lt_pow_self)
def _prove_lt_pow_self(ctx: ProofContext) -> None:
    p0 = ctx.intro()
    ctx.induction()
    with ctx.focus():  # 0 < p^0 = 1
        ctx.intro()
        ctx.rewrite(_spec(ctx, pow_zero, p0))
        ctx.decide()
    with ctx.focus():
        j0 = ctx.intro()
        ih = ctx.intro()
        two_le = ctx.intro()
        k0, hk = ctx.obtain(ctx.mp(ih, two_le))  # S(j) + k = p^j
        d0, hd = ctx.obtain(two_le)  # 2 + d = p
        ctx.rewrite(_spec(ctx, pow_succ, p0, j0))  # goal: S(S j) ≤ p^j · p
        big = power(p0, j0)
        ctx.exists(add(j0, add(mul(two, k0), mul(big, d0))))
        ctx.exact(
            ctx.symm(
                _chain(
                    ctx,
                    ctx.congr(ctx.symm(hd), (z, mul(big, z))),  # P·p = P·(2 + d)
                    prove_equal(ctx, mul(big, add(two, d0)), add(mul(two, big), mul(big, d0))),
                    ctx.congr(ctx.symm(hk), (z, add(mul(two, z), mul(big, d0)))),
                    prove_equal(
                        ctx,
                        add(mul(two, add(succ(j0), k0)), mul(big, d0)),
                        add(succ(succ(j0)), add(j0, add(mul(two, k0), mul(big, d0)))),
                    ),
                )
            )
        )


# --- the bounded search ---------------------------------------------------------------------------


@factor.theorem
def vmax_zero() -> Prop:
    return ForAll([p, n], Eq(vmax(p, n, zero), zero))


@factor.proof(vmax_zero)
def _prove_vmax_zero(ctx: ProofContext) -> None:
    ctx.exact(ctx.and_left(ctx.thm(vmax)))


@factor.theorem
def vmax_succ() -> Prop:
    return ForAll(
        [p, n, k],
        Eq(vmax(p, n, succ(k)), ite(dvdb(power(p, succ(k)), n), succ(k), vmax(p, n, k))),
    )


@factor.proof(vmax_succ)
def _prove_vmax_succ(ctx: ProofContext) -> None:
    ctx.exact(ctx.and_right(ctx.thm(vmax)))


@factor.theorem
def vmax_succ_of_dvd() -> Prop:
    return ForAll([p, n, k], dvd(power(p, succ(k)), n) >> Eq(vmax(p, n, succ(k)), succ(k)))


@factor.proof(vmax_succ_of_dvd)
def _prove_vmax_succ_of_dvd(ctx: ProofContext) -> None:
    p0, n0, k0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.rewrite(_spec(ctx, vmax_succ, p0, n0, k0))
    ctx.rewrite(ctx.mp(_spec(ctx, dvdb_of_dvd, power(p0, succ(k0)), n0), ctx.intro()))
    ctx.exact(_spec(ctx, ite_succ, zero, succ(k0), vmax(p0, n0, k0)))


@factor.theorem
def vmax_succ_of_not_dvd() -> Prop:
    return ForAll([p, n, k], ~dvd(power(p, succ(k)), n) >> Eq(vmax(p, n, succ(k)), vmax(p, n, k)))


@factor.proof(vmax_succ_of_not_dvd)
def _prove_vmax_succ_of_not_dvd(ctx: ProofContext) -> None:
    p0, n0, k0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.rewrite(_spec(ctx, vmax_succ, p0, n0, k0))
    ctx.rewrite(ctx.mp(_spec(ctx, dvdb_of_not_dvd, power(p0, succ(k0)), n0), ctx.intro()))
    ctx.exact(_spec(ctx, ite_zero, succ(k0), vmax(p0, n0, k0)))


@factor.theorem
def pow_vmax_dvd() -> Prop:
    return ForAll([p, n, k], dvd(power(p, vmax(p, n, k)), n))


@factor.proof(pow_vmax_dvd)
def _prove_pow_vmax_dvd(ctx: ProofContext) -> None:
    p0, n0 = ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():  # p^0 = 1 divides n
        ctx.rewrite(_spec(ctx, vmax_zero, p0, n0))
        ctx.rewrite(_spec(ctx, pow_zero, p0))
        ctx.exact(_spec(ctx, one_dvd, n0))
    with ctx.focus():
        k0 = ctx.intro()
        ih = ctx.intro()
        yes, no = ctx.cases(_spec(ctx, dvd_or_not_dvd, power(p0, succ(k0)), n0))
        with ctx.focus():
            ctx.rewrite(ctx.mp(_spec(ctx, vmax_succ_of_dvd, p0, n0, k0), yes))
            ctx.exact(yes)
        with ctx.focus():
            ctx.rewrite(ctx.mp(_spec(ctx, vmax_succ_of_not_dvd, p0, n0, k0), no))
            ctx.exact(ih)


@factor.theorem
def le_vmax() -> Prop:
    return ForAll([p, n, k, j], le(j, k) >> (dvd(power(p, j), n) >> le(j, vmax(p, n, k))))


@factor.proof(le_vmax)
def _prove_le_vmax(ctx: ProofContext) -> None:
    p0, n0 = ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():  # j ≤ 0 = vmax(p, n, 0)
        ctx.intro()
        at_most = ctx.intro()
        ctx.intro()
        ctx.rewrite(_spec(ctx, vmax_zero, p0, n0))
        ctx.exact(at_most)
    with ctx.focus():
        k0 = ctx.intro()
        ih = ctx.intro()
        j0 = ctx.intro()
        at_most, divides = ctx.intro(), ctx.intro()
        below, same = ctx.cases(ctx.mp(_spec(ctx, le_lt_or_eq, j0, succ(k0)), at_most))
        with ctx.focus():  # j ≤ k ≤ vmax(k), and vmax(S k) is S k or vmax(k)
            j_le_k = ctx.mp(_spec(ctx, le_of_succ_le_succ, j0, k0), below)
            bound = ctx.mp(ctx.mp(ctx.spec(ih, j0), j_le_k), divides)
            yes, no = ctx.cases(_spec(ctx, dvd_or_not_dvd, power(p0, succ(k0)), n0))
            with ctx.focus():
                ctx.rewrite(ctx.mp(_spec(ctx, vmax_succ_of_dvd, p0, n0, k0), yes))
                step = _spec(ctx, le_succ, k0)
                ctx.exact(ctx.mp(ctx.mp(_spec(ctx, le_trans, j0, k0, succ(k0)), j_le_k), step))
            with ctx.focus():
                ctx.rewrite(ctx.mp(_spec(ctx, vmax_succ_of_not_dvd, p0, n0, k0), no))
                ctx.exact(bound)
        with ctx.focus():  # j = S k: p^(S k) divides n, so vmax(S k) = S k
            found = ctx.subst(same, divides)
            ctx.rewrite(ctx.mp(_spec(ctx, vmax_succ_of_dvd, p0, n0, k0), found))
            ctx.rewrite(same)
            ctx.exact(_spec(ctx, le_refl, succ(k0)))


# --- the multiplicity ---------------------------------------------------------------------------------


@factor.theorem
def pow_val_dvd() -> Prop:
    return ForAll([p, n], dvd(power(p, val(p, n)), n))


@factor.proof(pow_val_dvd)
def _prove_pow_val_dvd(ctx: ProofContext) -> None:
    p0, n0 = ctx.intro(), ctx.intro()
    ctx.rewrite(_spec(ctx, val, p0, n0))
    ctx.exact(_spec(ctx, pow_vmax_dvd, p0, n0, n0))


@factor.theorem
def le_val() -> Prop:
    return ForAll(
        [p, n, j],
        Ne(n, zero) >> (le(two, p) >> (dvd(power(p, j), n) >> le(j, val(p, n)))),
    )


@factor.proof(le_val)
def _prove_le_val(ctx: ProofContext) -> None:
    p0, n0, j0 = ctx.intro(), ctx.intro(), ctx.intro()
    nonzero, two_le, divides = ctx.intro(), ctx.intro(), ctx.intro()
    small = ctx.mp(_spec(ctx, lt_pow_self, p0, j0), two_le)  # j < p^j
    bounded = ctx.mp(ctx.mp(_spec(ctx, le_of_dvd, power(p0, j0), n0), nonzero), divides)
    j_lt_n = ctx.mp(ctx.mp(_spec(ctx, lt_of_lt_of_le, j0, power(p0, j0), n0), small), bounded)
    j_le_n = ctx.mp(_spec(ctx, le_of_lt, j0, n0), j_lt_n)
    ctx.rewrite(_spec(ctx, val, p0, n0))
    ctx.exact(ctx.mp(ctx.mp(_spec(ctx, le_vmax, p0, n0, n0, j0), j_le_n), divides))


@factor.theorem
def not_pow_succ_val_dvd() -> Prop:
    return ForAll(
        [p, n],
        Ne(n, zero) >> (le(two, p) >> ~dvd(power(p, succ(val(p, n))), n)),
    )


@factor.proof(not_pow_succ_val_dvd)
def _prove_not_pow_succ_val_dvd(ctx: ProofContext) -> None:
    p0, n0 = ctx.intro(), ctx.intro()
    nonzero, two_le, divides = ctx.intro(), ctx.intro(), ctx.intro()
    v0 = val(p0, n0)
    too_big = ctx.mp(ctx.mp(ctx.mp(_spec(ctx, le_val, p0, n0, succ(v0)), nonzero), two_le), divides)
    ctx.exact(ctx.mp(_spec(ctx, lt_irrefl, v0), too_big))  # S(v) ≤ v is v < v


@factor.theorem
def val_unique() -> Prop:
    """p^j ∣ n and not p^(j+1) ∣ n determine j = v_p(n)."""
    return ForAll(
        [p, n, j],
        Ne(n, zero)
        >> (
            le(two, p) >> (dvd(power(p, j), n) >> (~dvd(power(p, succ(j)), n) >> Eq(val(p, n), j)))
        ),
    )


@factor.proof(val_unique)
def _prove_val_unique(ctx: ProofContext) -> None:
    p0, n0, j0 = ctx.intro(), ctx.intro(), ctx.intro()
    nonzero, two_le, divides, not_more = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    v0 = val(p0, n0)
    j_le = ctx.mp(ctx.mp(ctx.mp(_spec(ctx, le_val, p0, n0, j0), nonzero), two_le), divides)
    v_le = ctx.have(le(v0, j0))
    with ctx.focus():
        more, at_most = ctx.cases(_spec(ctx, lt_or_ge, j0, v0))
        with ctx.focus():  # j < v: p^(j+1) ∣ p^v ∣ n
            step = ctx.mp(_spec(ctx, pow_dvd_pow, p0, succ(j0), v0), more)
            chain = _spec(ctx, dvd_trans, power(p0, succ(j0)), power(p0, v0), n0)
            found = ctx.mp(ctx.mp(chain, step), _spec(ctx, pow_val_dvd, p0, n0))
            _absurd(ctx, ctx.mp(not_more, found))
        with ctx.focus():
            ctx.exact(at_most)
    ctx.exact(ctx.mp(ctx.mp(_spec(ctx, le_antisymm, v0, j0), v_le), j_le))


@factor.theorem
def dvd_of_val_pos() -> Prop:
    return ForAll([p, n], lt(zero, val(p, n)) >> dvd(p, n))


@factor.proof(dvd_of_val_pos)
def _prove_dvd_of_val_pos(ctx: ProofContext) -> None:
    p0, n0 = ctx.intro(), ctx.intro()
    positive = ctx.intro()  # 1 ≤ v
    v0 = val(p0, n0)
    step = ctx.mp(_spec(ctx, pow_dvd_pow, p0, one, v0), positive)  # p^1 ∣ p^v
    step = ctx.subst(_spec(ctx, pow_one, p0), step)  # p ∣ p^v
    chain = _spec(ctx, dvd_trans, p0, power(p0, v0), n0)
    ctx.exact(ctx.mp(ctx.mp(chain, step), _spec(ctx, pow_val_dvd, p0, n0)))


@factor.theorem
def val_eq_zero_of_not_dvd() -> Prop:
    return ForAll([p, n], ~dvd(p, n) >> Eq(val(p, n), zero))


@factor.proof(val_eq_zero_of_not_dvd)
def _prove_val_eq_zero_of_not_dvd(ctx: ProofContext) -> None:
    p0, n0 = ctx.intro(), ctx.intro()
    not_dvd = ctx.intro()
    at_zero, positive = ctx.cases(_spec(ctx, eq_zero_or_pos, val(p0, n0)))
    with ctx.focus():
        ctx.exact(at_zero)
    with ctx.focus():
        _absurd(ctx, ctx.mp(not_dvd, ctx.mp(_spec(ctx, dvd_of_val_pos, p0, n0), positive)))


@factor.theorem
def val_one() -> Prop:
    return ForAll(p, le(two, p) >> Eq(val(p, one), zero))


@factor.proof(val_one)
def _prove_val_one(ctx: ProofContext) -> None:
    p0 = ctx.intro()
    two_le = ctx.intro()
    not_dvd = ctx.have(~dvd(p0, one))
    with ctx.focus():
        divides = ctx.intro()
        one_ne = _spec(ctx, succ_ne_zero, zero)
        p_le_one = ctx.mp(ctx.mp(_spec(ctx, le_of_dvd, p0, one), one_ne), divides)
        two_le_one = ctx.mp(ctx.mp(_spec(ctx, le_trans, two, p0, one), two_le), p_le_one)
        one_le_zero = ctx.mp(_spec(ctx, le_of_succ_le_succ, one, zero), two_le_one)
        ctx.exact(ctx.mp(_spec(ctx, not_succ_le_zero, zero), one_le_zero))
    ctx.exact(ctx.mp(_spec(ctx, val_eq_zero_of_not_dvd, p0, one), not_dvd))


def _cofactor(
    ctx: ProofContext, p0: Term, x0: Term, nonzero: Fact, two_le: Fact
) -> tuple[Term, Fact, Fact]:
    """x = p^v·c with p ∤ c, for v = v_p(x): returns c, p^v·c = x and ¬ p ∣ c."""
    v0 = val(p0, x0)
    c0, hc = ctx.obtain(_spec(ctx, pow_val_dvd, p0, x0))  # p^v·c = x
    not_dvd = ctx.have(~dvd(p0, c0))
    with ctx.focus():  # p ∣ c would give p^(v+1) = p^v·p ∣ p^v·c = x
        t0, ht = ctx.obtain(ctx.intro())  # p·t = c
        more = ctx.have(dvd(power(p0, succ(v0)), x0))
        with ctx.focus():
            ctx.rewrite(_spec(ctx, pow_succ, p0, v0))
            ctx.exists(t0)
            ctx.exact(
                _chain(
                    ctx,
                    prove_equal(
                        ctx,
                        mul(mul(power(p0, v0), p0), t0),
                        mul(power(p0, v0), mul(p0, t0)),
                    ),
                    ctx.congr(ht, (z, mul(power(p0, v0), z))),
                    hc,
                )
            )
        rule = _spec(ctx, not_pow_succ_val_dvd, p0, x0)
        ctx.exact(ctx.mp(ctx.mp(ctx.mp(rule, nonzero), two_le), more))
    return c0, hc, not_dvd


@factor.theorem
def val_mul() -> Prop:
    """For a prime p and a, b ≠ 0: v_p(a·b) = v_p(a) + v_p(b)."""
    return ForAll(
        [p, a, b],
        prime(p)
        >> (Ne(a, zero) >> (Ne(b, zero) >> Eq(val(p, mul(a, b)), add(val(p, a), val(p, b))))),
    )


@factor.proof(val_mul)
def _prove_val_mul(ctx: ProofContext) -> None:
    p0, a0, b0 = ctx.intro(), ctx.intro(), ctx.intro()
    is_prime, a_ne, b_ne = ctx.intro(), ctx.intro(), ctx.intro()
    two_le = ctx.and_left(is_prime)
    i0, j0 = val(p0, a0), val(p0, b0)
    s0 = add(i0, j0)
    a1, ha, not_a = _cofactor(ctx, p0, a0, a_ne, two_le)  # p^i·A = a
    b1, hb, not_b = _cofactor(ctx, p0, b0, b_ne, two_le)  # p^j·B = b
    # a·b = p^(i+j)·(A·B)
    product = ctx.symm(
        _chain(
            ctx,
            ctx.congr(_spec(ctx, pow_add, p0, i0, j0), (z, mul(z, mul(a1, b1)))),
            prove_equal(
                ctx,
                mul(mul(power(p0, i0), power(p0, j0)), mul(a1, b1)),
                mul(mul(power(p0, i0), a1), mul(power(p0, j0), b1)),
            ),
            ctx.congr(ha, (z, mul(z, mul(power(p0, j0), b1)))),
            ctx.congr(hb, (z, mul(a0, z))),
        )
    )  # a·b = p^(i+j)·(A·B)
    ab_ne = ctx.have(Ne(mul(a0, b0), zero))
    with ctx.focus():
        h = ctx.intro()
        first, second = ctx.cases(ctx.mp(_spec(ctx, mul_eq_zero, a0, b0), h))
        with ctx.focus():
            ctx.exact(ctx.mp(a_ne, first))
        with ctx.focus():
            ctx.exact(ctx.mp(b_ne, second))
    divides = ctx.have(dvd(power(p0, s0), mul(a0, b0)))
    with ctx.focus():
        ctx.exists(mul(a1, b1))
        ctx.exact(ctx.symm(product))
    not_more = ctx.have(~dvd(power(p0, succ(s0)), mul(a0, b0)))
    with ctx.focus():  # p^(i+j)·(p·t) = p^(i+j)·(A·B) gives p ∣ A·B
        t0, ht = ctx.obtain(ctx.intro())  # p^(i+j+1)·t = a·b
        big = power(p0, s0)
        p_ne = ctx.have(Ne(p0, zero))
        with ctx.focus():
            h = ctx.intro()
            two_le_zero = ctx.subst(h, two_le)
            ctx.exact(ctx.mp(_spec(ctx, not_succ_le_zero, one), two_le_zero))
        big_ne = ctx.mp(_spec(ctx, pow_ne_zero, p0, s0), p_ne)
        both = _chain(
            ctx,
            prove_equal(ctx, mul(big, mul(p0, t0)), mul(mul(big, p0), t0)),
            ctx.congr(ctx.symm(_spec(ctx, pow_succ, p0, s0)), (z, mul(z, t0))),
            ht,
            product,
        )  # big·(p·t) = big·(A·B)
        cancel = _spec(ctx, mul_left_cancel, big, mul(p0, t0), mul(a1, b1))
        p_ab = ctx.mp(ctx.mp(cancel, big_ne), both)  # p·t = A·B
        p_dvd = ctx.have(dvd(p0, mul(a1, b1)))
        with ctx.focus():
            ctx.exists(t0)
            ctx.exact(p_ab)
        left, right = ctx.cases(
            ctx.mp(ctx.mp(_spec(ctx, prime_dvd_mul, p0, a1, b1), is_prime), p_dvd)
        )
        with ctx.focus():
            ctx.exact(ctx.mp(not_a, left))
        with ctx.focus():
            ctx.exact(ctx.mp(not_b, right))
    unique = _spec(ctx, val_unique, p0, mul(a0, b0), s0)
    ctx.exact(ctx.mp(ctx.mp(ctx.mp(ctx.mp(unique, ab_ne), two_le), divides), not_more))
