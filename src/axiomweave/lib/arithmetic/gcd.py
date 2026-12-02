"""The standard theory `arith.gcd`: the gcd as a function (language-spec §14.12).

Euclid's algorithm changes its arguments, which the kernel's primitive recursion
does not allow (logic-spec §17.1). So `gcd(a, b)` is a bounded search instead:
`gmax(a, b, n)` is the largest d ≤ n that divides a and b (0 if there is none),
and `gcd(a, b) = gmax(a, b, a + b)`. `gcd_spec` shows that it is the gcd of the
relation `is_gcd` (§14.8); `gcd_rec` is Euclid's step gcd(a, b) = gcd(b, a mod b).
"""

from axiomweave import Eq, ForAll, Ne, Prop, Term, Theory, Var
from axiomweave.language.notation import typeset
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.arithmetic.divisibility import (
    add_eq_zero_left,
    dvd,
    dvd_add,
    dvd_refl,
    eq_zero_of_zero_dvd,
    le_of_dvd,
    one_dvd,
)
from axiomweave.lib.arithmetic.modular import (
    div,
    div_add_mod,
    dvdb,
    dvdb_of_dvd,
    dvdb_of_not_dvd,
    eq_zero_or_pos,
    ite,
    ite_of_ne_zero,
    ite_zero,
    mod,
    mod_theory,
)
from axiomweave.lib.arithmetic.order import (
    add_eq_zero_right,
    le,
    le_antisymm,
    le_lt_or_eq,
    le_of_succ_le_succ,
    le_refl,
    le_succ,
    le_trans,
    not_succ_le_zero,
)
from axiomweave.lib.arithmetic.peano import (
    Nat,
    add,
    mul,
    mul_zero,
    numeral,
    succ,
    zero,
    zero_mul,
)
from axiomweave.lib.arithmetic.prime import (
    dvd_or_not_dvd,
    exists_gcd,
    is_gcd,
    is_gcd_comm,
    is_gcd_mul_right,
    is_gcd_rem,
    is_gcd_unique,
    is_gcd_zero,
    prime,
    prime_theory,
)

gcd_theory = Theory("arith.gcd", imports=[mod_theory, prime_theory])

one = numeral(1)
a, b, d, k, n, p = (Var(name, Nat) for name in ("a", "b", "d", "k", "n", "p"))

gmax = gcd_theory.define_rec(
    "gmax",
    [Nat, Nat],
    Nat,
    zero=lambda a, b: zero,
    succ=lambda a, b, n, rec: ite(mul(dvdb(succ(n), a), dvdb(succ(n), b)), succ(n), rec),
)
gcd = gcd_theory.define("gcd", [Nat, Nat], Nat, lambda a, b: gmax(a, b, add(a, b)))


def coprime(a: Term, b: Term) -> Prop:
    """a and b are coprime: gcd(a, b) = 1."""
    return Eq(gcd(a, b), numeral(1))


def _spec(ctx: ProofContext, decl: object, *terms: Term) -> Fact:
    return ctx.spec(ctx.thm(decl), *terms)


def _absurd(ctx: ProofContext, bottom: Fact) -> None:
    ctx.exact(ctx.absurd(bottom, ctx.goals[0].target))


def _gcd_parts(ctx: ProofContext, fact: Fact) -> tuple[Fact, Fact, Fact]:
    rest = ctx.and_right(fact)
    return ctx.and_left(fact), ctx.and_left(rest), ctx.and_right(rest)


def _ne_zero_of_pos(ctx: ProofContext, t: Term, positive: Fact) -> Fact:
    """t ≠ 0 from 0 < t."""
    differ = ctx.have(Ne(t, zero))
    with ctx.focus():
        h = ctx.intro()
        ctx.exact(ctx.mp(_spec(ctx, not_succ_le_zero, zero), ctx.subst(h, positive)))
    return differ


# --- the bounded search -----------------------------------------------------------------------


@gcd_theory.theorem
def gmax_zero() -> Prop:
    return ForAll([a, b], Eq(gmax(a, b, zero), zero))


@gcd_theory.proof(gmax_zero)
def _prove_gmax_zero(ctx: ProofContext) -> None:
    ctx.exact(ctx.and_left(ctx.thm(gmax)))


@gcd_theory.theorem
def gmax_succ() -> Prop:
    return ForAll(
        [a, b, n],
        Eq(
            gmax(a, b, succ(n)),
            ite(mul(dvdb(succ(n), a), dvdb(succ(n), b)), succ(n), gmax(a, b, n)),
        ),
    )


@gcd_theory.proof(gmax_succ)
def _prove_gmax_succ(ctx: ProofContext) -> None:
    ctx.exact(ctx.and_right(ctx.thm(gmax)))


@gcd_theory.theorem
def gmax_succ_of_dvd() -> Prop:
    return ForAll(
        [a, b, n], dvd(succ(n), a) >> (dvd(succ(n), b) >> Eq(gmax(a, b, succ(n)), succ(n)))
    )


@gcd_theory.proof(gmax_succ_of_dvd)
def _prove_gmax_succ_of_dvd(ctx: ProofContext) -> None:
    a0, b0, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    left, right = ctx.intro(), ctx.intro()
    ctx.rewrite(_spec(ctx, gmax_succ, a0, b0, n0))
    ctx.rewrite(ctx.mp(_spec(ctx, dvdb_of_dvd, succ(n0), a0), left))
    ctx.rewrite(ctx.mp(_spec(ctx, dvdb_of_dvd, succ(n0), b0), right))
    nonzero = ctx.have(Ne(mul(one, one), zero))
    with ctx.focus():
        ctx.norm_num()
    ctx.exact(
        ctx.mp(_spec(ctx, ite_of_ne_zero, mul(one, one), succ(n0), gmax(a0, b0, n0)), nonzero)
    )


@gcd_theory.theorem
def gmax_succ_of_not_dvd_left() -> Prop:
    return ForAll([a, b, n], ~dvd(succ(n), a) >> Eq(gmax(a, b, succ(n)), gmax(a, b, n)))


@gcd_theory.proof(gmax_succ_of_not_dvd_left)
def _prove_gmax_succ_of_not_dvd_left(ctx: ProofContext) -> None:
    a0, b0, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.rewrite(_spec(ctx, gmax_succ, a0, b0, n0))
    ctx.rewrite(ctx.mp(_spec(ctx, dvdb_of_not_dvd, succ(n0), a0), ctx.intro()))
    ctx.rewrite(_spec(ctx, zero_mul, dvdb(succ(n0), b0)))
    ctx.exact(_spec(ctx, ite_zero, succ(n0), gmax(a0, b0, n0)))


@gcd_theory.theorem
def gmax_succ_of_not_dvd_right() -> Prop:
    return ForAll([a, b, n], ~dvd(succ(n), b) >> Eq(gmax(a, b, succ(n)), gmax(a, b, n)))


@gcd_theory.proof(gmax_succ_of_not_dvd_right)
def _prove_gmax_succ_of_not_dvd_right(ctx: ProofContext) -> None:
    a0, b0, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.rewrite(_spec(ctx, gmax_succ, a0, b0, n0))
    ctx.rewrite(ctx.mp(_spec(ctx, dvdb_of_not_dvd, succ(n0), b0), ctx.intro()))
    ctx.rewrite(_spec(ctx, mul_zero, dvdb(succ(n0), a0)))
    ctx.exact(_spec(ctx, ite_zero, succ(n0), gmax(a0, b0, n0)))


@gcd_theory.theorem
def gmax_dvd() -> Prop:
    return ForAll([a, b, n], le(one, n) >> (dvd(gmax(a, b, n), a) & dvd(gmax(a, b, n), b)))


@gcd_theory.proof(gmax_dvd)
def _prove_gmax_dvd(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():  # 1 ≤ 0 is impossible
        _absurd(ctx, ctx.mp(_spec(ctx, not_succ_le_zero, zero), ctx.intro()))
    with ctx.focus():
        k0 = ctx.intro()
        ih = ctx.intro()
        ctx.intro()

        def fall_back(missing: Fact, rule: object, other: Term) -> None:
            """S(k) does not divide `other`: gmax keeps its value, which needs k ≥ 1."""
            ctx.rewrite(ctx.mp(_spec(ctx, rule, a0, b0, k0), missing))
            at_zero, positive = ctx.cases(_spec(ctx, eq_zero_or_pos, k0))
            with ctx.focus():  # k = 0: 1 divides everything
                one_divides = _spec(ctx, one_dvd, other)
                _absurd(ctx, ctx.mp(missing, ctx.subst(ctx.symm(at_zero), one_divides)))
            with ctx.focus():
                ctx.exact(ctx.mp(ih, positive))

        yes_a, no_a = ctx.cases(_spec(ctx, dvd_or_not_dvd, succ(k0), a0))
        with ctx.focus():
            yes_b, no_b = ctx.cases(_spec(ctx, dvd_or_not_dvd, succ(k0), b0))
            with ctx.focus():
                found = _spec(ctx, gmax_succ_of_dvd, a0, b0, k0)
                ctx.rewrite(ctx.mp(ctx.mp(found, yes_a), yes_b))
                ctx.exact(ctx.and_intro(yes_a, yes_b))
            with ctx.focus():
                fall_back(no_b, gmax_succ_of_not_dvd_right, b0)
        with ctx.focus():
            fall_back(no_a, gmax_succ_of_not_dvd_left, a0)


@gcd_theory.theorem
def le_gmax() -> Prop:
    return ForAll(
        [a, b, n, d],
        le(one, d) >> (le(d, n) >> (dvd(d, a) >> (dvd(d, b) >> le(d, gmax(a, b, n))))),
    )


@gcd_theory.proof(le_gmax)
def _prove_le_gmax(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():  # 1 ≤ d ≤ 0 is impossible
        d0 = ctx.intro()
        positive, at_most = ctx.intro(), ctx.intro()
        one_le_zero = ctx.mp(ctx.mp(_spec(ctx, le_trans, one, d0, zero), positive), at_most)
        _absurd(ctx, ctx.mp(_spec(ctx, not_succ_le_zero, zero), one_le_zero))
    with ctx.focus():
        k0 = ctx.intro()
        ih = ctx.intro()
        d0 = ctx.intro()
        positive, at_most, div_a, div_b = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
        below, same = ctx.cases(ctx.mp(_spec(ctx, le_lt_or_eq, d0, succ(k0)), at_most))
        with ctx.focus():  # d ≤ k: d ≤ gmax(k) ≤ gmax(S k)
            d_le_k = ctx.mp(_spec(ctx, le_of_succ_le_succ, d0, k0), below)
            bound = ctx.mp(ctx.mp(ctx.mp(ctx.mp(ctx.spec(ih, d0), positive), d_le_k), div_a), div_b)
            yes_a, no_a = ctx.cases(_spec(ctx, dvd_or_not_dvd, succ(k0), a0))
            with ctx.focus():
                yes_b, no_b = ctx.cases(_spec(ctx, dvd_or_not_dvd, succ(k0), b0))
                with ctx.focus():  # gmax(S k) = S k ≥ k ≥ d
                    found = _spec(ctx, gmax_succ_of_dvd, a0, b0, k0)
                    ctx.rewrite(ctx.mp(ctx.mp(found, yes_a), yes_b))
                    step = _spec(ctx, le_succ, k0)
                    ctx.exact(ctx.mp(ctx.mp(_spec(ctx, le_trans, d0, k0, succ(k0)), d_le_k), step))
                with ctx.focus():
                    rule = _spec(ctx, gmax_succ_of_not_dvd_right, a0, b0, k0)
                    ctx.rewrite(ctx.mp(rule, no_b))
                    ctx.exact(bound)
            with ctx.focus():
                ctx.rewrite(ctx.mp(_spec(ctx, gmax_succ_of_not_dvd_left, a0, b0, k0), no_a))
                ctx.exact(bound)
        with ctx.focus():  # d = S k divides both: gmax(S k) = S k = d
            yes_a, yes_b = ctx.subst(same, div_a), ctx.subst(same, div_b)
            found = _spec(ctx, gmax_succ_of_dvd, a0, b0, k0)
            ctx.rewrite(ctx.mp(ctx.mp(found, yes_a), yes_b))
            ctx.rewrite(same)
            ctx.exact(_spec(ctx, le_refl, succ(k0)))


# --- gcd ---------------------------------------------------------------------------------------


@gcd_theory.theorem
def gcd_spec() -> Prop:
    return ForAll([a, b], is_gcd(gcd(a, b), a, b))


@gcd_theory.proof(gcd_spec)
def _prove_gcd_spec(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    total = add(a0, b0)
    ctx.rewrite(_spec(ctx, gcd, a0, b0))
    nothing, something = ctx.cases(_spec(ctx, eq_zero_or_pos, total))
    with ctx.focus():  # a = b = 0 and gmax(0, 0, 0) = 0
        a_zero = ctx.mp(_spec(ctx, add_eq_zero_left, a0, b0), nothing)
        b_zero = ctx.mp(_spec(ctx, add_eq_zero_right, a0, b0), nothing)
        ctx.rewrite(nothing)
        ctx.rewrite(_spec(ctx, gmax_zero, a0, b0))
        ctx.rewrite(a_zero)
        ctx.rewrite(b_zero)
        ctx.exact(_spec(ctx, is_gcd_zero, zero))
    with ctx.focus():  # gmax(a, b, a + b) and a gcd g bound each other
        found = gmax(a0, b0, total)
        g0, hg = ctx.obtain(_spec(ctx, exists_gcd, a0, b0))
        g_a, g_b, greatest = _gcd_parts(ctx, hg)
        common = ctx.mp(_spec(ctx, gmax_dvd, a0, b0, total), something)
        f_a, f_b = ctx.and_left(common), ctx.and_right(common)
        total_ne = _ne_zero_of_pos(ctx, total, something)
        g_ne = ctx.have(Ne(g0, zero))
        with ctx.focus():  # g = 0 would give a = b = 0
            h = ctx.intro()
            a_zero = ctx.mp(_spec(ctx, eq_zero_of_zero_dvd, a0), ctx.subst(h, g_a))
            b_zero = ctx.mp(_spec(ctx, eq_zero_of_zero_dvd, b0), ctx.subst(h, g_b))
            sum_zero = ctx.have(Eq(total, zero))
            with ctx.focus():
                ctx.rewrite(a_zero)
                ctx.rewrite(b_zero)
                ctx.norm_num()
            ctx.exact(ctx.mp(total_ne, sum_zero))
        g_pos = ctx.have(le(one, g0))
        with ctx.focus():
            at_zero, positive = ctx.cases(_spec(ctx, eq_zero_or_pos, g0))
            with ctx.focus():
                _absurd(ctx, ctx.mp(g_ne, at_zero))
            with ctx.focus():
                ctx.exact(positive)
        g_total = ctx.mp(ctx.mp(_spec(ctx, dvd_add, g0, a0, b0), g_a), g_b)
        g_le_total = ctx.mp(ctx.mp(_spec(ctx, le_of_dvd, g0, total), total_ne), g_total)
        g_le = ctx.mp(
            ctx.mp(ctx.mp(ctx.mp(_spec(ctx, le_gmax, a0, b0, total, g0), g_pos), g_le_total), g_a),
            g_b,
        )
        f_g = ctx.mp(ctx.mp(ctx.spec(greatest, found), f_a), f_b)
        f_le = ctx.mp(ctx.mp(_spec(ctx, le_of_dvd, found, g0), g_ne), f_g)
        same = ctx.mp(ctx.mp(_spec(ctx, le_antisymm, found, g0), f_le), g_le)
        ctx.rewrite(same)
        ctx.exact(hg)


def _gcd_equal(ctx: ProofContext, claim: Fact, left: Term, right: Term) -> None:
    """Close gcd(left, right) = g from claim : is_gcd(g, left, right)."""
    found = _spec(ctx, gcd_spec, left, right)
    value = ctx.goals[0].target.sides[1]
    unique = _spec(ctx, is_gcd_unique, gcd(left, right), value, left, right)
    ctx.exact(ctx.mp(ctx.mp(unique, found), claim))


@gcd_theory.theorem
def gcd_dvd_left() -> Prop:
    return ForAll([a, b], dvd(gcd(a, b), a))


@gcd_theory.proof(gcd_dvd_left)
def _prove_gcd_dvd_left(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    ctx.exact(_gcd_parts(ctx, _spec(ctx, gcd_spec, a0, b0))[0])


@gcd_theory.theorem
def gcd_dvd_right() -> Prop:
    return ForAll([a, b], dvd(gcd(a, b), b))


@gcd_theory.proof(gcd_dvd_right)
def _prove_gcd_dvd_right(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    ctx.exact(_gcd_parts(ctx, _spec(ctx, gcd_spec, a0, b0))[1])


@gcd_theory.theorem
def dvd_gcd() -> Prop:
    return ForAll([d, a, b], dvd(d, a) >> (dvd(d, b) >> dvd(d, gcd(a, b))))


@gcd_theory.proof(dvd_gcd)
def _prove_dvd_gcd(ctx: ProofContext) -> None:
    d0, a0, b0 = ctx.intro(), ctx.intro(), ctx.intro()
    greatest = _gcd_parts(ctx, _spec(ctx, gcd_spec, a0, b0))[2]
    ctx.exact(ctx.mp(ctx.mp(ctx.spec(greatest, d0), ctx.intro()), ctx.intro()))


@gcd_theory.theorem
def gcd_comm() -> Prop:
    return ForAll([a, b], Eq(gcd(a, b), gcd(b, a)))


@gcd_theory.proof(gcd_comm)
def _prove_gcd_comm(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    swapped = ctx.mp(_spec(ctx, is_gcd_comm, gcd(b0, a0), b0, a0), _spec(ctx, gcd_spec, b0, a0))
    _gcd_equal(ctx, swapped, a0, b0)


@gcd_theory.theorem
def gcd_zero_right() -> Prop:
    return ForAll(a, Eq(gcd(a, zero), a))


@gcd_theory.proof(gcd_zero_right)
def _prove_gcd_zero_right(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    _gcd_equal(ctx, _spec(ctx, is_gcd_zero, a0), a0, zero)


@gcd_theory.theorem
def gcd_zero_left() -> Prop:
    return ForAll(b, Eq(gcd(zero, b), b))


@gcd_theory.proof(gcd_zero_left)
def _prove_gcd_zero_left(ctx: ProofContext) -> None:
    b0 = ctx.intro()
    swapped = ctx.mp(_spec(ctx, is_gcd_comm, b0, b0, zero), _spec(ctx, is_gcd_zero, b0))
    _gcd_equal(ctx, swapped, zero, b0)


def _self_gcd(ctx: ProofContext, g0: Term, a0: Term, b0: Term, g_a: Fact, g_b: Fact) -> Fact:
    """is_gcd(g, a, b) when g ∣ a, g ∣ b and g is a or b (then every common divisor divides g)."""
    claim = ctx.have(is_gcd(g0, a0, b0))
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.exact(g_a)
        with ctx.focus():
            ctx.split()
            with ctx.focus():
                ctx.exact(g_b)
            with ctx.focus():
                ctx.intro()
                first = ctx.intro()
                second = ctx.intro()
                ctx.exact(first if g0 == a0 else second)
    return claim


@gcd_theory.theorem
def gcd_self() -> Prop:
    return ForAll(a, Eq(gcd(a, a), a))


@gcd_theory.proof(gcd_self)
def _prove_gcd_self(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    refl = _spec(ctx, dvd_refl, a0)
    _gcd_equal(ctx, _self_gcd(ctx, a0, a0, a0, refl, refl), a0, a0)


@gcd_theory.theorem
def gcd_one_left() -> Prop:
    return ForAll(b, Eq(gcd(one, b), one))


@gcd_theory.proof(gcd_one_left)
def _prove_gcd_one_left(ctx: ProofContext) -> None:
    b0 = ctx.intro()
    claim = _self_gcd(ctx, one, one, b0, _spec(ctx, dvd_refl, one), _spec(ctx, one_dvd, b0))
    _gcd_equal(ctx, claim, one, b0)


@gcd_theory.theorem
def gcd_one_right() -> Prop:
    return ForAll(a, Eq(gcd(a, one), one))


@gcd_theory.proof(gcd_one_right)
def _prove_gcd_one_right(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    claim = _self_gcd(ctx, one, a0, one, _spec(ctx, one_dvd, a0), _spec(ctx, dvd_refl, one))
    _gcd_equal(ctx, claim, a0, one)


@gcd_theory.theorem
def gcd_mul_right() -> Prop:
    return ForAll([a, b, k], Eq(gcd(mul(a, k), mul(b, k)), mul(gcd(a, b), k)))


@gcd_theory.proof(gcd_mul_right)
def _prove_gcd_mul_right(ctx: ProofContext) -> None:
    a0, b0, k0 = ctx.intro(), ctx.intro(), ctx.intro()
    scaled = _spec(ctx, is_gcd_mul_right, gcd(a0, b0), a0, b0, k0)
    claim = ctx.mp(scaled, _spec(ctx, gcd_spec, a0, b0))
    _gcd_equal(ctx, claim, mul(a0, k0), mul(b0, k0))


@gcd_theory.theorem
def gcd_rec() -> Prop:
    """Euclid's step."""
    return ForAll([a, b], Ne(b, zero) >> Eq(gcd(a, b), gcd(b, mod(a, b))))


@gcd_theory.proof(gcd_rec)
def _prove_gcd_rec(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    total = ctx.mp(_spec(ctx, div_add_mod, a0, b0), ctx.intro())  # b·div + mod = a
    rem = _spec(ctx, is_gcd_rem, gcd(a0, b0), a0, b0, div(a0, b0), mod(a0, b0))
    claim = ctx.mp(ctx.mp(rem, _spec(ctx, gcd_spec, a0, b0)), total)  # is_gcd(gcd(a,b), b, mod)
    found = _spec(ctx, gcd_spec, b0, mod(a0, b0))
    unique = _spec(ctx, is_gcd_unique, gcd(a0, b0), gcd(b0, mod(a0, b0)), b0, mod(a0, b0))
    ctx.exact(ctx.mp(ctx.mp(unique, claim), found))


@gcd_theory.theorem
def gcd_eq_zero() -> Prop:
    return ForAll([a, b], Eq(gcd(a, b), zero) >> (Eq(a, zero) & Eq(b, zero)))


@gcd_theory.proof(gcd_eq_zero)
def _prove_gcd_eq_zero(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    left = ctx.subst(h, _spec(ctx, gcd_dvd_left, a0, b0))
    right = ctx.subst(h, _spec(ctx, gcd_dvd_right, a0, b0))
    ctx.exact(
        ctx.and_intro(
            ctx.mp(_spec(ctx, eq_zero_of_zero_dvd, a0), left),
            ctx.mp(_spec(ctx, eq_zero_of_zero_dvd, b0), right),
        )
    )


@gcd_theory.theorem
def gcd_le_left() -> Prop:
    return ForAll([a, b], Ne(a, zero) >> le(gcd(a, b), a))


@gcd_theory.proof(gcd_le_left)
def _prove_gcd_le_left(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    nonzero = ctx.intro()
    ctx.exact(
        ctx.mp(
            ctx.mp(_spec(ctx, le_of_dvd, gcd(a0, b0), a0), nonzero),
            _spec(ctx, gcd_dvd_left, a0, b0),
        )
    )


# --- coprimality --------------------------------------------------------------------------------


@gcd_theory.theorem
def coprime_comm() -> Prop:
    return ForAll([a, b], coprime(a, b) >> coprime(b, a))


@gcd_theory.proof(coprime_comm)
def _prove_coprime_comm(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    ctx.exact(ctx.trans(ctx.symm(_spec(ctx, gcd_comm, a0, b0)), h))


@gcd_theory.theorem
def coprime_one_left() -> Prop:
    return ForAll(b, coprime(one, b))


@gcd_theory.proof(coprime_one_left)
def _prove_coprime_one_left(ctx: ProofContext) -> None:
    b0 = ctx.intro()
    ctx.exact(_spec(ctx, gcd_one_left, b0))


@gcd_theory.theorem
def coprime_of_prime() -> Prop:
    return ForAll([p, a], prime(p) >> (~dvd(p, a) >> coprime(p, a)))


@gcd_theory.proof(coprime_of_prime)
def _prove_coprime_of_prime(ctx: ProofContext) -> None:
    p0, a0 = ctx.intro(), ctx.intro()
    is_prime = ctx.intro()
    not_dvd = ctx.intro()
    divisors = ctx.and_right(is_prime)
    unit, whole = ctx.cases(
        ctx.mp(ctx.spec(divisors, gcd(p0, a0)), _spec(ctx, gcd_dvd_left, p0, a0))
    )
    with ctx.focus():
        ctx.exact(unit)
    with ctx.focus():  # gcd(p, a) = p would make p ∣ a
        p_a = ctx.subst(whole, _spec(ctx, gcd_dvd_right, p0, a0))
        _absurd(ctx, ctx.mp(not_dvd, p_a))


# --- LaTeX display (tooling-spec §5.3) --------------------------------------------------

typeset(gcd, r"\gcd(#1, #2)")
typeset(coprime, r"\gcd(#1, #2) = 1", args=(Nat, Nat))
