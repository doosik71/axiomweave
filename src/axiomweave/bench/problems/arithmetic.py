"""Arithmetic benchmark problems over the standard theory `arith` (ai-spec §5.2)."""

from collections.abc import Callable

from axiomweave.bench.core import Problem
from axiomweave.core.expressions import Eq, Exists, ForAll, Ne, Prop, Term, Var
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.language.theory import Theory
from axiomweave.lib.arithmetic.divisibility import (
    _prove_dvd_add,
    _prove_dvd_refl,
    _prove_dvd_trans,
    _prove_mul_eq_zero,
    divisibility,
    dvd,
)
from axiomweave.lib.arithmetic.order import (
    _prove_add_left_cancel,
    _prove_le_of_succ_le_succ,
    _prove_le_trans,
    _prove_le_zero,
    _prove_not_succ_le_zero,
    le,
    order,
)
from axiomweave.lib.arithmetic.peano import (
    Nat,
    add,
    add_succ,
    add_zero,
    arith,
    mul,
    numeral,
    succ,
    succ_add,
    succ_inj,
    succ_ne_zero,
    zero,
    zero_add,
)
from axiomweave.lib.arithmetic.prime import (
    _prove_is_gcd_comm,
    _prove_is_gcd_unique,
    _prove_is_gcd_zero,
    _prove_not_prime_one,
    _prove_not_prime_zero,
    is_gcd,
    prime,
    prime_dvd_mul,
    prime_theory,
)

a, b, c, d = (Var(name, Nat) for name in ("a", "b", "c", "d"))
k, m, n = Var("k", Nat), Var("m", Nat), Var("n", Nat)
g, h, p = Var("g", Nat), Var("h", Nat), Var("p", Nat)
w = Var("w", Nat)
one, two, three = numeral(1), numeral(2), numeral(3)


def _by_ring(ctx: ProofContext) -> None:
    while ctx.goals[0].target.tag == "forall":
        ctx.intro()
    ctx.ring()


def _provable(
    name: str, statement: Prop, proof: Callable[[ProofContext], object] = _by_ring
) -> Problem:
    return Problem(f"arith.{name}", "arithmetic", lambda: statement, "provable", (arith,), proof)


def _provable_in(
    name: str, statement: Prop, imports: tuple[Theory, ...], proof: Callable[[ProofContext], object]
) -> Problem:
    """A provable problem importing library theories beyond arith."""
    return Problem(f"arith.{name}", "arithmetic", lambda: statement, "provable", imports, proof)


def _unprovable(name: str, statement: Prop, note: str) -> Problem:
    return Problem(
        f"arith.{name}", "arithmetic", lambda: statement, "unprovable", (arith,), None, note
    )


def _two_dvd_six(ctx: ProofContext) -> None:
    ctx.exists(three)
    ctx.ring()


def _prime_two(ctx: ProofContext) -> None:
    from axiomweave.lib.arithmetic.divisibility import eq_zero_of_zero_dvd, le_of_dvd
    from axiomweave.lib.arithmetic.order import (
        le_antisymm,
        le_lt_or_eq,
        le_of_succ_le_succ,
        le_refl,
        le_zero,
    )

    def spec(decl: object, *terms: Term) -> Fact:
        return ctx.spec(ctx.thm(decl), *terms)

    ctx.split()
    with ctx.focus():
        ctx.exact(spec(le_refl, two))
    with ctx.focus():  # m ∣ 2 gives m ≤ 2; m < 2 leaves m = 1 (m = 0 would give 2 = 0)
        m0 = ctx.intro()
        h0 = ctx.intro()
        bound = ctx.mp(ctx.mp(spec(le_of_dvd, m0, two), spec(succ_ne_zero, one)), h0)
        strict, same = ctx.cases(ctx.mp(spec(le_lt_or_eq, m0, two), bound))
        with ctx.focus():
            weak = ctx.mp(spec(le_of_succ_le_succ, m0, one), strict)
            below, at_one = ctx.cases(ctx.mp(spec(le_lt_or_eq, m0, one), weak))
            with ctx.focus():
                at_most = ctx.mp(spec(le_of_succ_le_succ, m0, zero), below)
                law = spec(le_antisymm, m0, zero)
                m_zero = ctx.mp(ctx.mp(law, at_most), spec(le_zero, m0))
                two_zero = ctx.mp(spec(eq_zero_of_zero_dvd, two), ctx.subst(m_zero, h0))
                bottom = ctx.mp(spec(succ_ne_zero, one), two_zero)
                ctx.exact(ctx.absurd(bottom, ctx.goals[0].target))
            with ctx.focus():
                ctx.left()
                ctx.exact(at_one)
        with ctx.focus():
            ctx.right()
            ctx.exact(same)


def _gcd_two_four(ctx: ProofContext) -> None:
    ctx.split()
    with ctx.focus():
        ctx.exists(one)
        ctx.ring()
    with ctx.focus():
        ctx.split()
        with ctx.focus():
            ctx.exists(two)
            ctx.ring()
        with ctx.focus():
            ctx.intro()
            h0 = ctx.intro()
            ctx.intro()
            ctx.exact(h0)


def _prime_dvd_square(ctx: ProofContext) -> None:
    p0, a0 = ctx.intro(), ctx.intro()
    hp, hd = ctx.intro(), ctx.intro()
    euclid = ctx.spec(ctx.thm(prime_dvd_mul), p0, a0, a0)
    left, right = ctx.cases(ctx.mp(ctx.mp(euclid, hp), hd))
    with ctx.focus():
        ctx.exact(left)
    with ctx.focus():
        ctx.exact(right)


def _n_ne_succ(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():  # 0 ≠ S(0)
        h = ctx.intro()
        ctx.exact(ctx.mp(ctx.spec(ctx.thm(succ_ne_zero), zero), ctx.symm(h)))
    with ctx.focus():  # n ≠ S(n) → S(n) ≠ S(S(n))
        x = ctx.intro()
        ih = ctx.intro()
        h = ctx.intro()
        ctx.exact(ctx.mp(ih, ctx.mp(ctx.spec(ctx.thm(succ_inj), x, succ(x)), h)))


def _add_cancel_right(ctx: ProofContext) -> None:
    p = ctx.intro()
    q = ctx.intro()
    ctx.induction()
    with ctx.focus():  # p + 0 = q + 0 → p = q
        h = ctx.intro()
        left = ctx.symm(ctx.spec(ctx.thm(add_zero), p))
        ctx.exact(ctx.trans(left, ctx.trans(h, ctx.spec(ctx.thm(add_zero), q))))
    with ctx.focus():  # (p + x = q + x → p = q) → p + S(x) = q + S(x) → p = q
        x = ctx.intro()
        ih = ctx.intro()
        h = ctx.intro()
        left = ctx.symm(ctx.spec(ctx.thm(add_succ), p, x))
        right = ctx.spec(ctx.thm(add_succ), q, x)
        succ_eq = ctx.trans(left, ctx.trans(h, right))  # S(p + x) = S(q + x)
        inner = ctx.mp(ctx.spec(ctx.thm(succ_inj), add(p, x), add(q, x)), succ_eq)
        ctx.exact(ctx.mp(ih, inner))


def _add_eq_zero(ctx: ProofContext) -> None:
    p = ctx.intro()
    ctx.induction()
    with ctx.focus():  # p + 0 = 0 → p = 0
        h = ctx.intro()
        ctx.exact(ctx.trans(ctx.symm(ctx.spec(ctx.thm(add_zero), p)), h))
    with ctx.focus():  # p + S(x) = 0 is impossible
        x = ctx.intro()
        ctx.intro()
        h = ctx.intro()
        succ_zero = ctx.trans(ctx.symm(ctx.spec(ctx.thm(add_succ), p, x)), h)
        bottom = ctx.mp(ctx.spec(ctx.thm(succ_ne_zero), add(p, x)), succ_zero)
        ctx.exact(ctx.absurd(bottom, ctx.goals[0].target))


def _succ_inj_add(ctx: ProofContext) -> None:
    p = ctx.intro()
    q = ctx.intro()
    h = ctx.intro()
    same = ctx.mp(ctx.spec(ctx.thm(succ_inj), p, q), h)
    ctx.exact(ctx.congr(same, (w, add(w, one))))


def _add_succ_ne_self(ctx: ProofContext) -> None:
    ctx.induction()  # on n
    with ctx.focus():  # 0 + S(k) ≠ 0
        k0 = ctx.intro()
        h = ctx.intro()
        moved = ctx.trans(ctx.symm(ctx.spec(ctx.thm(zero_add), succ(k0))), h)  # S(k) = 0
        ctx.exact(ctx.mp(ctx.spec(ctx.thm(succ_ne_zero), k0), moved))
    with ctx.focus():  # S(x) + S(k) ≠ S(x)
        x = ctx.intro()
        ih = ctx.intro()
        k0 = ctx.intro()
        h = ctx.intro()
        shifted = ctx.trans(ctx.symm(ctx.spec(ctx.thm(succ_add), x, succ(k0))), h)
        inner = ctx.mp(ctx.spec(ctx.thm(succ_inj), add(x, succ(k0)), x), shifted)
        ctx.exact(ctx.mp(ctx.spec(ih, k0), inner))


def _le_add_both(ctx: ProofContext) -> None:
    for _ in range(4):
        ctx.intro()
    j1, e1 = ctx.obtain(ctx.intro())  # a + j1 = b
    j2, e2 = ctx.obtain(ctx.intro())  # c + j2 = d
    ctx.exists(add(j1, j2))
    ctx.rewrite(e1, reverse=True)  # replace b by a + j1
    ctx.rewrite(e2, reverse=True)  # replace d by c + j2
    ctx.ring()


def _one_ne_two(ctx: ProofContext) -> None:
    h = ctx.intro()
    zero_one = ctx.mp(ctx.spec(ctx.thm(succ_inj), zero, one), h)
    ctx.exact(ctx.mp(ctx.spec(ctx.thm(succ_ne_zero), zero), ctx.symm(zero_one)))


PROBLEMS: tuple[Problem, ...] = (
    _provable("two_plus_two", Eq(add(two, two), numeral(4))),
    _provable("three_times_two", Eq(mul(three, two), numeral(6))),
    _provable("add_zero_comm", ForAll(n, Eq(add(n, zero), add(zero, n)))),
    _provable("zero_mul_comm", ForAll(n, Eq(mul(zero, n), mul(n, zero)))),
    _provable("double", ForAll(n, Eq(add(n, n), mul(two, n)))),
    _provable("succ_add_succ", ForAll([m, n], Eq(add(succ(m), succ(n)), succ(succ(add(m, n)))))),
    _provable(
        "add_four", ForAll([a, b, c, d], Eq(add(add(a, b), add(c, d)), add(add(d, c), add(b, a))))
    ),
    _provable("mul_three", ForAll([k, m, n], Eq(mul(mul(m, n), k), mul(n, mul(k, m))))),
    _provable("mul_add_comm", ForAll([k, m, n], Eq(mul(k, add(m, n)), add(mul(n, k), mul(m, k))))),
    _provable(
        "succ_square",
        ForAll(n, Eq(mul(succ(n), succ(n)), add(add(mul(n, n), mul(two, n)), one))),
    ),
    _provable(
        "binomial_square",
        ForAll(
            [m, n],
            Eq(mul(add(m, n), add(m, n)), add(add(mul(m, m), mul(two, mul(m, n))), mul(n, n))),
        ),
    ),
    _provable(
        "trinomial_square",
        ForAll(
            [a, b, c],
            Eq(
                mul(add(add(a, b), c), add(add(a, b), c)),
                add(
                    add(add(mul(a, a), mul(b, b)), mul(c, c)),
                    mul(two, add(add(mul(a, b), mul(b, c)), mul(a, c))),
                ),
            ),
        ),
    ),
    _provable(
        "succ_cube",
        ForAll(
            n,
            Eq(
                mul(succ(n), mul(succ(n), succ(n))),
                add(
                    add(add(mul(n, mul(n, n)), mul(three, mul(n, n))), mul(three, n)),
                    one,
                ),
            ),
        ),
    ),
    _provable("n_ne_succ", ForAll(n, Ne(n, succ(n))), _n_ne_succ),
    _provable(
        "add_cancel_right",
        ForAll([m, n, k], Eq(add(m, k), add(n, k)) >> Eq(m, n)),
        _add_cancel_right,
    ),
    _provable("add_eq_zero", ForAll([m, n], Eq(add(m, n), zero) >> Eq(m, zero)), _add_eq_zero),
    _provable(
        "succ_inj_add",
        ForAll([m, n], Eq(succ(m), succ(n)) >> Eq(add(m, one), add(n, one))),
        _succ_inj_add,
    ),
    _provable("one_ne_two", Ne(one, two), _one_ne_two),
    # order (abbreviations of language-spec §14.6; the problems import only arith)
    _provable("le_zero", ForAll(n, le(zero, n)), _prove_le_zero),
    _provable(
        "le_succ_cancel",
        ForAll([m, n], le(succ(m), succ(n)) >> le(m, n)),
        _prove_le_of_succ_le_succ,
    ),
    _provable("not_succ_le_zero", ForAll(n, ~le(succ(n), zero)), _prove_not_succ_le_zero),
    _provable("le_trans", ForAll([a, b, c], le(a, b) >> (le(b, c) >> le(a, c))), _prove_le_trans),
    _provable(
        "add_left_cancel",
        ForAll([k, m, n], Eq(add(k, m), add(k, n)) >> Eq(m, n)),
        _prove_add_left_cancel,
    ),
    _provable("add_succ_ne_self", ForAll([n, k], Ne(add(n, succ(k)), n)), _add_succ_ne_self),
    _provable(
        "le_add_both",
        ForAll([a, b, c, d], le(a, b) >> (le(c, d) >> le(add(a, c), add(b, d)))),
        _le_add_both,
    ),
    # divisibility (abbreviation of language-spec §14.7); mul_eq_zero also imports arith.order
    _provable("dvd_refl", ForAll(n, dvd(n, n)), _prove_dvd_refl),
    _provable(
        "dvd_trans", ForAll([a, b, c], dvd(a, b) >> (dvd(b, c) >> dvd(a, c))), _prove_dvd_trans
    ),
    _provable(
        "dvd_add",
        ForAll([a, m, n], dvd(a, m) >> (dvd(a, n) >> dvd(a, add(m, n)))),
        _prove_dvd_add,
    ),
    _provable("two_dvd_six", dvd(two, numeral(6)), _two_dvd_six),
    Problem(
        "arith.mul_eq_zero",
        "arithmetic",
        lambda: ForAll([m, n], Eq(mul(m, n), zero) >> (Eq(m, zero) | Eq(n, zero))),
        "provable",
        (order,),
        _prove_mul_eq_zero,
    ),
    # primes and gcd (abbreviations of language-spec §14.8)
    _provable_in("not_prime_zero", ~prime(zero), (order,), _prove_not_prime_zero),
    _provable_in("not_prime_one", ~prime(one), (order,), _prove_not_prime_one),
    _provable_in("prime_two", prime(two), (divisibility,), _prime_two),
    _provable_in("is_gcd_zero", ForAll(a, is_gcd(a, a, zero)), (divisibility,), _prove_is_gcd_zero),
    _provable_in(
        "is_gcd_comm",
        ForAll([g, a, b], is_gcd(g, a, b) >> is_gcd(g, b, a)),
        (arith,),
        _prove_is_gcd_comm,
    ),
    _provable_in(
        "is_gcd_unique",
        ForAll([g, h, a, b], is_gcd(g, a, b) >> (is_gcd(h, a, b) >> Eq(g, h))),
        (divisibility,),
        _prove_is_gcd_unique,
    ),
    _provable_in("gcd_two_four", is_gcd(two, two, numeral(4)), (arith,), _gcd_two_four),
    _provable_in(
        "prime_dvd_square",
        ForAll([p, a], prime(p) >> (dvd(p, mul(a, a)) >> dvd(p, a))),
        (prime_theory,),
        _prime_dvd_square,
    ),
    _unprovable("prime_four", prime(numeral(4)), "false: 2 divides 4"),
    _unprovable("gcd_one_two_four", is_gcd(one, two, numeral(4)), "false: 2 divides 2 and 4"),
    _unprovable("two_dvd_all", ForAll(n, dvd(two, n)), "false: 2 does not divide 1"),
    _unprovable("zero_dvd_one", dvd(zero, one), "false: 0 · k = 0 ≠ 1"),
    _unprovable("add_one_self", ForAll(n, Eq(add(n, one), n)), "false: n + 1 ≠ n"),
    _unprovable("succ_zero", Exists(n, Eq(succ(n), zero)), "false: 0 is not a successor"),
)
