"""Strong induction, greatest common divisors and primes (language-spec §14.8)."""

import pytest

from axiomweave import AxwTypeError, Exists, ForAll, ProofContext, Prop, Theorem, Theory, Var
from axiomweave.kernel.axioms import ARITH_STATEMENTS
from axiomweave.lib.arithmetic.divisibility import dvd
from axiomweave.lib.arithmetic.order import le, lt
from axiomweave.lib.arithmetic.peano import Nat, numeral, zero
from axiomweave.lib.arithmetic.prime import (
    P,
    exists_prime_dvd,
    is_gcd,
    prime,
    prime_theory,
    strong_induction,
)

d, g, m, n, p = (Var(name, Nat) for name in ("d", "g", "m", "n", "p"))

THEOREMS = [
    "strong_induction",
    "dvd_or_not_dvd",
    "lt_two_cases",
    "is_gcd_zero",
    "is_gcd_comm",
    "is_gcd_unique",
    "is_gcd_of_mul_add",
    "is_gcd_rem",
    "exists_gcd",
    "is_gcd_mul_right",
    "not_prime_zero",
    "not_prime_one",
    "prime_two",
    "exists_divisor_or_none",
    "exists_prime_dvd",
    "prime_dvd_mul",
    "exists_common_multiple",
    "exists_prime_gt",
]


def test_library_verifies_with_arith_axioms_only() -> None:
    report = prime_theory.check()
    assert report.ok, str(report)
    own = [r for r in report.results if r.name.startswith("arith.prime.")]
    assert [r.name for r in own] == [f"arith.prime.{t}" for t in THEOREMS]
    for r in own:
        assert r.axioms is not None and r.axioms <= set(ARITH_STATEMENTS)
    assert all(
        isinstance(x, Theorem)
        for x in prime_theory.environment()
        if x.name.startswith("arith.prime")
    )


def test_abbreviations() -> None:
    two = numeral(2)
    assert str(prime(two)).startswith("(∃k:Nat. add(succ(succ(zero)), k) = succ(succ(zero))) ∧")
    assert "∀m:Nat." in str(prime(two))
    assert prime(m).right.var.name != "m"  # the bound variable avoids the argument's name
    gcd = is_gcd(g, d, zero)
    assert gcd.right.right.var.name not in ("g", "d")
    with pytest.raises(AxwTypeError):
        prime(Prop.symbol("Q"))  # type: ignore[arg-type]


def test_strong_induction_in_a_user_theory() -> None:
    # Strong induction instantiated with P(n) := ∀m. m < n → m < n (a trivial motive).
    pytest.importorskip("sympy")  # ring on Nat needs SymPy
    thy = Theory("demo.prime", imports=[prime_theory])

    @thy.theorem
    def trivial() -> Prop:
        return ForAll(n, ForAll(m, lt(m, n) >> lt(m, n)))

    @thy.proof(trivial)
    def _(ctx: ProofContext) -> None:
        motive = ForAll(m, lt(m, n) >> lt(m, n))
        ctx.apply(ctx.thm(strong_induction, {P: ((n,), motive)}))
        ctx.intro()
        ctx.intro()
        ctx.intro()
        ctx.exact(ctx.intro())

    @thy.theorem
    def four_has_a_prime_factor() -> Prop:
        return Exists(p, prime(p) & dvd(p, numeral(4)))

    @thy.proof(four_has_a_prime_factor)
    def _(ctx: ProofContext) -> None:
        two_le_four = ctx.have(le(numeral(2), numeral(4)))
        with ctx.focus():
            ctx.exists(numeral(2))
            ctx.ring()
        ctx.exact(ctx.mp(ctx.spec(ctx.thm(exists_prime_dvd), numeral(4)), two_le_four))

    report = thy.check()
    assert report.ok, str(report)
