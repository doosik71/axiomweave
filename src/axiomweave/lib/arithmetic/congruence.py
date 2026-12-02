"""The standard theory `arith.congruence`: congruence modulo n (language-spec §14.13).

`cong(a, b, n)` abbreviates mod(a, n) = mod(b, n) (§14.11). With n = 0 this is
a = b, since mod(a, 0) = a. Every law here holds for all n, because
n·div(a, n) + mod(a, n) = a holds also for n = 0 (`div_add_mod_any`).
"""

from axiomweave import Eq, ForAll, Ne, Prop, Term, Theory, Var
from axiomweave.language.notation import typeset
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.language.ring import prove_equal
from axiomweave.lib.arithmetic.divisibility import dvd
from axiomweave.lib.arithmetic.functions import function, pow_succ, pow_zero, power
from axiomweave.lib.arithmetic.modular import (
    div,
    div_add_mod,
    div_zero_right,
    dvd_of_mod_eq_zero,
    eq_zero_or_pos,
    mod,
    mod_add_mul,
    mod_eq_zero_of_dvd,
    mod_lt,
    mod_of_lt,
    mod_theory,
    mod_zero_left,
    mod_zero_right,
)
from axiomweave.lib.arithmetic.order import not_succ_le_zero
from axiomweave.lib.arithmetic.peano import Nat, add, mul, zero

congruence = Theory("arith.congruence", imports=[mod_theory, function])

a, b, c, d, k, n, z = (Var(name, Nat) for name in ("a", "b", "c", "d", "k", "n", "z"))


def cong(a: Term, b: Term, n: Term) -> Prop:
    """a ≡ b (mod n): mod(a, n) = mod(b, n)."""
    return Eq(mod(a, n), mod(b, n))


def _spec(ctx: ProofContext, decl: object, *terms: Term) -> Fact:
    return ctx.spec(ctx.thm(decl), *terms)


def _ring_fact(ctx: ProofContext, t: Term, u: Term) -> Fact:
    return prove_equal(ctx, t, u)


# --- the remainder for every modulus ------------------------------------------------------------


@congruence.theorem
def div_add_mod_any() -> Prop:
    return ForAll([a, n], Eq(add(mul(n, div(a, n)), mod(a, n)), a))


@congruence.proof(div_add_mod_any)
def _prove_div_add_mod_any(ctx: ProofContext) -> None:
    a0, n0 = ctx.intro(), ctx.intro()
    at_zero, positive = ctx.cases(_spec(ctx, eq_zero_or_pos, n0))
    with ctx.focus():  # 0·0 + a = a
        ctx.rewrite(at_zero)
        ctx.rewrite(_spec(ctx, div_zero_right, a0))
        ctx.rewrite(_spec(ctx, mod_zero_right, a0))
        t, u = ctx.goals[0].target.sides
        ctx.exact(_ring_fact(ctx, t, u))
    with ctx.focus():
        nonzero = _nonzero(ctx, n0, positive)
        ctx.exact(ctx.mp(_spec(ctx, div_add_mod, a0, n0), nonzero))


def _nonzero(ctx: ProofContext, t: Term, positive: Fact) -> Fact:
    differ = ctx.have(Ne(t, zero))
    with ctx.focus():
        h = ctx.intro()
        ctx.exact(ctx.mp(_spec(ctx, not_succ_le_zero, zero), ctx.subst(h, positive)))
    return differ


@congruence.theorem
def mod_mod() -> Prop:
    return ForAll([a, n], Eq(mod(mod(a, n), n), mod(a, n)))


@congruence.proof(mod_mod)
def _prove_mod_mod(ctx: ProofContext) -> None:
    a0, n0 = ctx.intro(), ctx.intro()
    at_zero, positive = ctx.cases(_spec(ctx, eq_zero_or_pos, n0))
    with ctx.focus():
        ctx.rewrite(at_zero)
        ctx.exact(_spec(ctx, mod_zero_right, mod(a0, zero)))
    with ctx.focus():
        below = ctx.mp(_spec(ctx, mod_lt, a0, n0), _nonzero(ctx, n0, positive))
        ctx.exact(ctx.mp(_spec(ctx, mod_of_lt, mod(a0, n0), n0), below))


@congruence.theorem
def mod_add_mod_left() -> Prop:
    return ForAll([a, b, n], Eq(mod(add(mod(a, n), b), n), mod(add(a, b), n)))


@congruence.proof(mod_add_mod_left)
def _prove_mod_add_mod_left(ctx: ProofContext) -> None:
    a0, b0, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    q0, r0 = div(a0, n0), mod(a0, n0)
    total = _spec(ctx, div_add_mod_any, a0, n0)  # n·q + r = a
    regroup = _ring_fact(ctx, add(add(r0, b0), mul(n0, q0)), add(add(mul(n0, q0), r0), b0))
    whole = ctx.trans(regroup, ctx.congr(total, (z, add(z, b0))))  # (r + b) + n·q = a + b
    moved = _spec(ctx, mod_add_mul, add(r0, b0), n0, q0)  # mod((r + b) + n·q) = mod(r + b)
    ctx.exact(ctx.symm(ctx.subst(whole, moved)))


@congruence.theorem
def mod_add_mod_right() -> Prop:
    return ForAll([a, b, n], Eq(mod(add(a, mod(b, n)), n), mod(add(a, b), n)))


@congruence.proof(mod_add_mod_right)
def _prove_mod_add_mod_right(ctx: ProofContext) -> None:
    a0, b0, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    swap_inner = _ring_fact(ctx, add(a0, mod(b0, n0)), add(mod(b0, n0), a0))
    swap_outer = _ring_fact(ctx, add(b0, a0), add(a0, b0))
    ctx.rewrite(swap_inner)
    ctx.rewrite(_spec(ctx, mod_add_mod_left, b0, a0, n0))
    ctx.rewrite(swap_outer)
    ctx.rfl()


@congruence.theorem
def mod_mul_mod_left() -> Prop:
    return ForAll([a, b, n], Eq(mod(mul(mod(a, n), b), n), mod(mul(a, b), n)))


@congruence.proof(mod_mul_mod_left)
def _prove_mod_mul_mod_left(ctx: ProofContext) -> None:
    a0, b0, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    q0, r0 = div(a0, n0), mod(a0, n0)
    total = _spec(ctx, div_add_mod_any, a0, n0)  # n·q + r = a
    regroup = _ring_fact(ctx, add(mul(r0, b0), mul(n0, mul(q0, b0))), mul(add(mul(n0, q0), r0), b0))
    whole = ctx.trans(regroup, ctx.congr(total, (z, mul(z, b0))))  # r·b + n·(q·b) = a·b
    moved = _spec(ctx, mod_add_mul, mul(r0, b0), n0, mul(q0, b0))
    ctx.exact(ctx.symm(ctx.subst(whole, moved)))


@congruence.theorem
def mod_mul_mod_right() -> Prop:
    return ForAll([a, b, n], Eq(mod(mul(a, mod(b, n)), n), mod(mul(a, b), n)))


@congruence.proof(mod_mul_mod_right)
def _prove_mod_mul_mod_right(ctx: ProofContext) -> None:
    a0, b0, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.rewrite(_ring_fact(ctx, mul(a0, mod(b0, n0)), mul(mod(b0, n0), a0)))
    ctx.rewrite(_spec(ctx, mod_mul_mod_left, b0, a0, n0))
    ctx.rewrite(_ring_fact(ctx, mul(b0, a0), mul(a0, b0)))
    ctx.rfl()


# --- congruence -----------------------------------------------------------------------------------


@congruence.theorem
def cong_refl() -> Prop:
    return ForAll([a, n], cong(a, a, n))


@congruence.proof(cong_refl)
def _prove_cong_refl(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.rfl()


@congruence.theorem
def cong_symm() -> Prop:
    return ForAll([a, b, n], cong(a, b, n) >> cong(b, a, n))


@congruence.proof(cong_symm)
def _prove_cong_symm(ctx: ProofContext) -> None:
    for _ in range(3):
        ctx.intro()
    ctx.exact(ctx.symm(ctx.intro()))


@congruence.theorem
def cong_trans() -> Prop:
    return ForAll([a, b, c, n], cong(a, b, n) >> (cong(b, c, n) >> cong(a, c, n)))


@congruence.proof(cong_trans)
def _prove_cong_trans(ctx: ProofContext) -> None:
    for _ in range(4):
        ctx.intro()
    first = ctx.intro()
    ctx.exact(ctx.trans(first, ctx.intro()))


@congruence.theorem
def cong_mod() -> Prop:
    return ForAll([a, n], cong(mod(a, n), a, n))


@congruence.proof(cong_mod)
def _prove_cong_mod(ctx: ProofContext) -> None:
    a0, n0 = ctx.intro(), ctx.intro()
    ctx.exact(_spec(ctx, mod_mod, a0, n0))


@congruence.theorem
def cong_add_mul() -> Prop:
    return ForAll([a, n, k], cong(add(a, mul(n, k)), a, n))


@congruence.proof(cong_add_mul)
def _prove_cong_add_mul(ctx: ProofContext) -> None:
    a0, n0, k0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.exact(_spec(ctx, mod_add_mul, a0, n0, k0))


@congruence.theorem
def cong_zero_of_dvd() -> Prop:
    return ForAll([a, n], dvd(n, a) >> cong(a, zero, n))


@congruence.proof(cong_zero_of_dvd)
def _prove_cong_zero_of_dvd(ctx: ProofContext) -> None:
    a0, n0 = ctx.intro(), ctx.intro()
    remainder = ctx.mp(_spec(ctx, mod_eq_zero_of_dvd, a0, n0), ctx.intro())
    ctx.exact(ctx.trans(remainder, ctx.symm(_spec(ctx, mod_zero_left, n0))))


@congruence.theorem
def dvd_of_cong_zero() -> Prop:
    return ForAll([a, n], cong(a, zero, n) >> dvd(n, a))


@congruence.proof(dvd_of_cong_zero)
def _prove_dvd_of_cong_zero(ctx: ProofContext) -> None:
    a0, n0 = ctx.intro(), ctx.intro()
    same = ctx.trans(ctx.intro(), _spec(ctx, mod_zero_left, n0))  # mod(a, n) = 0
    ctx.exact(ctx.mp(_spec(ctx, dvd_of_mod_eq_zero, a0, n0), same))


@congruence.theorem
def cong_add() -> Prop:
    return ForAll(
        [a, b, c, d, n], cong(a, b, n) >> (cong(c, d, n) >> cong(add(a, c), add(b, d), n))
    )


@congruence.proof(cong_add)
def _prove_cong_add(ctx: ProofContext) -> None:
    a0, b0, c0, d0, n0 = (ctx.intro() for _ in range(5))
    first, second = ctx.intro(), ctx.intro()
    # mod(a + c) = mod(mod a + c) = mod(mod b + c) = mod(b + c) = mod(b + mod c) = … = mod(b + d)
    step1 = ctx.symm(_spec(ctx, mod_add_mod_left, a0, c0, n0))
    step2 = ctx.congr(first, (z, mod(add(z, c0), n0)))
    step3 = _spec(ctx, mod_add_mod_left, b0, c0, n0)
    step4 = ctx.symm(_spec(ctx, mod_add_mod_right, b0, c0, n0))
    step5 = ctx.congr(second, (z, mod(add(b0, z), n0)))
    step6 = _spec(ctx, mod_add_mod_right, b0, d0, n0)
    chain = step1
    for step in (step2, step3, step4, step5, step6):
        chain = ctx.trans(chain, step)
    ctx.exact(chain)


@congruence.theorem
def cong_mul() -> Prop:
    return ForAll(
        [a, b, c, d, n], cong(a, b, n) >> (cong(c, d, n) >> cong(mul(a, c), mul(b, d), n))
    )


@congruence.proof(cong_mul)
def _prove_cong_mul(ctx: ProofContext) -> None:
    a0, b0, c0, d0, n0 = (ctx.intro() for _ in range(5))
    first, second = ctx.intro(), ctx.intro()
    step1 = ctx.symm(_spec(ctx, mod_mul_mod_left, a0, c0, n0))
    step2 = ctx.congr(first, (z, mod(mul(z, c0), n0)))
    step3 = _spec(ctx, mod_mul_mod_left, b0, c0, n0)
    step4 = ctx.symm(_spec(ctx, mod_mul_mod_right, b0, c0, n0))
    step5 = ctx.congr(second, (z, mod(mul(b0, z), n0)))
    step6 = _spec(ctx, mod_mul_mod_right, b0, d0, n0)
    chain = step1
    for step in (step2, step3, step4, step5, step6):
        chain = ctx.trans(chain, step)
    ctx.exact(chain)


@congruence.theorem
def cong_add_right() -> Prop:
    return ForAll([a, b, c, n], cong(a, b, n) >> cong(add(a, c), add(b, c), n))


@congruence.proof(cong_add_right)
def _prove_cong_add_right(ctx: ProofContext) -> None:
    a0, b0, c0, n0 = (ctx.intro() for _ in range(4))
    both = _spec(ctx, cong_add, a0, b0, c0, c0, n0)
    ctx.exact(ctx.mp(ctx.mp(both, ctx.intro()), _spec(ctx, cong_refl, c0, n0)))


@congruence.theorem
def cong_mul_right() -> Prop:
    return ForAll([a, b, c, n], cong(a, b, n) >> cong(mul(a, c), mul(b, c), n))


@congruence.proof(cong_mul_right)
def _prove_cong_mul_right(ctx: ProofContext) -> None:
    a0, b0, c0, n0 = (ctx.intro() for _ in range(4))
    both = _spec(ctx, cong_mul, a0, b0, c0, c0, n0)
    ctx.exact(ctx.mp(ctx.mp(both, ctx.intro()), _spec(ctx, cong_refl, c0, n0)))


@congruence.theorem
def cong_pow() -> Prop:
    return ForAll([a, b, n, k], cong(a, b, n) >> cong(power(a, k), power(b, k), n))


@congruence.proof(cong_pow)
def _prove_cong_pow(ctx: ProofContext) -> None:
    a0, b0, n0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():  # a^0 = 1 = b^0
        ctx.intro()
        ctx.rewrite(_spec(ctx, pow_zero, a0))
        ctx.rewrite(_spec(ctx, pow_zero, b0))
        ctx.rfl()
    with ctx.focus():  # a^(k+1) = a^k · a
        k0 = ctx.intro()
        ih = ctx.intro()
        base = ctx.intro()
        ctx.rewrite(_spec(ctx, pow_succ, a0, k0))
        ctx.rewrite(_spec(ctx, pow_succ, b0, k0))
        both = _spec(ctx, cong_mul, power(a0, k0), power(b0, k0), a0, b0, n0)
        ctx.exact(ctx.mp(ctx.mp(both, ctx.mp(ih, base)), base))


# --- LaTeX display (tooling-spec §5.3) --------------------------------------------------

typeset(cong, r"#1 \equiv #2 \pmod{#3}", args=(Nat, Nat, Nat))
