"""Order on the natural numbers (language-spec §14.6).

`le(m, n)` and `lt(m, n)` are abbreviations outside the kernel, like the
derived connectives (specification §9, logic-spec §4): `le(m, n)` builds
`∃k:Nat. m + k = n` and `lt(m, n)` builds `le(S(m), n)`. No constants or axioms
are added, so every theorem depends only on the standard `arith` axioms.
"""

from axiomweave import Eq, Exists, ForAll, Prop, Term, Theory, Var
from axiomweave.core.expressions import _fresh_name
from axiomweave.errors import AxwTypeError
from axiomweave.language.notation import register
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.arithmetic.peano import (
    Nat,
    add,
    add_assoc,
    add_comm,
    add_right_comm,
    add_succ,
    add_zero,
    arith,
    succ,
    succ_add,
    succ_inj,
    succ_ne_zero,
    zero,
    zero_add,
)


def le(m: Term, n: Term) -> Prop:
    """m ≤ n, written ∃k:Nat. m + k = n (the bound variable avoids m's and n's names)."""
    for t in (m, n):
        if not isinstance(t, Term) or t.sort != Nat:
            raise AxwTypeError(f"le expects terms of sort Nat, got {t!r}")
    taken = {name for t in (m, n) for name, _ in t.free_vars()}
    k = Var("k" if "k" not in taken else _fresh_name("k", taken), Nat)
    return Exists(k, Eq(add(m, k), n))


def lt(m: Term, n: Term) -> Prop:
    """m < n, written S(m) ≤ n."""
    return le(succ(m), n)


order = Theory("arith.order", imports=[arith])

a, b, c, m, n = (Var(name, Nat) for name in ("a", "b", "c", "m", "n"))
z = Var("z", Nat)


def _spec(ctx: ProofContext, decl: object, *terms: Term) -> Fact:
    return ctx.spec(ctx.thm(decl), *terms)


# --- auxiliary arithmetic -------------------------------------------------------------


@order.theorem
def add_left_cancel() -> Prop:
    return ForAll([a, m, n], Eq(add(a, m), add(a, n)) >> Eq(m, n))


@order.proof(add_left_cancel)
def _prove_add_left_cancel(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():  # 0 + m = 0 + n → m = n
        m0, n0 = ctx.intro(), ctx.intro()
        h = ctx.intro()
        ctx.exact(
            ctx.trans(ctx.symm(_spec(ctx, zero_add, m0)), ctx.trans(h, _spec(ctx, zero_add, n0)))
        )
    with ctx.focus():  # S(x) + m = S(x) + n → m = n
        x = ctx.intro()
        ih = ctx.intro()
        m0, n0 = ctx.intro(), ctx.intro()
        h = ctx.intro()
        outer = ctx.trans(
            ctx.symm(_spec(ctx, succ_add, x, m0)), ctx.trans(h, _spec(ctx, succ_add, x, n0))
        )  # S(x + m) = S(x + n)
        inner = ctx.mp(_spec(ctx, succ_inj, add(x, m0), add(x, n0)), outer)
        ctx.exact(ctx.mp(ctx.spec(ih, m0, n0), inner))


@order.theorem
def add_eq_self() -> Prop:
    return ForAll([m, n], Eq(add(m, n), m) >> Eq(n, zero))


@order.proof(add_eq_self)
def _prove_add_eq_self(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    same = ctx.trans(h, ctx.symm(_spec(ctx, add_zero, m0)))  # m + n = m + 0
    ctx.exact(ctx.mp(_spec(ctx, add_left_cancel, m0, n0, zero), same))


@order.theorem
def add_eq_zero_right() -> Prop:
    return ForAll([m, n], Eq(add(m, n), zero) >> Eq(n, zero))


@order.proof(add_eq_zero_right)
def _prove_add_eq_zero_right(ctx: ProofContext) -> None:
    m0 = ctx.intro()
    ctx.induction()
    with ctx.focus():  # m + 0 = 0 → 0 = 0
        ctx.intro()
        ctx.rfl()
    with ctx.focus():  # m + S(x) = 0 is impossible
        x = ctx.intro()
        ctx.intro()
        h = ctx.intro()
        succ_zero = ctx.trans(ctx.symm(_spec(ctx, add_succ, m0, x)), h)
        bottom = ctx.mp(_spec(ctx, succ_ne_zero, add(m0, x)), succ_zero)
        ctx.exact(ctx.absurd(bottom, ctx.goals[0].target))


# --- order -------------------------------------------------------------------------


@order.theorem
def le_refl() -> Prop:
    return ForAll(n, le(n, n))


@order.proof(le_refl)
def _prove_le_refl(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.exists(zero)
    ctx.exact(_spec(ctx, add_zero, n0))


@order.theorem
def le_zero() -> Prop:
    return ForAll(n, le(zero, n))


@order.proof(le_zero)
def _prove_le_zero(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.exists(n0)
    ctx.exact(_spec(ctx, zero_add, n0))


@order.theorem
def le_succ() -> Prop:
    return ForAll(n, le(n, succ(n)))


@order.proof(le_succ)
def _prove_le_succ(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.exists(succ(zero))
    ctx.rewrite(_spec(ctx, add_succ, n0, zero))  # S(n + 0) = S(n)
    ctx.rewrite(_spec(ctx, add_zero, n0))
    ctx.rfl()


@order.theorem
def le_add() -> Prop:
    return ForAll([m, n], le(m, add(m, n)))


@order.proof(le_add)
def _prove_le_add(ctx: ProofContext) -> None:
    ctx.intro()
    n0 = ctx.intro()
    ctx.exists(n0)
    ctx.rfl()


@order.theorem
def le_trans() -> Prop:
    return ForAll([a, b, c], le(a, b) >> (le(b, c) >> le(a, c)))


@order.proof(le_trans)
def _prove_le_trans(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    ctx.intro()
    ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    k1, e1 = ctx.obtain(h1)  # a + k1 = b
    k2, e2 = ctx.obtain(h2)  # b + k2 = c
    ctx.exists(add(k1, k2))
    ctx.rewrite(_spec(ctx, add_assoc, a0, k1, k2), reverse=True)  # (a + k1) + k2 = c
    ctx.rewrite(e1)
    ctx.exact(e2)


@order.theorem
def succ_le_succ() -> Prop:
    return ForAll([m, n], le(m, n) >> le(succ(m), succ(n)))


@order.proof(succ_le_succ)
def _prove_succ_le_succ(ctx: ProofContext) -> None:
    m0 = ctx.intro()
    ctx.intro()
    k, e = ctx.obtain(ctx.intro())  # m + k = n
    ctx.exists(k)
    ctx.rewrite(_spec(ctx, succ_add, m0, k))  # S(m + k) = S(n)
    ctx.rewrite(e)
    ctx.rfl()


@order.theorem
def le_of_succ_le_succ() -> Prop:
    return ForAll([m, n], le(succ(m), succ(n)) >> le(m, n))


@order.proof(le_of_succ_le_succ)
def _prove_le_of_succ_le_succ(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    k, e = ctx.obtain(ctx.intro())  # S(m) + k = S(n)
    ctx.exists(k)
    outer = ctx.trans(ctx.symm(_spec(ctx, succ_add, m0, k)), e)  # S(m + k) = S(n)
    ctx.exact(ctx.mp(_spec(ctx, succ_inj, add(m0, k), n0), outer))


@order.theorem
def le_succ_of_le() -> Prop:
    return ForAll([m, n], le(m, n) >> le(m, succ(n)))


@order.proof(le_succ_of_le)
def _prove_le_succ_of_le(ctx: ProofContext) -> None:
    m0 = ctx.intro()
    ctx.intro()
    k, e = ctx.obtain(ctx.intro())  # m + k = n
    ctx.exists(succ(k))
    ctx.rewrite(_spec(ctx, add_succ, m0, k))  # S(m + k) = S(n)
    ctx.rewrite(e)
    ctx.rfl()


@order.theorem
def not_succ_le_zero() -> Prop:
    return ForAll(n, ~le(succ(n), zero))


@order.proof(not_succ_le_zero)
def _prove_not_succ_le_zero(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    k, e = ctx.obtain(ctx.intro())  # S(n) + k = 0
    succ_zero = ctx.trans(ctx.symm(_spec(ctx, succ_add, n0, k)), e)
    ctx.exact(ctx.mp(_spec(ctx, succ_ne_zero, add(n0, k)), succ_zero))


@order.theorem
def le_antisymm() -> Prop:
    return ForAll([m, n], le(m, n) >> (le(n, m) >> Eq(m, n)))


@order.proof(le_antisymm)
def _prove_le_antisymm(ctx: ProofContext) -> None:
    m0 = ctx.intro()
    ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    k1, e1 = ctx.obtain(h1)  # m + k1 = n
    k2, e2 = ctx.obtain(h2)  # n + k2 = m
    back = ctx.trans(ctx.congr(e1, (z, add(z, k2))), e2)  # (m + k1) + k2 = m
    loop = ctx.trans(ctx.symm(_spec(ctx, add_assoc, m0, k1, k2)), back)  # m + (k1 + k2) = m
    total = ctx.mp(_spec(ctx, add_eq_self, m0, add(k1, k2)), loop)  # k1 + k2 = 0
    swapped = ctx.trans(_spec(ctx, add_comm, k2, k1), total)  # k2 + k1 = 0
    k1_zero = ctx.mp(_spec(ctx, add_eq_zero_right, k2, k1), swapped)  # k1 = 0
    at_zero = ctx.subst(k1_zero, e1)  # m + 0 = n
    ctx.exact(ctx.trans(ctx.symm(_spec(ctx, add_zero, m0)), at_zero))


@order.theorem
def lt_irrefl() -> Prop:
    return ForAll(n, ~lt(n, n))


@order.proof(lt_irrefl)
def _prove_lt_irrefl(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    k, e = ctx.obtain(ctx.intro())  # S(n) + k = n
    shifted = ctx.trans(ctx.symm(_spec(ctx, succ_add, n0, k)), e)  # S(n + k) = n
    moved = ctx.trans(_spec(ctx, add_succ, n0, k), shifted)  # n + S(k) = n
    succ_zero = ctx.mp(_spec(ctx, add_eq_self, n0, succ(k)), moved)  # S(k) = 0
    ctx.exact(ctx.mp(_spec(ctx, succ_ne_zero, k), succ_zero))


@order.theorem
def lt_succ() -> Prop:
    return ForAll(n, lt(n, succ(n)))


@order.proof(lt_succ)
def _prove_lt_succ(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.exact(_spec(ctx, le_refl, succ(n0)))


# --- strict order, addition and totality ------------------------------------------------


@order.theorem
def not_lt_zero() -> Prop:
    return ForAll(n, ~lt(n, zero))


@order.proof(not_lt_zero)
def _prove_not_lt_zero(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    ctx.exact(_spec(ctx, not_succ_le_zero, n0))  # lt(n, 0) is le(S(n), 0)


@order.theorem
def le_of_lt() -> Prop:
    return ForAll([m, n], lt(m, n) >> le(m, n))


@order.proof(le_of_lt)
def _prove_le_of_lt(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    h = ctx.intro()  # S(m) ≤ n
    law = _spec(ctx, le_trans, m0, succ(m0), n0)
    ctx.exact(ctx.mp(ctx.mp(law, _spec(ctx, le_succ, m0)), h))


@order.theorem
def lt_of_lt_of_le() -> Prop:
    return ForAll([a, b, c], lt(a, b) >> (le(b, c) >> lt(a, c)))


@order.proof(lt_of_lt_of_le)
def _prove_lt_of_lt_of_le(ctx: ProofContext) -> None:
    a0, b0, c0 = ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    ctx.exact(ctx.mp(ctx.mp(_spec(ctx, le_trans, succ(a0), b0, c0), h1), h2))


@order.theorem
def lt_of_le_of_lt() -> Prop:
    return ForAll([a, b, c], le(a, b) >> (lt(b, c) >> lt(a, c)))


@order.proof(lt_of_le_of_lt)
def _prove_lt_of_le_of_lt(ctx: ProofContext) -> None:
    a0, b0, c0 = ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    shifted = ctx.mp(_spec(ctx, succ_le_succ, a0, b0), h1)  # S(a) ≤ S(b)
    ctx.exact(ctx.mp(ctx.mp(_spec(ctx, le_trans, succ(a0), succ(b0), c0), shifted), h2))


@order.theorem
def lt_trans() -> Prop:
    return ForAll([a, b, c], lt(a, b) >> (lt(b, c) >> lt(a, c)))


@order.proof(lt_trans)
def _prove_lt_trans(ctx: ProofContext) -> None:
    a0, b0, c0 = ctx.intro(), ctx.intro(), ctx.intro()
    h1, h2 = ctx.intro(), ctx.intro()
    weak = ctx.mp(_spec(ctx, le_of_lt, b0, c0), h2)  # b ≤ c
    ctx.exact(ctx.mp(ctx.mp(_spec(ctx, lt_of_lt_of_le, a0, b0, c0), h1), weak))


@order.theorem
def add_le_add_left() -> Prop:
    return ForAll([c, m, n], le(m, n) >> le(add(c, m), add(c, n)))


@order.proof(add_le_add_left)
def _prove_add_le_add_left(ctx: ProofContext) -> None:
    c0, m0 = ctx.intro(), ctx.intro()
    ctx.intro()
    j, e = ctx.obtain(ctx.intro())  # m + j = n
    ctx.exists(j)
    ctx.rewrite(_spec(ctx, add_assoc, c0, m0, j))  # c + (m + j) = c + n
    ctx.rewrite(e)
    ctx.rfl()


@order.theorem
def add_le_add_right() -> Prop:
    return ForAll([c, m, n], le(m, n) >> le(add(m, c), add(n, c)))


@order.proof(add_le_add_right)
def _prove_add_le_add_right(ctx: ProofContext) -> None:
    c0, m0 = ctx.intro(), ctx.intro()
    ctx.intro()
    j, e = ctx.obtain(ctx.intro())  # m + j = n
    ctx.exists(j)
    ctx.rewrite(_spec(ctx, add_right_comm, m0, c0, j))  # (m + j) + c = n + c
    ctx.rewrite(e)
    ctx.rfl()


@order.theorem
def le_total() -> Prop:
    return ForAll([m, n], le(m, n) | le(n, m))


@order.proof(le_total)
def _prove_le_total(ctx: ProofContext) -> None:
    ctx.induction()  # on m
    with ctx.focus():  # 0 ≤ n ∨ n ≤ 0
        n0 = ctx.intro()
        ctx.left()
        ctx.exact(_spec(ctx, le_zero, n0))
    with ctx.focus():
        x = ctx.intro()
        ih = ctx.intro()  # ∀n. x ≤ n ∨ n ≤ x
        ctx.induction()  # on n, as a case split
        with ctx.focus():  # S(x) ≤ 0 ∨ 0 ≤ S(x)
            ctx.right()
            ctx.exact(_spec(ctx, le_zero, succ(x)))
        with ctx.focus():  # S(x) ≤ S(y) ∨ S(y) ≤ S(x)
            y = ctx.intro()
            ctx.intro()
            left, right = ctx.cases(ctx.spec(ih, y))
            with ctx.focus():
                ctx.left()
                ctx.exact(ctx.mp(_spec(ctx, succ_le_succ, x, y), left))
            with ctx.focus():
                ctx.right()
                ctx.exact(ctx.mp(_spec(ctx, succ_le_succ, y, x), right))


@order.theorem
def le_lt_or_eq() -> Prop:
    return ForAll([m, n], le(m, n) >> (lt(m, n) | Eq(m, n)))


@order.proof(le_lt_or_eq)
def _prove_le_lt_or_eq(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    j, e = ctx.obtain(ctx.intro())  # m + j = n
    i = Var("i", Nat)
    cases = ctx.have(ForAll(i, Eq(add(m0, i), n0) >> (lt(m0, n0) | Eq(m0, n0))))
    with ctx.focus():  # split on the difference i = 0 or i = S(i')
        ctx.induction()
        with ctx.focus():  # m + 0 = n → m = n
            h = ctx.intro()
            ctx.right()
            ctx.exact(ctx.trans(ctx.symm(_spec(ctx, add_zero, m0)), h))
        with ctx.focus():  # m + S(i) = n → S(m) + i = n
            i0 = ctx.intro()
            ctx.intro()
            h = ctx.intro()
            ctx.left()
            ctx.exists(i0)
            moved = ctx.trans(ctx.symm(_spec(ctx, add_succ, m0, i0)), h)  # S(m + i) = n
            ctx.exact(ctx.trans(_spec(ctx, succ_add, m0, i0), moved))
    ctx.exact(ctx.mp(ctx.spec(cases, j), e))


@order.theorem
def lt_or_ge() -> Prop:
    return ForAll([m, n], lt(m, n) | le(n, m))


@order.proof(lt_or_ge)
def _prove_lt_or_ge(ctx: ProofContext) -> None:
    m0, n0 = ctx.intro(), ctx.intro()
    below, above = ctx.cases(_spec(ctx, le_total, m0, n0))
    with ctx.focus():  # m ≤ n: m < n or m = n
        strict, same = ctx.cases(ctx.mp(_spec(ctx, le_lt_or_eq, m0, n0), below))
        with ctx.focus():
            ctx.left()
            ctx.exact(strict)
        with ctx.focus():
            ctx.right()
            ctx.rewrite(same)  # n ≤ n
            ctx.exact(_spec(ctx, le_refl, n0))
    with ctx.focus():
        ctx.right()
        ctx.exact(above)


register(Nat, __name__, le=le, lt=lt)  # notation: m <= n, m < n (language-spec §23)
