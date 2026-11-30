"""The standard theory `arith.sum`: finite sums (language-spec §14.14).

A sum s(n) = Σ_{i<n} f(i) is defined once per summand with `thy.define_sum`
(language-spec §17.1), since a first-order definition cannot take the summand
as an argument. The closed forms are stated without subtraction or division:
for example Gauss's formula is 2·Σ_{i<n} i + n = n·n.
"""

from collections.abc import Callable

from axiomweave import Eq, ForAll, Prop, Term, Theory, Var
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.language.ring import prove_equal
from axiomweave.lib.arithmetic.functions import function, pow_succ, pow_zero, power
from axiomweave.lib.arithmetic.order import add_left_cancel
from axiomweave.lib.arithmetic.peano import Nat, add, mul, numeral

sum_theory = Theory("arith.sum", imports=[function])

one, two = numeral(1), numeral(2)
m, n, z = Var("m", Nat), Var("n", Nat), Var("z", Nat)

tri = sum_theory.define_sum("tri", [], lambda i: i)
odd_sum = sum_theory.define_sum("odd_sum", [], lambda i: add(mul(numeral(2), i), numeral(1)))
square_sum = sum_theory.define_sum("square_sum", [], lambda i: mul(i, i))
cube_sum = sum_theory.define_sum("cube_sum", [], lambda i: mul(i, mul(i, i)))
geom_sum = sum_theory.define_sum("geom_sum", [Nat], lambda m, i: power(m, i))


def _spec(ctx: ProofContext, decl: object, *terms: Term) -> Fact:
    return ctx.spec(ctx.thm(decl), *terms)


def _via(ctx: ProofContext, known: Fact, build: Callable[[Term], Term]) -> None:
    """Close the goal L = R from known : P = Q when L = build(P) and build(Q) = R are
    ring identities."""
    left, right = ctx.goals[0].target.sides
    p, q = known.prop.sides
    first = prove_equal(ctx, left, build(p))
    middle = ctx.congr(known, (z, build(z)))
    last = prove_equal(ctx, build(q), right)
    ctx.exact(ctx.trans(ctx.trans(first, middle), last))


def _statement(part: Prop, name: str) -> Callable[[], Prop]:
    def function_() -> Prop:
        return part

    function_.__name__ = name
    return function_


def _equations(name: str, definition: object) -> tuple[object, object]:
    """The defining equations of a sum as theorems `<name>_zero` and `<name>_succ`."""
    statement = definition.statement  # type: ignore[attr-defined]
    handles = []
    for suffix, part, right in (("zero", statement.left, False), ("succ", statement.right, True)):
        handle = sum_theory.theorem(_statement(part, f"{name}_{suffix}"))
        sum_theory.proof(handle)(_take(definition, right))
        handles.append(handle)
    return handles[0], handles[1]


def _take(definition: object, right: bool) -> Callable[[ProofContext], None]:
    def proof(ctx: ProofContext) -> None:
        both = ctx.thm(definition)
        ctx.exact(ctx.and_right(both) if right else ctx.and_left(both))

    return proof


tri_zero, tri_succ = _equations("tri", tri)
odd_sum_zero, odd_sum_succ = _equations("odd_sum", odd_sum)
square_sum_zero, square_sum_succ = _equations("square_sum", square_sum)
cube_sum_zero, cube_sum_succ = _equations("cube_sum", cube_sum)
geom_sum_zero, geom_sum_succ = _equations("geom_sum", geom_sum)


def _by_induction(
    ctx: ProofContext,
    zero_eq: object,
    succ_eq: object,
    build: Callable[[Term, Term], Callable[[Term], Term]],
    params: tuple[Term, ...] = (),
) -> None:
    """Induction on n for a closed form of a sum: the base case unfolds s(0) = 0, the step
    unfolds s(S k) = s(k) + f(k) and uses the hypothesis through `build(k, s(k))`."""
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(_spec(ctx, zero_eq, *params) if params else ctx.thm(zero_eq))
        left, right = ctx.goals[0].target.sides
        ctx.exact(prove_equal(ctx, left, right))
    with ctx.focus():
        k0 = ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(_spec(ctx, succ_eq, *params, k0))
        _via(ctx, ih, build(k0, ih.prop.sides[0]))


# --- closed forms -------------------------------------------------------------------------------


@sum_theory.theorem
def gauss() -> Prop:
    """2·Σ_{i<n} i + n = n·n."""
    return ForAll(n, Eq(add(mul(two, tri(n)), n), mul(n, n)))


@sum_theory.proof(gauss)
def _prove_gauss(ctx: ProofContext) -> None:
    # 2·(t + k) + S(k) = (2t + k) + (2k + 1), then k·k + 2k + 1 = S(k)·S(k)
    _by_induction(ctx, tri_zero, tri_succ, lambda k, _: lambda w: add(w, add(mul(two, k), one)))


@sum_theory.theorem
def odd_sum_eq() -> Prop:
    """Σ_{i<n} (2i + 1) = n·n."""
    return ForAll(n, Eq(odd_sum(n), mul(n, n)))


@sum_theory.proof(odd_sum_eq)
def _prove_odd_sum_eq(ctx: ProofContext) -> None:
    _by_induction(
        ctx, odd_sum_zero, odd_sum_succ, lambda k, _: lambda w: add(w, add(mul(two, k), one))
    )


@sum_theory.theorem
def square_sum_eq() -> Prop:
    """6·Σ_{i<n} i² + 3n² = 2n³ + n."""
    six, three = numeral(6), numeral(3)
    return ForAll(
        n,
        Eq(
            add(mul(six, square_sum(n)), mul(three, mul(n, n))),
            add(mul(two, mul(n, mul(n, n))), n),
        ),
    )


@sum_theory.proof(square_sum_eq)
def _prove_square_sum_eq(ctx: ProofContext) -> None:
    six = numeral(6)

    def build(k: Term, _: Term) -> Callable[[Term], Term]:
        # 6(s + k²) + 3(k+1)² = (6s + 3k²) + (6k² + 6k + 3)
        return lambda w: add(w, add(mul(six, mul(k, k)), add(mul(six, k), numeral(3))))

    _by_induction(ctx, square_sum_zero, square_sum_succ, build)


@sum_theory.theorem
def cube_sum_eq() -> Prop:
    """Σ_{i<n} i³ = (Σ_{i<n} i)²."""
    return ForAll(n, Eq(cube_sum(n), mul(tri(n), tri(n))))


@sum_theory.proof(cube_sum_eq)
def _prove_cube_sum_eq(ctx: ProofContext) -> None:
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(ctx.thm(cube_sum_zero))
        ctx.rewrite(ctx.thm(tri_zero))
        left, right = ctx.goals[0].target.sides
        ctx.exact(prove_equal(ctx, left, right))
    with ctx.focus():
        k0 = ctx.intro()
        ih = ctx.intro()  # cube_sum(k) = t·t
        ctx.rewrite(_spec(ctx, cube_sum_succ, k0))
        ctx.rewrite(_spec(ctx, tri_succ, k0))
        t0 = tri(k0)
        # c + k³ = t·t + k·(k·k)        (hypothesis)
        #        = t·t + k·(2t + k)     (Gauss: 2t + k = k·k)
        #        = (t + k)·(t + k)
        right = ctx.goals[0].target.sides[1]
        first = ctx.congr(ih, (z, add(z, mul(k0, mul(k0, k0)))))
        squares = ctx.symm(_spec(ctx, gauss, k0))  # k·k = 2t + k
        second = ctx.congr(squares, (z, add(mul(t0, t0), mul(k0, z))))
        last = prove_equal(ctx, add(mul(t0, t0), mul(k0, add(mul(two, t0), k0))), right)
        ctx.exact(ctx.trans(ctx.trans(first, second), last))


@sum_theory.theorem
def geom_sum_eq() -> Prop:
    """m·Σ_{i<n} mⁱ + 1 = Σ_{i<n} mⁱ + mⁿ (the geometric sum without subtraction)."""
    return ForAll([m, n], Eq(add(mul(m, geom_sum(m, n)), one), add(geom_sum(m, n), power(m, n))))


@sum_theory.proof(geom_sum_eq)
def _prove_geom_sum_eq(ctx: ProofContext) -> None:
    m0 = ctx.intro()
    ctx.induction()
    with ctx.focus():  # m·0 + 1 = 0 + m⁰
        ctx.rewrite(_spec(ctx, geom_sum_zero, m0))
        ctx.rewrite(_spec(ctx, pow_zero, m0))
        left, right = ctx.goals[0].target.sides
        ctx.exact(prove_equal(ctx, left, right))
    with ctx.focus():
        k0 = ctx.intro()
        ih = ctx.intro()  # m·s + 1 = s + mᵏ
        ctx.rewrite(_spec(ctx, geom_sum_succ, m0, k0))
        ctx.rewrite(_spec(ctx, pow_succ, m0, k0))
        p0 = power(m0, k0)
        # m·(s + p) + 1 = (m·s + 1) + m·p = (s + p) + m·p = (s + p) + p·m
        _via(ctx, ih, lambda w: add(w, mul(m0, p0)))


@sum_theory.theorem
def pow_two_sum() -> Prop:
    """Σ_{i<n} 2ⁱ + 1 = 2ⁿ."""
    return ForAll(n, Eq(add(geom_sum(two, n), one), power(two, n)))


@sum_theory.proof(pow_two_sum)
def _prove_pow_two_sum(ctx: ProofContext) -> None:
    n0 = ctx.intro()
    general = _spec(ctx, geom_sum_eq, two, n0)  # 2·s + 1 = s + 2ⁿ
    s0 = geom_sum(two, n0)
    # s + 1 + s = 2·s + 1 = s + 2ⁿ, then cancel s
    regroup = prove_equal(ctx, add(s0, add(s0, one)), add(mul(two, s0), one))
    both = ctx.trans(regroup, general)  # s + (s + 1) = s + 2ⁿ
    ctx.exact(ctx.mp(_spec(ctx, add_left_cancel, s0, add(s0, one), power(two, n0)), both))
