"""Type definitions and constant specifications (fragment L4T, logic-spec §19).

Run: uv run axw check examples/logic/type_definitions.py --policy extensional

The integers are the classes of the relation (x, y) ~ (u, v) ⇔ x + v = u + y on pairs
of natural numbers, written as binary predicates Nat → Nat → Prop (logic-spec §19.8).
Addition is defined without choosing representatives:

1. `int_sum` adds two classes as a predicate (a Python function building a λ-term);
2. `sum_is_int` shows that the sum of two classes is a class (no axiom beyond arithmetic);
3. the lifting law T4 of `Int` turns that into ∃g. rep(g i j) = int_sum(rep i, rep j);
4. `thy.specify` names g `add`.

`EvenInt` is then a type defined over `Int` with `add`: the chain typedef → spec →
typedef of logic-spec §19.6. Every law of a typedef depends on hol.funext and
hol.propext, so the theory is checked with the extensional policy.
"""

from axiomweave import Eq, Exists, ForAll, Fun, Iff, Lam, ProofContext, Prop, Term, Theory, Var
from axiomweave.lib.arithmetic.divisibility import add_right_cancel, divisibility
from axiomweave.lib.arithmetic.peano import Nat, add
from axiomweave.lib.hol.hol import hol

thy = Theory("examples.type_definitions", imports=[divisibility, hol])

Rel = Fun(Nat, Nat, Prop)
A, B, C = Var("A", Rel), Var("B", Rel), Var("C", Rel)
a, b, c, d = (Var(n, Nat) for n in ("a", "b", "c", "d"))
u, v, x, y = (Var(n, Nat) for n in ("u", "v", "x", "y"))
x1, y1, x2, y2 = (Var(n, Nat) for n in ("x1", "y1", "x2", "y2"))


# --- integer classes as predicates (experiments/m12a/classes.py) -------------------------


def rep_of(cls: Term, x0: Term, y0: Term) -> Prop:
    """cls is the class of (x0, y0)."""
    return ForAll([u, v], Iff(cls(u, v), Eq(add(x0, v), add(u, y0))))  # type: ignore[arg-type]


def is_int(cls: Term) -> Prop:
    return Exists([x, y], rep_of(cls, x, y))


def int_sum(left: Term, right: Term) -> Term:
    """The sum of two classes, with an existential instead of chosen representatives."""
    body = Exists(
        [a, b, c, d],
        left(a, b) & right(c, d) & Eq(add(add(a, c), v), add(u, add(b, d))),  # type: ignore[operator]
    )
    return Lam([u, v], body)


@thy.theorem
def sum_rep() -> Prop:
    """The sum of the classes of (x1, y1) and (x2, y2) is the class of their sum."""
    return ForAll(
        [A, B, x1, y1, x2, y2],
        rep_of(A, x1, y1) >> (rep_of(B, x2, y2) >> rep_of(int_sum(A, B), add(x1, x2), add(y1, y2))),
    )


@thy.proof(sum_rep)
def _prove_sum_rep(ctx: ProofContext) -> None:
    _, _, p1, q1, p2, q2 = (ctx.intro() for _ in range(6))
    h1, h2 = ctx.intro(), ctx.intro()
    u0, v0 = ctx.intro(), ctx.intro()
    ctx.split()
    with ctx.focus():  # a representative quadruple gives the summed class
        given = ctx.intro()
        a0, rest = ctx.obtain(given)
        b0, rest = ctx.obtain(rest)
        c0, rest = ctx.obtain(rest)
        d0, rest = ctx.obtain(rest)
        both, e3 = ctx.and_left(rest), ctx.and_right(rest)
        e1 = ctx.mp(ctx.and_left(ctx.spec(h1, a0, b0)), ctx.and_left(both))
        e2 = ctx.mp(ctx.and_left(ctx.spec(h2, c0, d0)), ctx.and_right(both))
        left, right = add(add(p1, p2), v0), add(u0, add(q1, q2))
        ac = add(a0, c0)
        shifted = ctx.have(Eq(add(left, ac), add(right, ac)))
        ctx.rewrite(ctx.ring_eq(add(left, ac), add(add(p1, p2), add(ac, v0))))
        ctx.rewrite(e3)
        regroup = add(add(add(p1, b0), add(p2, d0)), u0)
        ctx.rewrite(ctx.ring_eq(add(add(p1, p2), add(u0, add(b0, d0))), regroup))
        ctx.rewrite(e1)
        ctx.rewrite(e2)
        ctx.ring()
        ctx.exact(ctx.mp(ctx.spec(ctx.thm(add_right_cancel), ac, left, right), shifted))
    with ctx.focus():  # the representatives themselves are a quadruple
        given = ctx.intro()
        for witness in (p1, q1, p2, q2):
            ctx.exists(witness)
        ctx.split()
        ctx.split()
        ctx.exact(ctx.mp(ctx.and_right(ctx.spec(h1, p1, q1)), ctx.refl(add(p1, q1))))
        ctx.exact(ctx.mp(ctx.and_right(ctx.spec(h2, p2, q2)), ctx.refl(add(p2, q2))))
        ctx.exact(given)


@thy.theorem
def sum_is_int() -> Prop:
    return ForAll([A, B], is_int(A) >> (is_int(B) >> is_int(int_sum(A, B))))


@thy.proof(sum_is_int)
def _prove_sum_is_int(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    p1, rest = ctx.obtain(ctx.intro())
    q1, h1 = ctx.obtain(rest)
    p2, rest = ctx.obtain(ctx.intro())
    q2, h2 = ctx.obtain(rest)
    ctx.exists(add(p1, p2))
    ctx.exists(add(q1, q2))
    lemma = ctx.spec(ctx.thm(sum_rep), a0, b0, p1, q1, p2, q2)
    ctx.exact(ctx.mp(ctx.mp(lemma, h1), h2))


# --- the type Int and its addition -------------------------------------------------------

Int = thy.typedef("Int", Rel, Lam(C, is_int(C)))
i, j = Var("i", Int), Var("j", Int)


@thy.theorem
def add_exists() -> Prop:
    g = Var("g", Fun(Int, Int, Int))
    return Exists(g, ForAll([i, j], Eq(Int.rep(g(i, j)), int_sum(Int.rep(i), Int.rep(j)))))


@thy.proof(add_exists)
def _prove_add_exists(ctx: ProofContext) -> None:
    lift = ctx.lift(Int, Lam([i, j], int_sum(Int.rep(i), Int.rep(j))))  # T4 with σ = Int, Int
    closed = ctx.have(lift.prop.left)  # ∀i j. P(int_sum(rep i, rep j))
    with ctx.focus():
        i0, j0 = ctx.intro(), ctx.intro()
        t1 = ctx.thm(Int.pred_law)  # ∀t. P(rep t)
        step = ctx.spec(ctx.thm(sum_is_int), Int.rep(i0), Int.rep(j0))
        ctx.exact(ctx.mp(ctx.mp(step, ctx.spec(t1, i0)), ctx.spec(t1, j0)))
    ctx.exact(ctx.mp(lift, closed))


int_add = thy.specify("add", add_exists)


@thy.theorem
def rep_add() -> Prop:
    """The law of the specification: rep(add(i, j)) = int_sum(rep i, rep j)."""
    return ForAll([i, j], Eq(Int.rep(int_add(i, j)), int_sum(Int.rep(i), Int.rep(j))))


@thy.proof(rep_add)
def _prove_rep_add(ctx: ProofContext) -> None:
    ctx.exact(ctx.thm(int_add))


@thy.theorem
def int_ext() -> Prop:
    """Integers with the same class are equal (T2 with funext and propext)."""
    same = ForAll([u, v], Iff(Int.rep(i)(u, v), Int.rep(j)(u, v)))  # type: ignore[arg-type]
    return ForAll([i, j], same >> Eq(i, j))


@thy.proof(int_ext)
def _prove_int_ext(ctx: ProofContext) -> None:
    i0, j0 = ctx.intro(), ctx.intro()
    same = ctx.intro()
    ctx.apply(ctx.spec(ctx.thm(Int.inj_law), i0, j0))
    u0 = ctx.funext("u")
    v0 = ctx.funext("v")
    ctx.propext()
    ctx.exact(ctx.and_left(ctx.spec(same, u0, v0)))
    ctx.exact(ctx.and_right(ctx.spec(same, u0, v0)))


# --- a type defined over Int with add: typedef → spec → typedef ------------------------

EvenInt = thy.typedef("EvenInt", Int, Lam(i, Exists(j, Eq(i, int_add(j, j)))))
e = Var("e", EvenInt)


@thy.theorem
def even_rep() -> Prop:
    return ForAll(e, Exists(j, Eq(EvenInt.rep(e), int_add(j, j))))


@thy.proof(even_rep)
def _prove_even_rep(ctx: ProofContext) -> None:
    ctx.exact(ctx.thm(EvenInt.pred_law))


@thy.theorem
def double_exists() -> Prop:
    """Doubling lifts to EvenInt (T4 of EvenInt with σ = Int, an earlier type)."""
    double = Var("double", Fun(Int, EvenInt))
    return Exists(double, ForAll(j, Eq(EvenInt.rep(double(j)), int_add(j, j))))


@thy.proof(double_exists)
def _prove_double_exists(ctx: ProofContext) -> None:
    lift = ctx.lift(EvenInt, Lam(j, int_add(j, j)))
    closed = ctx.have(lift.prop.left)
    with ctx.focus():
        j0 = ctx.intro()
        ctx.exists(j0)
        ctx.rfl()
    ctx.exact(ctx.mp(lift, closed))


double = thy.specify("double", double_exists)
