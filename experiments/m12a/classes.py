"""M12a experiments in the current fragment L4 (roadmap M12a items 1–2).

No new kernel feature is used: integer classes and pairs are predicates, and
the operations on them are meta-level abbreviations (Python functions building
λ-terms). The theorems check that

- the class of (x1, y1) plus the class of (x2, y2) is the class of
  (x1 + x2, y1 + y2): the sum predicate is a well-formed class and does not
  depend on the representatives (`sum_rep`, `sum_is_int`), proved without any
  choice principle, extensionality or `classical.em`;
- pair predicates determine their components (`pair_inj`).

What these experiments cannot do is the subject of logic-spec §19.2: turning a
class predicate into a value of a new type, or a pair predicate into its first
component, needs a rule outside L4.

Run: uv run axw check experiments/m12a/classes.py
"""

from axiomweave import Eq, Exists, ForAll, Fun, Iff, Lam, ProofContext, Prop, Term, Theory, Var
from axiomweave.lib.arithmetic.divisibility import add_right_cancel, divisibility
from axiomweave.lib.arithmetic.peano import Nat, add

thy = Theory("experiments.m12a", imports=[divisibility])

Rel = Fun(Nat, Nat, Prop)
A, B, C = Var("A", Rel), Var("B", Rel), Var("C", Rel)
a, b, c, d = (Var(n, Nat) for n in ("a", "b", "c", "d"))
u, v, x, y = (Var(n, Nat) for n in ("u", "v", "x", "y"))
x1, y1, x2, y2 = (Var(n, Nat) for n in ("x1", "y1", "x2", "y2"))


def rep(cls: Term, x0: Term, y0: Term) -> Prop:
    """cls is the class of (x0, y0) under (x, y) ~ (u, v) ⇔ x + v = u + y."""
    return ForAll([u, v], Iff(cls(u, v), Eq(add(x0, v), add(u, y0))))  # type: ignore[arg-type]


def is_int(cls: Term) -> Prop:
    return Exists([x, y], rep(cls, x, y))


def int_sum(left: Term, right: Term) -> Term:
    """The class sum, written with an existential instead of chosen representatives."""
    body = Exists(
        [a, b, c, d],
        left(a, b) & right(c, d) & Eq(add(add(a, c), v), add(u, add(b, d))),  # type: ignore[operator]
    )
    return Lam([u, v], body)


@thy.theorem
def sum_rep() -> Prop:
    return ForAll(
        [A, B, x1, y1, x2, y2],
        rep(A, x1, y1) >> (rep(B, x2, y2) >> rep(int_sum(A, B), add(x1, x2), add(y1, y2))),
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
        both, e3 = ctx.and_left(rest), ctx.and_right(rest)  # (a + c) + v = u + (b + d)
        e1 = ctx.mp(ctx.and_left(ctx.spec(h1, a0, b0)), ctx.and_left(both))  # x1 + b = a + y1
        e2 = ctx.mp(ctx.and_left(ctx.spec(h2, c0, d0)), ctx.and_right(both))  # x2 + d = c + y2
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


def pair(first: Term, second: Term) -> Term:
    """The pair (first, second) as the predicate λx y. x = first ∧ y = second."""
    return Lam([x, y], Eq(x, first) & Eq(y, second))


@thy.theorem
def pair_inj() -> Prop:
    """Pair predicates with the same extension have the same components."""
    same = ForAll([u, v], Iff(pair(a, b)(u, v), pair(c, d)(u, v)))  # type: ignore[arg-type]
    return ForAll([a, b, c, d], same >> (Eq(a, c) & Eq(b, d)))


@thy.proof(pair_inj)
def _prove_pair_inj(ctx: ProofContext) -> None:
    a0, b0, _, _ = (ctx.intro() for _ in range(4))
    same = ctx.intro()
    forward = ctx.and_left(ctx.spec(same, a0, b0))
    ctx.exact(ctx.mp(forward, ctx.and_intro(ctx.refl(a0), ctx.refl(b0))))
