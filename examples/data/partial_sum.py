r"""Real-valued partial sums via structural recursion into a `typedef` (M14d).

In fragment L4T, condition D10 forbids primitive recursion whose result type depends on a
`typedef` (`num.real.Real`). In fragment L5, `thy.define_ind` uses the recursor
`arith.Nat.rec` with arbitrary result type `Real`, unlocking real-valued partial sums
$\sum_{k < n} a_k$ needed for series in M16.

Run with:
    uv run axw check examples/data/partial_sum.py --policy extensional
"""

from axiomweave import EXTENSIONAL_AXIOMS, Eq, ForAll, Fun, Lam, Prop, Theory, Var
from axiomweave.language.inductive import make_nat_rec
from axiomweave.language.proof import ProofContext
from axiomweave.lib.arithmetic.peano import Nat, succ, zero
from axiomweave.lib.hol.choice import choice
from axiomweave.lib.numbers import real as R
from axiomweave.lib.numbers.quotient import chain

thy = Theory("demo.partial_sum", imports=[R.real, choice])

_, nat_rec_zero, nat_rec_succ = make_nat_rec(Nat, zero, succ)

Seq = Fun(Nat, R.Real)
a, b = Var("a", Seq), Var("b", Seq)
c = Var("c", R.Real)
k, n = Var("k", Nat), Var("n", Nat)
ih_r = Var("ih", R.Real)

partial_sum = thy.define_ind(
    "partial_sum",
    [Seq, Nat],
    R.Real,
    {
        "zero": lambda a_: R.zero,
        "succ": lambda a_, n_, ih_: R.add(ih_, a_(n_)),
    },
    on=1,
)


@thy.theorem
def partial_sum_zero() -> Prop:
    return ForAll(a, Eq(partial_sum(a, zero), R.zero))


@thy.proof(partial_sum_zero)
def _prove_partial_sum_zero(ctx: ProofContext) -> None:
    a0 = ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(partial_sum), a0, zero))
    ctx.exact(
        ctx.spec(
            ctx.thm(nat_rec_zero, sorts={"R": R.Real}),
            R.zero,
            Lam([n, ih_r], R.add(ih_r, a0(n))),
        )
    )


@thy.theorem
def partial_sum_succ() -> Prop:
    return ForAll([a, n], Eq(partial_sum(a, succ(n)), R.add(partial_sum(a, n), a(n))))


@thy.proof(partial_sum_succ)
def _prove_partial_sum_succ(ctx: ProofContext) -> None:
    a0, n0 = ctx.intro(), ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(partial_sum), a0, succ(n0)))
    ctx.rewrite(ctx.spec(ctx.thm(partial_sum), a0, n0))
    ctx.exact(
        ctx.spec(
            ctx.thm(nat_rec_succ, sorts={"R": R.Real}),
            R.zero,
            Lam([n, ih_r], R.add(ih_r, a0(n))),
            n0,
        )
    )


@thy.theorem
def partial_sum_zero_seq() -> Prop:
    return ForAll(n, Eq(partial_sum(Lam(k, R.zero), n), R.zero))


@thy.proof(partial_sum_zero_seq)
def _prove_partial_sum_zero_seq(ctx: ProofContext) -> None:
    zseq = Lam(k, R.zero)
    ctx.induction()
    with ctx.focus():
        ctx.exact(ctx.spec(ctx.thm(partial_sum_zero), zseq))
    with ctx.focus():
        n0 = ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(partial_sum_succ), zseq, n0))
        ctx.rewrite(ih)
        ctx.exact(ctx.spec(ctx.thm(R.add_zero), R.zero))


@thy.theorem
def partial_sum_add() -> Prop:
    return ForAll(
        [a, b, n],
        Eq(
            partial_sum(Lam(k, R.add(a(k), b(k))), n),
            R.add(partial_sum(a, n), partial_sum(b, n)),
        ),
    )


@thy.proof(partial_sum_add)
def _prove_partial_sum_add(ctx: ProofContext) -> None:
    a0, b0 = ctx.intro(), ctx.intro()
    ab = Lam(k, R.add(a0(k), b0(k)))
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(ctx.spec(ctx.thm(partial_sum_zero), ab))
        ctx.rewrite(ctx.spec(ctx.thm(partial_sum_zero), a0))
        ctx.rewrite(ctx.spec(ctx.thm(partial_sum_zero), b0))
        ctx.exact(ctx.symm(ctx.spec(ctx.thm(R.add_zero), R.zero)))
    with ctx.focus():
        n0 = ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(partial_sum_succ), ab, n0))
        ctx.rewrite(ctx.spec(ctx.thm(partial_sum_succ), a0, n0))
        ctx.rewrite(ctx.spec(ctx.thm(partial_sum_succ), b0, n0))
        ctx.rewrite(ih)
        # (sa + sb) + (an + bn) = (sa + an) + (sb + bn)
        sa, sb = partial_sum(a0, n0), partial_sum(b0, n0)
        an, bn = a0(n0), b0(n0)
        u = Var("_u", R.Real)
        s1 = ctx.spec(ctx.thm(R.add_assoc), sa, sb, R.add(an, bn))
        s2 = ctx.congr(
            ctx.symm(ctx.spec(ctx.thm(R.add_assoc), sb, an, bn)),
            (u, R.add(sa, u)),
        )
        s3 = ctx.congr(
            ctx.spec(ctx.thm(R.add_comm), sb, an),
            (u, R.add(sa, R.add(u, bn))),
        )
        s4 = ctx.congr(
            ctx.spec(ctx.thm(R.add_assoc), an, sb, bn),
            (u, R.add(sa, u)),
        )
        s5 = ctx.symm(ctx.spec(ctx.thm(R.add_assoc), sa, an, R.add(sb, bn)))
        ctx.exact(chain(ctx, s1, s2, s3, s4, s5))


@thy.theorem
def partial_sum_scale() -> Prop:
    return ForAll(
        [c, a, n],
        Eq(partial_sum(Lam(k, R.mul(c, a(k))), n), R.mul(c, partial_sum(a, n))),
    )


@thy.proof(partial_sum_scale)
def _prove_partial_sum_scale(ctx: ProofContext) -> None:
    c0, a0 = ctx.intro(), ctx.intro()
    ca = Lam(k, R.mul(c0, a0(k)))
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(ctx.spec(ctx.thm(partial_sum_zero), ca))
        ctx.rewrite(ctx.spec(ctx.thm(partial_sum_zero), a0))
        ctx.exact(ctx.symm(ctx.spec(ctx.thm(R.mul_zero), c0)))
    with ctx.focus():
        n0 = ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(partial_sum_succ), ca, n0))
        ctx.rewrite(ctx.spec(ctx.thm(partial_sum_succ), a0, n0))
        ctx.rewrite(ih)
        ctx.exact(ctx.symm(ctx.spec(ctx.thm(R.mul_add), c0, partial_sum(a0, n0), a0(n0))))


if __name__ == "__main__":
    report = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    print(report)
    raise SystemExit(0 if report.ok else 1)
