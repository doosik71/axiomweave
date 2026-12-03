"""Natural powers and their Euclidean norms in the complex field (M16)."""

from axiomweave import Eq, ForAll, Lam, Prop, Theory, Var
from axiomweave.language.proof import ProofContext
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers import complex as C
from axiomweave.lib.numbers import power as P
from axiomweave.lib.numbers import real as R
from axiomweave.lib.numbers.series import _law, _use, nat_rec_succ, nat_rec_zero

complex_power = Theory("num.complex_power", imports=[C.complex_theory, P.power])
z = Var("z", C.Complex)
n = Var("n", N.Nat)
pow = complex_power.define_ind(
    "pow",
    [C.Complex, N.Nat],
    C.Complex,
    {"zero": lambda z_: C.one, "succ": lambda z_, n_, ih_: C.mul(ih_, z_)},
    on=1,
)


@complex_power.theorem
def pow_zero() -> Prop:
    return ForAll(z, Eq(pow(z, N.zero), C.one))


@complex_power.proof(pow_zero)
def _prove_pow_zero(ctx: ProofContext) -> None:
    z0 = ctx.intro()
    ctx.rewrite(_law(ctx, pow, z0, N.zero))
    ih = Var("ih", C.Complex)
    ctx.exact(
        ctx.spec(ctx.thm(nat_rec_zero, sorts={"R": C.Complex}), C.one, Lam([n, ih], C.mul(ih, z0)))
    )


@complex_power.theorem
def pow_succ() -> Prop:
    return ForAll([z, n], Eq(pow(z, N.succ(n)), C.mul(pow(z, n), z)))


@complex_power.proof(pow_succ)
def _prove_pow_succ(ctx: ProofContext) -> None:
    z0, n0 = ctx.intro(), ctx.intro()
    ctx.rewrite(_law(ctx, pow, z0, N.succ(n0)))
    ih = Var("ih", C.Complex)
    recurrence = ctx.spec(
        ctx.thm(nat_rec_succ, sorts={"R": C.Complex}), C.one, Lam([n, ih], C.mul(ih, z0)), n0
    )
    ctx.rewrite(recurrence)
    ctx.rewrite(_law(ctx, pow, z0, n0))
    ctx.rfl()


@complex_power.theorem
def norm_one() -> Prop:
    return Eq(C.norm(C.one), R.one)


@complex_power.proof(norm_one)
def _prove_norm_one(ctx: ProofContext) -> None:
    ctx.rewrite(_law(ctx, C.norm_of_real, R.one))
    ctx.exact(
        _use(
            ctx,
            AN.abs_of_nonneg,
            (R.one,),
            _use(ctx, R.le_of_lt, (R.zero, R.one), ctx.thm(R.zero_lt_one)),
        )
    )


@complex_power.theorem
def norm_pow() -> Prop:
    return ForAll([z, n], Eq(C.norm(pow(z, n)), P.pow(C.norm(z), n)))


@complex_power.proof(norm_pow)
def _prove_norm_pow(ctx: ProofContext) -> None:
    z0 = ctx.intro()
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(_law(ctx, pow_zero, z0))
        ctx.rewrite(_law(ctx, P.pow_zero, C.norm(z0)))
        ctx.exact(ctx.thm(norm_one))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, pow_succ, z0, n0))
        ctx.rewrite(_law(ctx, C.norm_mul, pow(z0, n0), z0))
        ctx.rewrite(_law(ctx, P.pow_succ, C.norm(z0), n0))
        ctx.rewrite(ih)
        ctx.rfl()
