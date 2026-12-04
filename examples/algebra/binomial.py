"""Binomial theorem instantiated on Nat, Int and Real with the same bigop API (M18).

Run: uv run axw check examples/algebra/binomial.py --policy extensional
"""

from axiomweave import Eq, ForAll, Lam, ProofContext, Prop, Theory, Var
from axiomweave.lib.algebra import binomial as BN
from axiomweave.lib.algebra import instances as I
from axiomweave.lib.algebra import ring as RG
from axiomweave.lib.algebra.structures import CommSemiring
from axiomweave.lib.arithmetic import modular as M
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.data.bigop import bigop
from axiomweave.lib.data.fin_bigop import range_list
from axiomweave.lib.numbers import integer as Z
from axiomweave.lib.numbers import real as R

thy = Theory("examples.binomial", imports=[BN.binomial, I.instances])

k, n = Var("k", N.Nat), Var("n", N.Nat)
a_n, b_n = Var("a_n", N.Nat), Var("b_n", N.Nat)
a_z, b_z = Var("a_z", Z.Int), Var("b_z", Z.Int)
a_r, b_r = Var("a_r", R.Real), Var("b_r", R.Real)

NAT_CS = I.NAT
INT_CS = CommSemiring(Z.Int, Z.add, Z.mul, Z.zero, Z.one)
REAL_CS = CommSemiring(R.Real, R.add, R.mul, R.zero, R.one)


@thy.theorem
def binomial_nat() -> Prop:
    return ForAll(
        [a_n, b_n, n],
        Eq(
            BN.cpow[N.Nat](NAT_CS.mul, NAT_CS.one, NAT_CS.add(a_n, b_n), n),
            bigop[N.Nat, N.Nat](
                NAT_CS.add,
                NAT_CS.zero,
                Lam(
                    k,
                    BN.nsmul[N.Nat](
                        NAT_CS.add,
                        NAT_CS.zero,
                        NAT_CS.mul(
                            BN.cpow[N.Nat](NAT_CS.mul, NAT_CS.one, a_n, k),
                            BN.cpow[N.Nat](NAT_CS.mul, NAT_CS.one, b_n, M.sub(n, k)),
                        ),
                        BN.choose(n, k),
                    ),
                ),
                range_list(N.succ(n)),
            ),
        ),
    )


@thy.proof(binomial_nat)
def _prove_binomial_nat(ctx: ProofContext) -> None:
    ctx.exact(NAT_CS.use(ctx, BN.binomial_theorem, ctx.thm(I.nat_comm_semiring)))


@thy.theorem
def binomial_int() -> Prop:
    return ForAll(
        [a_z, b_z, n],
        Eq(
            BN.cpow[Z.Int](INT_CS.mul, INT_CS.one, INT_CS.add(a_z, b_z), n),
            bigop[N.Nat, Z.Int](
                INT_CS.add,
                INT_CS.zero,
                Lam(
                    k,
                    BN.nsmul[Z.Int](
                        INT_CS.add,
                        INT_CS.zero,
                        INT_CS.mul(
                            BN.cpow[Z.Int](INT_CS.mul, INT_CS.one, a_z, k),
                            BN.cpow[Z.Int](INT_CS.mul, INT_CS.one, b_z, M.sub(n, k)),
                        ),
                        BN.choose(n, k),
                    ),
                ),
                range_list(N.succ(n)),
            ),
        ),
    )


@thy.proof(binomial_int)
def _prove_binomial_int(ctx: ProofContext) -> None:
    h_cs = I.INT.ring.use(ctx, RG.comm_semiring_of_comm_ring, ctx.thm(I.int_comm_ring))
    ctx.exact(INT_CS.use(ctx, BN.binomial_theorem, h_cs))


@thy.theorem
def binomial_real() -> Prop:
    return ForAll(
        [a_r, b_r, n],
        Eq(
            BN.cpow[R.Real](REAL_CS.mul, REAL_CS.one, REAL_CS.add(a_r, b_r), n),
            bigop[N.Nat, R.Real](
                REAL_CS.add,
                REAL_CS.zero,
                Lam(
                    k,
                    BN.nsmul[R.Real](
                        REAL_CS.add,
                        REAL_CS.zero,
                        REAL_CS.mul(
                            BN.cpow[R.Real](REAL_CS.mul, REAL_CS.one, a_r, k),
                            BN.cpow[R.Real](REAL_CS.mul, REAL_CS.one, b_r, M.sub(n, k)),
                        ),
                        BN.choose(n, k),
                    ),
                ),
                range_list(N.succ(n)),
            ),
        ),
    )


@thy.proof(binomial_real)
def _prove_binomial_real(ctx: ProofContext) -> None:
    h_ring = I.REAL.field.part(ctx, ctx.thm(I.real_field), "ring")
    h_cs = I.REAL.field.ring.use(ctx, RG.comm_semiring_of_comm_ring, h_ring)
    ctx.exact(REAL_CS.use(ctx, BN.binomial_theorem, h_cs))
