"""Univariate polynomials over Q (`Rat`): ring, degree, roots, derivative, Bézout GCD (M20).

Run: uv run axw check examples/algebra/poly_rat.py --policy extensional
"""

from axiomweave import And, Eq, Exists, ForAll, Lam, ProofContext, Prop, Theory, Var
from axiomweave.lib.algebra import instances as I
from axiomweave.lib.algebra import poly as P
from axiomweave.lib.algebra import poly_field as PF
from axiomweave.lib.algebra.structures import CommRing, is_comm_ring
from axiomweave.lib.arithmetic import order as NO
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.data.finset import nodup
from axiomweave.lib.data.list import List, length, mem
from axiomweave.lib.numbers.rational import Rat

thy = Theory("examples.poly_rat", imports=[PF.poly_field, I.instances])

RF = I.RAT.field
_ra, _rb = Var("ra", Rat), Var("rb", Rat)
RR = CommRing(
    Rat,
    Lam([_ra, _rb], RF.add(_ra, _rb)),
    Lam([_ra, _rb], RF.mul(_ra, _rb)),
    RF.zero,
    RF.one,
    Lam(_ra, RF.neg(_ra)),
)
PRat = P.Poly(Rat)

one_n = N.succ(N.zero)
two_n = N.succ(one_n)

# Concrete quadratic polynomial p(X) = (X - 1) · (X - (-1)) = X^2 - 1 over Q
lin_pos1 = PF.poly_lin(RF.add, RF.neg, RF.zero, RF.one, RF.one)
lin_neg1 = PF.poly_lin(RF.add, RF.neg, RF.zero, RF.one, RF.neg(RF.one))
x2_sub_1 = P.poly_mul(RF.add, RF.mul, RF.zero, lin_pos1, lin_neg1)

xs_q = Var("xs_q", List(Rat))
r_q = Var("r_q", Rat)
p_q, q_q, d_q, u_q, v_q = (Var(name, PRat) for name in ("p_q", "q_q", "d_q", "u_q", "v_q"))


@thy.theorem
def q_poly_comm_ring() -> Prop:
    return is_comm_ring(*P.poly_ring_ops(RR))


@thy.proof(q_poly_comm_ring)
def _prove_q_poly_comm_ring(ctx: ProofContext) -> None:
    hf = ctx.thm(I.rat_field)
    hr = ctx.and_left(hf)
    ctx.exact(RR.use(ctx, P.poly_is_comm_ring, hr))


@thy.theorem
def q_poly_x2_sub_1_deg() -> Prop:
    return P.has_deg(RF.zero, x2_sub_1, two_n)


@thy.proof(q_poly_x2_sub_1_deg)
def _prove_q_poly_x2_sub_1_deg(ctx: ProofContext) -> None:
    hf = ctx.thm(I.rat_field)
    h1 = RF.use(ctx, PF.has_deg_X_sub_C, hf, RF.one)
    h2 = RF.use(ctx, PF.has_deg_X_sub_C, hf, RF.neg(RF.one))
    hdeg = ctx.mp(ctx.mp(RF.use(ctx, PF.has_deg_mul, hf, lin_pos1, lin_neg1, one_n, one_n), h1), h2)
    h11 = ctx.trans(
        ctx.spec(ctx.thm(N.add_succ), one_n, N.zero),
        ctx.congr(
            ctx.spec(ctx.thm(N.add_zero), one_n), (Var("_x", N.Nat), N.succ(Var("_x", N.Nat)))
        ),
    )
    ctx.exact(
        ctx.subst(h11, hdeg, (Var("_x", N.Nat), P.has_deg(RF.zero, x2_sub_1, Var("_x", N.Nat))))
    )


@thy.theorem
def q_poly_x2_sub_1_roots() -> Prop:
    return And(
        P.is_root(RF.add, RF.mul, RF.zero, RF.one, x2_sub_1, RF.one),
        P.is_root(RF.add, RF.mul, RF.zero, RF.one, x2_sub_1, RF.neg(RF.one)),
    )


@thy.proof(q_poly_x2_sub_1_roots)
def _prove_q_poly_x2_sub_1_roots(ctx: ProofContext) -> None:
    hf = ctx.thm(I.rat_field)
    hr = ctx.and_left(hf)
    hdeg_p = ctx.thm(q_poly_x2_sub_1_deg)
    hp_poly = ctx.have(P.is_poly(RF.zero, x2_sub_1))
    with ctx.focus():
        ctx.exists(N.succ(two_n))
        ctx.exact(ctx.and_right(hdeg_p))
    h1_deg = RF.use(ctx, PF.has_deg_X_sub_C, hf, RF.one)
    h2_deg = RF.use(ctx, PF.has_deg_X_sub_C, hf, RF.neg(RF.one))
    h1_poly = ctx.have(P.is_poly(RF.zero, lin_pos1))
    with ctx.focus():
        ctx.exists(two_n)
        ctx.exact(ctx.and_right(h1_deg))
    h2_poly = ctx.have(P.is_poly(RF.zero, lin_neg1))
    with ctx.focus():
        ctx.exists(two_n)
        ctx.exact(ctx.and_right(h2_deg))
    ctx.split()
    with ctx.focus():  # 1 is a root
        hfac = ctx.and_right(ctx.mp(RF.use(ctx, PF.factor_theorem, hf, x2_sub_1, RF.one), hp_poly))
        ctx.apply(hfac)
        ctx.exists(lin_neg1)
        ctx.exact(ctx.and_intro(h2_poly, ctx.refl(x2_sub_1)))
    with ctx.focus():  # -1 is a root
        hfac = ctx.and_right(
            ctx.mp(RF.use(ctx, PF.factor_theorem, hf, x2_sub_1, RF.neg(RF.one)), hp_poly)
        )
        ctx.apply(hfac)
        ctx.exists(lin_pos1)
        ctx.exact(ctx.and_intro(h1_poly, RR.use(ctx, P.poly_mul_comm, hr, lin_pos1, lin_neg1)))


@thy.theorem
def q_poly_x2_sub_1_root_bound() -> Prop:
    return ForAll(
        xs_q,
        nodup[Rat](xs_q)
        >> (
            ForAll(
                r_q,
                mem[Rat](r_q, xs_q) >> P.is_root(RF.add, RF.mul, RF.zero, RF.one, x2_sub_1, r_q),
            )
            >> NO.le(length[Rat](xs_q), two_n)
        ),
    )


@thy.proof(q_poly_x2_sub_1_root_bound)
def _prove_q_poly_x2_sub_1_root_bound(ctx: ProofContext) -> None:
    hf = ctx.thm(I.rat_field)
    xs0 = ctx.intro()
    hnd, hroots = ctx.intro(), ctx.intro()
    ctx.exact(
        ctx.mp(
            ctx.mp(
                ctx.mp(
                    RF.use(ctx, PF.roots_card_le_deg, hf, xs0, x2_sub_1, two_n),
                    ctx.thm(q_poly_x2_sub_1_deg),
                ),
                hnd,
            ),
            hroots,
        )
    )


@thy.theorem
def q_poly_bezout_gcd() -> Prop:
    return ForAll(
        [p_q, q_q],
        P.is_poly(RF.zero, p_q)
        >> (
            P.is_poly(RF.zero, q_q)
            >> Exists(
                d_q,
                Exists(
                    u_q,
                    Exists(
                        v_q,
                        And(
                            PF.is_poly_gcd(RF.add, RF.mul, RF.zero, p_q, q_q, d_q),
                            And(
                                And(P.is_poly(RF.zero, u_q), P.is_poly(RF.zero, v_q)),
                                Eq(
                                    d_q,
                                    P.poly_add(
                                        RF.add,
                                        P.poly_mul(RF.add, RF.mul, RF.zero, u_q, p_q),
                                        P.poly_mul(RF.add, RF.mul, RF.zero, v_q, q_q),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            )
        ),
    )


@thy.proof(q_poly_bezout_gcd)
def _prove_q_poly_bezout_gcd(ctx: ProofContext) -> None:
    hf = ctx.thm(I.rat_field)
    p0, q0 = ctx.intro(), ctx.intro()
    hp, hq = ctx.intro(), ctx.intro()
    ctx.exact(ctx.mp(ctx.mp(RF.use(ctx, PF.poly_gcd_bezout, hf, p0, q0), hp), hq))
