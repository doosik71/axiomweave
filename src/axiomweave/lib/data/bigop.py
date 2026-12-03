"""The standard theory `data.bigop`: general finite sums and products over lists
(M14d, language-spec §26).

`bigop(op, e, f, xs)` folds `f` over `xs` with binary operation `op` and identity `e`
via `data.list.foldr`. Both finite sums (with an additive monoid) and finite products
(with a multiplicative monoid) are instances of `bigop`.
"""

from axiomweave import (
    Eq,
    ForAll,
    Fun,
    Lam,
    Prop,
    SortParam,
    Term,
    Theory,
    Var,
)
from axiomweave.language.proof import ProofContext
from axiomweave.lib.algebra.group import group, mul_assoc, mul_comm, mul_one, one_mul
from axiomweave.lib.algebra.structures import CommMonoid, Monoid
from axiomweave.lib.arithmetic.peano import (
    Nat,
    add_comm,
    mul_succ,
    mul_zero,
    zero,
)
from axiomweave.lib.arithmetic.peano import add as nat_add
from axiomweave.lib.arithmetic.peano import mul as nat_mul
from axiomweave.lib.data.list import (
    List,
    append,
    append_cons,
    append_nil_left,
    cons,
    foldr,
    foldr_cons,
    foldr_nil,
    length,
    length_cons,
    length_nil,
    list_thy,
    map_cons,
    map_list,
    map_nil,
    mem,
    mem_cons,
    nil,
    reverse,
    reverse_cons,
    reverse_nil,
)
from axiomweave.lib.hol.hol import iff_of_eq
from axiomweave.lib.numbers.quotient import chain

bigop_thy = Theory("data.bigop", imports=[list_thy, group])

A, B, C = SortParam("A"), SortParam("B"), SortParam("C")
a, x = Var("a", A), Var("x", A)
b, y = Var("b", B), Var("y", B)
xs, ys = Var("xs", List(A)), Var("ys", List(A))
op = Var("op", Fun(B, B, B))
e = Var("e", B)
f, f2 = Var("f", Fun(A, B)), Var("f2", Fun(A, B))
op_c = Var("op_c", Fun(C, C, C))
e_c = Var("e_c", C)
g_bc = Var("g", Fun(B, C))
c_nat, m, n = Var("c", Nat), Var("m", Nat), Var("n", Nat)

M = Monoid.over(B)
CM = CommMonoid.over(B)

bigop = bigop_thy.define(
    "bigop",
    [Fun(B, B, B), B, Fun(A, B), List(A)],
    B,
    lambda op_, e_, f_, xs_: foldr[A, B](Lam([a, b], op_(f_(a), b)), e_, xs_),
    params=[A, B],
)


def list_sum(add_op: Term, zero_el: Term, fn: Term, items: Term) -> Term:
    """Meta-level alias for `bigop` viewed as a finite sum."""
    return bigop(add_op, zero_el, fn, items)


def list_prod(mul_op: Term, one_el: Term, fn: Term, items: Term) -> Term:
    """Meta-level alias for `bigop` viewed as a finite product."""
    return bigop(mul_op, one_el, fn, items)


# --- definitional equations -------------------------------------------------------------


@bigop_thy.theorem
def bigop_nil() -> Prop:
    return ForAll([op, e, f], Eq(bigop[A, B](op, e, f, nil[A]()), e))


@bigop_thy.proof(bigop_nil)
def _prove_bigop_nil(ctx: ProofContext) -> None:
    op0, e0, f0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(bigop, sorts={A: A, B: B}), op0, e0, f0, nil[A]()))
    ctx.exact(ctx.spec(ctx.thm(foldr_nil, sorts={A: A, B: B}), Lam([a, b], op0(f0(a), b)), e0))


@bigop_thy.theorem
def bigop_cons() -> Prop:
    return ForAll(
        [op, e, f, x, xs],
        Eq(bigop[A, B](op, e, f, cons[A](x, xs)), op(f(x), bigop[A, B](op, e, f, xs))),
    )


@bigop_thy.proof(bigop_cons)
def _prove_bigop_cons(ctx: ProofContext) -> None:
    op0, e0, f0, x0, xs0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    ctx.rewrite(ctx.spec(ctx.thm(bigop, sorts={A: A, B: B}), op0, e0, f0, cons[A](x0, xs0)))
    ctx.rewrite(ctx.spec(ctx.thm(bigop, sorts={A: A, B: B}), op0, e0, f0, xs0))
    ctx.exact(
        ctx.spec(ctx.thm(foldr_cons, sorts={A: A, B: B}), Lam([a, b], op0(f0(a), b)), e0, x0, xs0)
    )


# --- monoid laws ------------------------------------------------------------------------


@bigop_thy.theorem
def bigop_singleton() -> Prop:
    return M.forall(ForAll([f, x], Eq(bigop[A, B](M.mul, M.one, f, cons[A](x, nil[A]())), f(x))))


@bigop_thy.proof(bigop_singleton)
def _prove_bigop_singleton(ctx: ProofContext) -> None:
    op0, e0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    f0, x0 = ctx.intro(), ctx.intro()
    m_b = Monoid(B, op0, e0)
    ctx.rewrite(ctx.spec(ctx.thm(bigop_cons, sorts={A: A, B: B}), op0, e0, f0, x0, nil[A]()))
    ctx.rewrite(ctx.spec(ctx.thm(bigop_nil, sorts={A: A, B: B}), op0, e0, f0))
    ctx.exact(m_b.use(ctx, mul_one, h, f0(x0)))


@bigop_thy.theorem
def bigop_append() -> Prop:
    return M.forall(
        ForAll(
            [f, xs, ys],
            Eq(
                bigop[A, B](M.mul, M.one, f, append[A](xs, ys)),
                M.mul(bigop[A, B](M.mul, M.one, f, xs), bigop[A, B](M.mul, M.one, f, ys)),
            ),
        )
    )


@bigop_thy.proof(bigop_append)
def _prove_bigop_append(ctx: ProofContext) -> None:
    op0, e0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    f0 = ctx.intro()
    m_b = Monoid(B, op0, e0)
    ctx.induction()
    with ctx.focus():
        ys0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(append_nil_left, sorts={A: A}), ys0))
        ctx.rewrite(ctx.spec(ctx.thm(bigop_nil, sorts={A: A, B: B}), op0, e0, f0))
        ctx.exact(ctx.symm(m_b.use(ctx, one_mul, h, bigop[A, B](op0, e0, f0, ys0))))
    with ctx.focus():
        x0, xs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        ys0 = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(append_cons, sorts={A: A}), x0, xs0, ys0))
        ctx.rewrite(
            ctx.spec(ctx.thm(bigop_cons, sorts={A: A, B: B}), op0, e0, f0, x0, append[A](xs0, ys0))
        )
        ctx.rewrite(ctx.spec(ctx.thm(bigop_cons, sorts={A: A, B: B}), op0, e0, f0, x0, xs0))
        ctx.rewrite(ctx.spec(ih, ys0))
        ctx.exact(
            ctx.symm(
                m_b.use(
                    ctx,
                    mul_assoc,
                    h,
                    f0(x0),
                    bigop[A, B](op0, e0, f0, xs0),
                    bigop[A, B](op0, e0, f0, ys0),
                )
            )
        )


@bigop_thy.theorem
def bigop_const_id() -> Prop:
    return M.forall(ForAll(xs, Eq(bigop[A, B](M.mul, M.one, Lam(x, M.one), xs), M.one)))


@bigop_thy.proof(bigop_const_id)
def _prove_bigop_const_id(ctx: ProofContext) -> None:
    op0, e0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    m_b = Monoid(B, op0, e0)
    ctx.induction()
    with ctx.focus():
        ctx.exact(ctx.spec(ctx.thm(bigop_nil, sorts={A: A, B: B}), op0, e0, Lam(x, e0)))
    with ctx.focus():
        x0, xs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(bigop_cons, sorts={A: A, B: B}), op0, e0, Lam(x, e0), x0, xs0))
        ctx.rewrite(ih)
        ctx.exact(m_b.use(ctx, one_mul, h, e0))


# --- map & congruence -------------------------------------------------------------------


@bigop_thy.theorem
def bigop_map() -> Prop:
    return ForAll(
        [op_c, e_c, g_bc, f, xs],
        Eq(
            bigop[B, C](op_c, e_c, g_bc, map_list[A, B](f, xs)),
            bigop[A, C](op_c, e_c, Lam(x, g_bc(f(x))), xs),
        ),
    )


@bigop_thy.proof(bigop_map)
def _prove_bigop_map(ctx: ProofContext) -> None:
    op0, e0, g0, f0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(ctx.spec(ctx.thm(map_nil, sorts={A: A, B: B}), f0))
        ctx.rewrite(ctx.spec(ctx.thm(bigop_nil, sorts={A: B, B: C}), op0, e0, g0))
        ctx.rewrite(ctx.spec(ctx.thm(bigop_nil, sorts={A: A, B: C}), op0, e0, Lam(x, g0(f0(x)))))
        ctx.rfl()
    with ctx.focus():
        x0, xs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(map_cons, sorts={A: A, B: B}), f0, x0, xs0))
        ctx.rewrite(
            ctx.spec(
                ctx.thm(bigop_cons, sorts={A: B, B: C}),
                op0,
                e0,
                g0,
                f0(x0),
                map_list[A, B](f0, xs0),
            )
        )
        ctx.rewrite(
            ctx.spec(ctx.thm(bigop_cons, sorts={A: A, B: C}), op0, e0, Lam(x, g0(f0(x))), x0, xs0)
        )
        ctx.rewrite(ih)
        ctx.rfl()


@bigop_thy.theorem
def bigop_congr() -> Prop:
    return ForAll(
        [op, e, f, f2, xs],
        ForAll(x, mem[A](x, xs) >> Eq(f(x), f2(x)))
        >> Eq(bigop[A, B](op, e, f, xs), bigop[A, B](op, e, f2, xs)),
    )


@bigop_thy.proof(bigop_congr)
def _prove_bigop_congr(ctx: ProofContext) -> None:
    op0, e0, f0, f20 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    ctx.induction()
    with ctx.focus():
        _ = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(bigop_nil, sorts={A: A, B: B}), op0, e0, f0))
        ctx.rewrite(ctx.spec(ctx.thm(bigop_nil, sorts={A: A, B: B}), op0, e0, f20))
        ctx.rfl()
    with ctx.focus():
        x0, xs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        h_eq = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(bigop_cons, sorts={A: A, B: B}), op0, e0, f0, x0, xs0))
        ctx.rewrite(ctx.spec(ctx.thm(bigop_cons, sorts={A: A, B: B}), op0, e0, f20, x0, xs0))
        # f0(x0) = f20(x0)
        mc_x = ctx.spec(ctx.thm(mem_cons, sorts={A: A}), x0, x0, xs0)
        mc_x_iff = ctx.mp(
            ctx.spec(
                ctx.thm(iff_of_eq),
                mem[A](x0, cons[A](x0, xs0)),
                Eq(x0, x0) | mem[A](x0, xs0),
            ),
            mc_x,
        )
        in_cons = ctx.mp(ctx.and_right(mc_x_iff), ctx.or_inl(ctx.refl(x0), mem[A](x0, xs0)))
        fx_eq = ctx.mp(ctx.spec(h_eq, x0), in_cons)
        ctx.rewrite(fx_eq)
        # Build ∀u. mem(u, xs0) → f0(u) = f20(u)
        h_tail = ctx.have(ForAll(x, mem[A](x, xs0) >> Eq(f0(x), f20(x))))
        with ctx.focus():
            u0 = ctx.intro()
            hu = ctx.intro()
            mc_u = ctx.spec(ctx.thm(mem_cons, sorts={A: A}), u0, x0, xs0)
            mc_u_iff = ctx.mp(
                ctx.spec(
                    ctx.thm(iff_of_eq),
                    mem[A](u0, cons[A](x0, xs0)),
                    Eq(u0, x0) | mem[A](u0, xs0),
                ),
                mc_u,
            )
            in_cons_u = ctx.mp(ctx.and_right(mc_u_iff), ctx.or_inr(Eq(u0, x0), hu))
            ctx.exact(ctx.mp(ctx.spec(h_eq, u0), in_cons_u))
        ctx.rewrite(ctx.mp(ih, h_tail))
        ctx.rfl()


# --- commutative monoid laws ------------------------------------------------------------


@bigop_thy.theorem
def bigop_op() -> Prop:
    return CM.forall(
        ForAll(
            [f, f2, xs],
            Eq(
                bigop[A, B](CM.mul, CM.one, Lam(x, CM.mul(f(x), f2(x))), xs),
                CM.mul(bigop[A, B](CM.mul, CM.one, f, xs), bigop[A, B](CM.mul, CM.one, f2, xs)),
            ),
        )
    )


@bigop_thy.proof(bigop_op)
def _prove_bigop_op(ctx: ProofContext) -> None:
    op0, e0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    f0, f20 = ctx.intro(), ctx.intro()
    cm_b = CommMonoid(B, op0, e0)
    m_b = cm_b.monoid
    hm = cm_b.part(ctx, h, "monoid")
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(
            ctx.spec(ctx.thm(bigop_nil, sorts={A: A, B: B}), op0, e0, Lam(x, op0(f0(x), f20(x))))
        )
        ctx.rewrite(ctx.spec(ctx.thm(bigop_nil, sorts={A: A, B: B}), op0, e0, f0))
        ctx.rewrite(ctx.spec(ctx.thm(bigop_nil, sorts={A: A, B: B}), op0, e0, f20))
        ctx.exact(ctx.symm(m_b.use(ctx, one_mul, hm, e0)))
    with ctx.focus():
        x0, xs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(
            ctx.spec(
                ctx.thm(bigop_cons, sorts={A: A, B: B}),
                op0,
                e0,
                Lam(x, op0(f0(x), f20(x))),
                x0,
                xs0,
            )
        )
        ctx.rewrite(ctx.spec(ctx.thm(bigop_cons, sorts={A: A, B: B}), op0, e0, f0, x0, xs0))
        ctx.rewrite(ctx.spec(ctx.thm(bigop_cons, sorts={A: A, B: B}), op0, e0, f20, x0, xs0))
        ctx.rewrite(ih)
        # Goal: op0(op0(a1, a2), op0(b1, b2)) = op0(op0(a1, b1), op0(a2, b2))
        a1, a2 = f0(x0), f20(x0)
        b1, b2 = bigop[A, B](op0, e0, f0, xs0), bigop[A, B](op0, e0, f20, xs0)
        # a1·a2 · (b1·b2) = a1 · (a2 · (b1·b2)) = a1 · ((a2·b1)·b2) = a1 · ((b1·a2)·b2)
        #                 = a1 · (b1 · (a2·b2)) = (a1·b1) · (a2·b2)
        u = Var("_u", B)
        s1 = m_b.use(ctx, mul_assoc, hm, a1, a2, op0(b1, b2))
        s2 = ctx.congr(ctx.symm(m_b.use(ctx, mul_assoc, hm, a2, b1, b2)), (u, op0(a1, u)))
        s3 = ctx.congr(cm_b.use(ctx, mul_comm, h, a2, b1), (u, op0(a1, op0(u, b2))))
        s4 = ctx.congr(m_b.use(ctx, mul_assoc, hm, b1, a2, b2), (u, op0(a1, u)))
        s5 = ctx.symm(m_b.use(ctx, mul_assoc, hm, a1, b1, op0(a2, b2)))
        ctx.exact(chain(ctx, s1, s2, s3, s4, s5))


@bigop_thy.theorem
def bigop_reverse() -> Prop:
    return CM.forall(
        ForAll(
            [f, xs],
            Eq(bigop[A, B](CM.mul, CM.one, f, reverse[A](xs)), bigop[A, B](CM.mul, CM.one, f, xs)),
        )
    )


@bigop_thy.proof(bigop_reverse)
def _prove_bigop_reverse(ctx: ProofContext) -> None:
    op0, e0 = ctx.intro(), ctx.intro()
    h = ctx.intro()
    f0 = ctx.intro()
    cm_b = CommMonoid(B, op0, e0)
    hm = cm_b.part(ctx, h, "monoid")
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(ctx.thm(reverse_nil, sorts={A: A}))
        ctx.rfl()
    with ctx.focus():
        x0, xs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(reverse_cons, sorts={A: A}), x0, xs0))
        ctx.rewrite(
            ctx.spec(
                ctx.mp(ctx.spec(ctx.thm(bigop_append, sorts={A: A, B: B}), op0, e0), hm),
                f0,
                reverse[A](xs0),
                cons[A](x0, nil[A]()),
            )
        )
        ctx.rewrite(ih)
        ctx.rewrite(
            ctx.spec(
                ctx.mp(ctx.spec(ctx.thm(bigop_singleton, sorts={A: A, B: B}), op0, e0), hm),
                f0,
                x0,
            )
        )
        ctx.rewrite(ctx.spec(ctx.thm(bigop_cons, sorts={A: A, B: B}), op0, e0, f0, x0, xs0))
        ctx.exact(cm_b.use(ctx, mul_comm, h, bigop[A, B](op0, e0, f0, xs0), f0(x0)))


# --- counting with Nat addition ---------------------------------------------------------


@bigop_thy.theorem
def bigop_const_nat() -> Prop:
    return ForAll(
        [c_nat, xs],
        Eq(
            bigop[A, Nat](Lam([m, n], nat_add(m, n)), zero, Lam(x, c_nat), xs),
            nat_mul(c_nat, length[A](xs)),
        ),
    )


@bigop_thy.proof(bigop_const_nat)
def _prove_bigop_const_nat(ctx: ProofContext) -> None:
    c0 = ctx.intro()
    add_lam = Lam([m, n], nat_add(m, n))
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(ctx.spec(ctx.thm(bigop_nil, sorts={A: A, B: Nat}), add_lam, zero, Lam(x, c0)))
        ctx.rewrite(ctx.thm(length_nil, sorts={A: A}))
        ctx.exact(ctx.symm(ctx.spec(ctx.thm(mul_zero), c0)))
    with ctx.focus():
        x0, xs0 = ctx.intro(), ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(
            ctx.spec(ctx.thm(bigop_cons, sorts={A: A, B: Nat}), add_lam, zero, Lam(x, c0), x0, xs0)
        )
        ctx.rewrite(ctx.spec(ctx.thm(length_cons, sorts={A: A}), x0, xs0))
        ctx.rewrite(ih)
        ctx.rewrite(ctx.spec(ctx.thm(mul_succ), c0, length[A](xs0)))
        ctx.exact(ctx.spec(ctx.thm(add_comm), c0, nat_mul(c0, length[A](xs0))))
