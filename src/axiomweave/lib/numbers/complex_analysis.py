"""Componentwise complex limits, completeness and series (M16b–c)."""

from axiomweave import And, Eq, Exists, ForAll, Fun, Lam, Prop, Term, Theory, Var
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers import complex as C
from axiomweave.lib.numbers import real as R
from axiomweave.lib.numbers import series as S
from axiomweave.lib.numbers.series import _law, _use

complex_analysis = Theory("num.complex_analysis", imports=[C.complex_theory, S.series])
Seq = Fun(N.Nat, C.Complex)
s, t = Var("s", Seq), Var("t", Seq)
z, w = Var("z", C.Complex), Var("w", C.Complex)
a, b = Var("a", S.Seq), Var("b", S.Seq)
L, M = Var("L", R.Real), Var("M", R.Real)
n = Var("n", N.Nat)


def real_parts(seq: Term) -> Term:
    k = AN._var("n", N.Nat, seq)
    return Lam(k, C.re(seq(k)))


def imag_parts(seq: Term) -> Term:
    k = AN._var("n", N.Nat, seq)
    return Lam(k, C.im(seq(k)))


def tends(seq: Term, limit: Term) -> Prop:
    return And(AN.tends(real_parts(seq), C.re(limit)), AN.tends(imag_parts(seq), C.im(limit)))


def cauchy(seq: Term) -> Prop:
    return And(AN.cauchy(real_parts(seq)), AN.cauchy(imag_parts(seq)))


def partial_sum(seq: Term, count: Term) -> Term:
    return C.mk(S.partial_sum(real_parts(seq), count), S.partial_sum(imag_parts(seq), count))


def partials(seq: Term) -> Term:
    k = AN._var("n", N.Nat, seq)
    return Lam(k, partial_sum(seq, k))


def has_sum(seq: Term, limit: Term) -> Prop:
    return tends(partials(seq), limit)


def summable(seq: Term) -> Prop:
    limit = AN._var("Z", C.Complex, seq)
    return Exists(limit, has_sum(seq, limit))


@complex_analysis.theorem
def tends_mk() -> Prop:
    return ForAll(
        [a, b, L, M],
        AN.tends(a, L) >> (AN.tends(b, M) >> tends(Lam(n, C.mk(a(n), b(n))), C.mk(L, M))),
    )


@complex_analysis.proof(tends_mk)
def _prove_tends_mk(ctx: ProofContext) -> None:
    a0, b0, l0, m0, ha, hb = (ctx.intro() for _ in range(6))
    ctx.split()
    for seq, limit, conv, projection, law in (
        (a0, l0, ha, C.re, C.re_mk),
        (b0, m0, hb, C.im, C.im_mk),
    ):
        with ctx.focus():
            target = Lam(n, projection(C.mk(a0(n), b0(n))))
            same = ctx.have(ForAll(n, Eq(seq(n), target(n))))
            with ctx.focus():
                n0 = ctx.intro()
                ctx.exact(ctx.symm(_law(ctx, law, a0(n0), b0(n0))))
            result = _use(ctx, S.tends_congr, (seq, target, limit), same, conv)
            ctx.rewrite(_law(ctx, law, l0, m0))
            ctx.exact(result)


@complex_analysis.theorem
def tends_unique() -> Prop:
    return ForAll([s, z, w], tends(s, z) >> (tends(s, w) >> Eq(z, w)))


@complex_analysis.proof(tends_unique)
def _prove_tends_unique(ctx: ProofContext) -> None:
    s0, z0, w0, hz, hw = (ctx.intro() for _ in range(5))
    hr = _use(
        ctx,
        AN.tends_unique,
        (real_parts(s0), C.re(z0), C.re(w0)),
        ctx.and_left(hz),
        ctx.and_left(hw),
    )
    hi = _use(
        ctx,
        AN.tends_unique,
        (imag_parts(s0), C.im(z0), C.im(w0)),
        ctx.and_right(hz),
        ctx.and_right(hw),
    )
    ctx.exact(_use(ctx, C.ext, (z0, w0), hr, hi))


@complex_analysis.theorem
def tends_congr() -> Prop:
    return ForAll([s, t, z], ForAll(n, Eq(s(n), t(n))) >> (tends(s, z) >> tends(t, z)))


@complex_analysis.proof(tends_congr)
def _prove_tends_congr(ctx: ProofContext) -> None:
    s0, t0, z0, same, conv = (ctx.intro() for _ in range(5))
    ctx.split()
    for parts, projection, old in (
        (real_parts, C.re, ctx.and_left(conv)),
        (imag_parts, C.im, ctx.and_right(conv)),
    ):
        with ctx.focus():
            pointwise = ctx.have(ForAll(n, Eq(parts(s0)(n), parts(t0)(n))))
            with ctx.focus():
                n0 = ctx.intro()
                ctx.exact(ctx.congr(ctx.spec(same, n0), (z, projection(z))))
            ctx.exact(
                _use(ctx, S.tends_congr, (parts(s0), parts(t0), projection(z0)), pointwise, old)
            )


@complex_analysis.theorem
def cauchy_tends() -> Prop:
    return ForAll(s, cauchy(s) >> Exists(z, tends(s, z)))


@complex_analysis.proof(cauchy_tends)
def _prove_cauchy_tends(ctx: ProofContext) -> None:
    s0, h = ctx.intro(), ctx.intro()
    l0, hr = ctx.obtain(_use(ctx, AN.cauchy_tends, (real_parts(s0),), ctx.and_left(h)))
    m0, hi = ctx.obtain(_use(ctx, AN.cauchy_tends, (imag_parts(s0),), ctx.and_right(h)))
    ctx.exists(C.mk(l0, m0))
    conv = _use(ctx, tends_mk, (real_parts(s0), imag_parts(s0), l0, m0), hr, hi)
    source = Lam(n, C.mk(C.re(s0(n)), C.im(s0(n))))
    same = ctx.have(ForAll(n, Eq(source(n), s0(n))))
    with ctx.focus():
        ctx.exact(_law(ctx, C.mk_re_im, s0(ctx.intro())))
    ctx.exact(_use(ctx, tends_congr, (source, s0, C.mk(l0, m0)), same, conv))


@complex_analysis.theorem
def has_sum_unique() -> Prop:
    return ForAll([s, z, w], has_sum(s, z) >> (has_sum(s, w) >> Eq(z, w)))


@complex_analysis.proof(has_sum_unique)
def _prove_has_sum_unique(ctx: ProofContext) -> None:
    s0, z0, w0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.exact(_law(ctx, tends_unique, partials(s0), z0, w0))


@complex_analysis.theorem
def has_sum_components() -> Prop:
    return ForAll(
        [s, L, M],
        S.has_sum(real_parts(s), L) >> (S.has_sum(imag_parts(s), M) >> has_sum(s, C.mk(L, M))),
    )


@complex_analysis.proof(has_sum_components)
def _prove_has_sum_components(ctx: ProofContext) -> None:
    s0, l0, m0, hr, hi = (ctx.intro() for _ in range(5))
    ctx.exact(
        _use(
            ctx, tends_mk, (S.partials(real_parts(s0)), S.partials(imag_parts(s0)), l0, m0), hr, hi
        )
    )


@complex_analysis.theorem
def summable_of_norm() -> Prop:
    return ForAll(s, S.summable(Lam(n, C.norm(s(n)))) >> summable(s))


@complex_analysis.proof(summable_of_norm)
def _prove_summable_of_norm(ctx: ProofContext) -> None:
    s0, hn = ctx.intro(), ctx.intro()
    norms = Lam(n, C.norm(s0(n)))
    limits = []
    for parts, law in ((real_parts, C.abs_re_le_norm), (imag_parts, C.abs_im_le_norm)):
        bound = ctx.have(ForAll(n, R.le(AN.abs_(AN.as_term(parts(s0)(n))), AN.as_term(norms(n)))))
        with ctx.focus():
            ctx.exact(_law(ctx, law, s0(ctx.intro())))
        limits.append(
            ctx.obtain(_use(ctx, S.summable_of_comparison, (parts(s0), norms), bound, hn))
        )
    (l0, hr), (m0, hi) = limits
    ctx.exists(C.mk(l0, m0))
    ctx.exact(_use(ctx, has_sum_components, (s0, l0, m0), hr, hi))


@complex_analysis.theorem
def partial_sum_zero() -> Prop:
    return ForAll(s, Eq(partial_sum(s, N.zero), C.zero))


@complex_analysis.proof(partial_sum_zero)
def _prove_partial_sum_zero(ctx: ProofContext) -> None:
    s0 = ctx.intro()
    ctx.exact(
        C._coordinate_equality(
            ctx,
            partial_sum(s0, N.zero),
            C.zero,
            _law(ctx, S.partial_sum_zero, real_parts(s0)),
            _law(ctx, S.partial_sum_zero, imag_parts(s0)),
        )
    )


@complex_analysis.theorem
def partial_sum_succ() -> Prop:
    return ForAll([s, n], Eq(partial_sum(s, N.succ(n)), C.add(partial_sum(s, n), s(n))))


@complex_analysis.proof(partial_sum_succ)
def _prove_partial_sum_succ(ctx: ProofContext) -> None:
    s0, n0 = ctx.intro(), ctx.intro()
    ctx.exact(
        C._coordinate_equality(
            ctx,
            *ctx.goals[0].target.sides,
            _law(ctx, S.partial_sum_succ, real_parts(s0), n0),
            _law(ctx, S.partial_sum_succ, imag_parts(s0), n0),
        )
    )


@complex_analysis.theorem
def partial_sum_add() -> Prop:
    return ForAll(
        [s, t, n],
        Eq(partial_sum(Lam(n, C.add(s(n), t(n))), n), C.add(partial_sum(s, n), partial_sum(t, n))),
    )


@complex_analysis.proof(partial_sum_add)
def _prove_partial_sum_add(ctx: ProofContext) -> None:
    s0, t0 = ctx.intro(), ctx.intro()
    total = Lam(n, C.add(s0(n), t0(n)))
    ctx.induction()
    with ctx.focus():
        for seq in (total, s0, t0):
            ctx.rewrite(_law(ctx, partial_sum_zero, seq))
        ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        for seq in (total, s0, t0):
            ctx.rewrite(_law(ctx, partial_sum_succ, seq, n0))
        ctx.rewrite(ih)
        ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))


@complex_analysis.theorem
def partial_sum_scale() -> Prop:
    return ForAll(
        [z, s, n], Eq(partial_sum(Lam(n, C.mul(z, s(n))), n), C.mul(z, partial_sum(s, n)))
    )


@complex_analysis.proof(partial_sum_scale)
def _prove_partial_sum_scale(ctx: ProofContext) -> None:
    z0, s0 = ctx.intro(), ctx.intro()
    scaled = Lam(n, C.mul(z0, s0(n)))
    ctx.induction()
    with ctx.focus():
        for seq in (scaled, s0):
            ctx.rewrite(_law(ctx, partial_sum_zero, seq))
        ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        for seq in (scaled, s0):
            ctx.rewrite(_law(ctx, partial_sum_succ, seq, n0))
        ctx.rewrite(ih)
        ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))


def _transport_component(
    ctx: ProofContext, seq: Term, limit: Term, real: bool, source: Term, value: Term, conv: Fact
) -> Fact:
    parts = real_parts if real else imag_parts
    target = parts(seq)
    same = ctx.have(ForAll(n, Eq(source(n), target(n))))
    with ctx.focus():
        k0 = ctx.intro()
        _, _, hr, hi = C._parts(ctx, AN.as_term(seq(k0)))
        ctx.exact(ctx.symm(hr if real else hi))
    result = _use(ctx, S.tends_congr, (source, target, value), same, conv)
    _, _, hr, hi = C._parts(ctx, limit)
    v = AN._var("limit", R.Real, seq, limit)
    return ctx.subst(ctx.symm(hr if real else hi), result, motive=(v, AN.tends(target, v)))


@complex_analysis.theorem
def tends_const() -> Prop:
    return ForAll(z, tends(Lam(n, z), z))


@complex_analysis.proof(tends_const)
def _prove_tends_const(ctx: ProofContext) -> None:
    z0 = ctx.intro()
    ctx.exact(
        ctx.and_intro(_law(ctx, AN.tends_const, C.re(z0)), _law(ctx, AN.tends_const, C.im(z0)))
    )


@complex_analysis.theorem
def tends_add() -> Prop:
    return ForAll(
        [s, t, z, w], tends(s, z) >> (tends(t, w) >> tends(Lam(n, C.add(s(n), t(n))), C.add(z, w)))
    )


@complex_analysis.proof(tends_add)
def _prove_tends_add(ctx: ProofContext) -> None:
    s0, t0, z0, w0, hs, ht = (ctx.intro() for _ in range(6))
    facts = []
    for real, parts, proj, first, second in (
        (True, real_parts, C.re, ctx.and_left(hs), ctx.and_left(ht)),
        (False, imag_parts, C.im, ctx.and_right(hs), ctx.and_right(ht)),
    ):
        conv = _use(ctx, AN.tends_add, (parts(s0), parts(t0), proj(z0), proj(w0)), first, second)
        facts.append(
            _transport_component(
                ctx,
                Lam(n, C.add(s0(n), t0(n))),
                C.add(z0, w0),
                real,
                Lam(n, R.add(proj(s0(n)), proj(t0(n)))),
                R.add(proj(z0), proj(w0)),
                conv,
            )
        )
    ctx.exact(ctx.and_intro(*facts))


@complex_analysis.theorem
def tends_mul() -> Prop:
    return ForAll(
        [s, t, z, w], tends(s, z) >> (tends(t, w) >> tends(Lam(n, C.mul(s(n), t(n))), C.mul(z, w)))
    )


@complex_analysis.proof(tends_mul)
def _prove_tends_mul(ctx: ProofContext) -> None:
    s0, t0, z0, w0, hs, ht = (ctx.intro() for _ in range(6))
    products = []
    for p, q, hp, hq in (
        (C.re, C.re, ctx.and_left(hs), ctx.and_left(ht)),
        (C.im, C.im, ctx.and_right(hs), ctx.and_right(ht)),
        (C.re, C.im, ctx.and_left(hs), ctx.and_right(ht)),
        (C.im, C.re, ctx.and_right(hs), ctx.and_left(ht)),
    ):
        left_seq, right_seq = Lam(n, p(s0(n))), Lam(n, q(t0(n)))
        products.append(
            (
                Lam(n, R.mul(p(s0(n)), q(t0(n)))),
                R.mul(p(z0), q(w0)),
                _use(ctx, AN.tends_mul, (left_seq, right_seq, p(z0), q(w0)), hp, hq),
            )
        )
    result = []
    for real, left, right, op, law in (
        (True, products[0], products[1], R.sub, AN.tends_sub),
        (False, products[2], products[3], R.add, AN.tends_add),
    ):
        first, lv, hl = left
        second, rv, hr = right
        conv = _use(ctx, law, (first, second, lv, rv), hl, hr)
        result.append(
            _transport_component(
                ctx,
                Lam(n, C.mul(s0(n), t0(n))),
                C.mul(z0, w0),
                real,
                Lam(n, op(AN.as_term(first(n)), AN.as_term(second(n)))),
                op(lv, rv),
                conv,
            )
        )
    ctx.exact(ctx.and_intro(*result))


@complex_analysis.theorem
def has_sum_add() -> Prop:
    return ForAll(
        [s, t, z, w],
        has_sum(s, z) >> (has_sum(t, w) >> has_sum(Lam(n, C.add(s(n), t(n))), C.add(z, w))),
    )


@complex_analysis.proof(has_sum_add)
def _prove_has_sum_add(ctx: ProofContext) -> None:
    s0, t0, z0, w0, hs, ht = (ctx.intro() for _ in range(6))
    total = Lam(n, C.add(s0(n), t0(n)))
    source = Lam(n, C.add(partial_sum(s0, n), partial_sum(t0, n)))
    conv = _use(ctx, tends_add, (partials(s0), partials(t0), z0, w0), hs, ht)
    same = ctx.have(ForAll(n, Eq(source(n), partial_sum(total, n))))
    with ctx.focus():
        ctx.exact(ctx.symm(_law(ctx, partial_sum_add, s0, t0, ctx.intro())))
    ctx.exact(_use(ctx, tends_congr, (source, partials(total), C.add(z0, w0)), same, conv))


@complex_analysis.theorem
def has_sum_scale() -> Prop:
    return ForAll([w, s, z], has_sum(s, z) >> has_sum(Lam(n, C.mul(w, s(n))), C.mul(w, z)))


@complex_analysis.proof(has_sum_scale)
def _prove_has_sum_scale(ctx: ProofContext) -> None:
    w0, s0, z0, hs = (ctx.intro() for _ in range(4))
    scaled = Lam(n, C.mul(w0, s0(n)))
    source = Lam(n, C.mul(w0, partial_sum(s0, n)))
    conv = _use(ctx, tends_mul, (Lam(n, w0), partials(s0), w0, z0), _law(ctx, tends_const, w0), hs)
    same = ctx.have(ForAll(n, Eq(source(n), partial_sum(scaled, n))))
    with ctx.focus():
        ctx.exact(ctx.symm(_law(ctx, partial_sum_scale, w0, s0, ctx.intro())))
    ctx.exact(_use(ctx, tends_congr, (source, partials(scaled), C.mul(w0, z0)), same, conv))
