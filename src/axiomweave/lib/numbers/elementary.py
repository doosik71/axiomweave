"""Independent power-series definitions of exp, cos and sin (M16d).

All three functions are specified only after convergence and uniqueness have
been proved. Cosine and sine are not defined as components of the exponential.
"""

from typing import Any

from axiomweave import Eq, Exists, ForAll, Fun, Lam, Prop, Term, Theory, Var
from axiomweave.language.proof import ProofContext
from axiomweave.lib.arithmetic import order as NO
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.hol.choice import unique_choice
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers import complex as C
from axiomweave.lib.numbers import complex_analysis as CA
from axiomweave.lib.numbers import complex_power as CP
from axiomweave.lib.numbers import power as P
from axiomweave.lib.numbers import real as R
from axiomweave.lib.numbers import series as S
from axiomweave.lib.numbers import subseries as SS
from axiomweave.lib.numbers import taylor as T
from axiomweave.lib.numbers.series import _law, _use

elementary = Theory(
    "num.elementary", imports=[CA.complex_analysis, CP.complex_power, SS.subseries, T.taylor]
)
x = Var("x", R.Real)
z = Var("z", C.Complex)
n = Var("n", N.Nat)


def exp_term(z: Term, n: Term) -> Term:
    return C.mul(CP.pow(z, n), C.of_real(R.inv(P.factorial(n))))


def cos_term(x: Term, n: Term) -> Term:
    return R.mul(P.pow(R.neg(R.one), n), T.term(x, SS.even(n)))


def sin_term(x: Term, n: Term) -> Term:
    return R.mul(P.pow(R.neg(R.one), n), T.term(x, SS.odd(n)))


def exp_terms(z: Term) -> Term:
    k = AN._var("n", N.Nat, z)
    return Lam(k, exp_term(z, k))


def cos_terms(x: Term) -> Term:
    k = AN._var("n", N.Nat, x)
    return Lam(k, cos_term(x, k))


def sin_terms(x: Term) -> Term:
    k = AN._var("n", N.Nat, x)
    return Lam(k, sin_term(x, k))


@elementary.theorem
def norm_exp_term() -> Prop:
    return ForAll([z, n], Eq(C.norm(exp_term(z, n)), T.term(C.norm(z), n)))


@elementary.proof(norm_exp_term)
def _prove_norm_exp_term(ctx: ProofContext) -> None:
    z0, n0 = ctx.intro(), ctx.intro()
    inverse = R.inv(P.factorial(n0))
    ctx.rewrite(_law(ctx, C.norm_mul, CP.pow(z0, n0), C.of_real(inverse)))
    ctx.rewrite(_law(ctx, CP.norm_pow, z0, n0))
    ctx.rewrite(_law(ctx, C.norm_of_real, inverse))
    ctx.rewrite(
        _use(
            ctx,
            AN.abs_of_nonneg,
            (inverse,),
            _use(
                ctx,
                R.le_of_lt,
                (R.zero, inverse),
                _use(ctx, AN.inv_pos, (P.factorial(n0),), _law(ctx, P.factorial_pos, n0)),
            ),
        )
    )
    ctx.rfl()


@elementary.theorem
def exp_summable() -> Prop:
    return ForAll(z, CA.summable(exp_terms(z)))


@elementary.proof(exp_summable)
def _prove_exp_summable(ctx: ProofContext) -> None:
    z0 = ctx.intro()
    majorant = Lam(n, T.term(C.norm(z0), n))
    l0, conv = ctx.obtain(
        _use(ctx, T.exponential_majorant_summable, (C.norm(z0),), _law(ctx, C.norm_nonneg, z0))
    )
    norms = Lam(n, C.norm(exp_term(z0, n)))
    same = ctx.have(ForAll(n, Eq(majorant(n), norms(n))))
    with ctx.focus():
        ctx.exact(ctx.symm(_law(ctx, norm_exp_term, z0, ctx.intro())))
    ps_same = ctx.have(ForAll(n, Eq(S.partial_sum(majorant, n), S.partial_sum(norms, n))))
    with ctx.focus():
        n0 = ctx.intro()
        ctx.exact(ctx.spec(_use(ctx, S.partial_sum_congr, (majorant, norms), same), n0))
    hn = ctx.have(S.summable(norms))
    with ctx.focus():
        ctx.exists(l0)
        ctx.exact(
            _use(ctx, S.tends_congr, (S.partials(majorant), S.partials(norms), l0), ps_same, conv)
        )
    ctx.exact(_use(ctx, CA.summable_of_norm, (exp_terms(z0),), hn))


def _trig_abs(name: str, term: Any, index: Any) -> Any:
    def statement() -> Prop:
        return ForAll([x, n], Eq(AN.abs_(term(x, n)), T.term(AN.abs_(x), index(n))))

    statement.__name__ = name
    handle = elementary.theorem(statement)

    @elementary.proof(handle)
    def proof(ctx: ProofContext) -> None:
        x0, n0 = ctx.intro(), ctx.intro()
        sign = P.pow(R.neg(R.one), n0)
        ctx.rewrite(_law(ctx, AN.abs_mul, sign, T.term(x0, index(n0))))
        ctx.rewrite(_law(ctx, P.abs_pow, R.neg(R.one), n0))
        ctx.rewrite(_law(ctx, AN.abs_neg, R.one))
        ctx.rewrite(
            _use(
                ctx,
                AN.abs_of_nonneg,
                (R.one,),
                _use(ctx, R.le_of_lt, (R.zero, R.one), ctx.thm(R.zero_lt_one)),
            )
        )
        ctx.rewrite(_law(ctx, P.one_pow, n0))
        ctx.rewrite(_law(ctx, T.abs_term, x0, index(n0)))
        ctx.exact(_law(ctx, R.one_mul, T.term(AN.abs_(x0), index(n0))))

    return handle


abs_cos_term = _trig_abs("abs_cos_term", cos_term, SS.even)
abs_sin_term = _trig_abs("abs_sin_term", sin_term, SS.odd)


def _trig_summable(name: str, terms: Any, index: Any, absolute: Any, sub: Any) -> Any:
    def statement() -> Prop:
        return ForAll(x, S.summable(terms(x)))

    statement.__name__ = name
    handle = elementary.theorem(statement)

    @elementary.proof(handle)
    def proof(ctx: ProofContext) -> None:
        x0 = ctx.intro()
        ax = AN.abs_(x0)
        source = Lam(n, T.term(ax, n))
        nonneg = _use(ctx, T.term_nonneg, (ax,), _law(ctx, AN.abs_nonneg, x0))
        conv = _use(ctx, T.exponential_majorant_summable, (ax,), _law(ctx, AN.abs_nonneg, x0))
        majorant = Lam(n, T.term(ax, index(n)))
        conv = _use(ctx, sub, (source,), nonneg, conv)
        bound = ctx.have(ForAll(n, R.le(AN.abs_(terms(x0)(n)), AN.as_term(majorant(n)))))
        with ctx.focus():
            n0 = ctx.intro()
            ctx.rewrite(_law(ctx, absolute, x0, n0))
            ctx.exact(_law(ctx, R.le_refl, AN.as_term(majorant(n0))))
        ctx.exact(_use(ctx, S.summable_of_comparison, (terms(x0), majorant), bound, conv))

    return handle


cos_summable = _trig_summable("cos_summable", cos_terms, SS.even, abs_cos_term, SS.summable_even)
sin_summable = _trig_summable("sin_summable", sin_terms, SS.odd, abs_sin_term, SS.summable_odd)


def _sum_function(
    name: str, domain: Any, codomain: Any, terms: Any, has_sum: Any, summable: Any, unique: Any
) -> Any:
    arg, value, other = Var("arg", domain), Var("value", codomain), Var("other", codomain)
    fn = Var("fn", Fun(domain, codomain))

    def statement() -> Prop:
        return Exists(fn, ForAll(arg, has_sum(terms(arg), fn(arg))))

    statement.__name__ = f"{name}_exists"
    handle = elementary.theorem(statement)

    @elementary.proof(handle)
    def proof(ctx: ProofContext) -> None:
        relation = Lam([arg, value], has_sum(terms(arg), value))
        premise = ctx.have(
            ForAll(
                arg,
                Exists(
                    value,
                    has_sum(terms(arg), value)
                    & ForAll(other, has_sum(terms(arg), other) >> Eq(other, value)),
                ),
            )
        )
        with ctx.focus():
            arg0 = ctx.intro()
            value0, conv = ctx.obtain(_law(ctx, summable, arg0))
            ctx.exists(value0)
            ctx.split()
            with ctx.focus():
                ctx.exact(conv)
            with ctx.focus():
                other0, ho = ctx.intro(), ctx.intro()
                ctx.exact(_use(ctx, unique, (terms(arg0), other0, value0), ho, conv))
        uc = ctx.spec(ctx.thm(unique_choice, sorts={"A": domain, "B": codomain}), relation)
        ctx.exact(ctx.mp(uc, premise))

    return elementary.specify(name, handle)


exp = _sum_function(
    "exp", C.Complex, C.Complex, exp_terms, CA.has_sum, exp_summable, CA.has_sum_unique
)
cos = _sum_function("cos", R.Real, R.Real, cos_terms, S.has_sum, cos_summable, S.has_sum_unique)
sin = _sum_function("sin", R.Real, R.Real, sin_terms, S.has_sum, sin_summable, S.has_sum_unique)


def imaginary(x: Term) -> Term:
    return C.mul(C.i, C.of_real(x))


@elementary.theorem
def imaginary_pow_even() -> Prop:
    return ForAll(
        [x, n],
        Eq(
            CP.pow(imaginary(x), SS.even(n)),
            C.of_real(R.mul(P.pow(R.neg(R.one), n), P.pow(x, SS.even(n)))),
        ),
    )


@elementary.proof(imaginary_pow_even)
def _prove_imaginary_pow_even(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    ctx.induction()
    with ctx.focus():
        ctx.rewrite(_law(ctx, N.add_zero, N.zero))
        ctx.rewrite(_law(ctx, CP.pow_zero, imaginary(x0)))
        for base in (x0, R.neg(R.one)):
            ctx.rewrite(_law(ctx, P.pow_zero, base))
        ctx.exact(C.ring_eq(ctx, C.one, C.of_real(R.mul(R.one, R.one))))
    with ctx.focus():
        n0, ih = ctx.intro(), ctx.intro()
        ctx.rewrite(_law(ctx, SS.even_succ, n0))
        for index in (N.succ(SS.even(n0)), SS.even(n0)):
            ctx.rewrite(_law(ctx, CP.pow_succ, imaginary(x0), index))
            ctx.rewrite(_law(ctx, P.pow_succ, x0, index))
        ctx.rewrite(ih)
        ctx.rewrite(_law(ctx, P.pow_succ, R.neg(R.one), n0))
        ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))


@elementary.theorem
def imaginary_pow_odd() -> Prop:
    return ForAll(
        [x, n],
        Eq(
            CP.pow(imaginary(x), SS.odd(n)),
            C.mul(C.i, C.of_real(R.mul(P.pow(R.neg(R.one), n), P.pow(x, SS.odd(n))))),
        ),
    )


@elementary.proof(imaginary_pow_odd)
def _prove_imaginary_pow_odd(ctx: ProofContext) -> None:
    x0, n0 = ctx.intro(), ctx.intro()
    ctx.rewrite(_law(ctx, CP.pow_succ, imaginary(x0), SS.even(n0)))
    ctx.rewrite(_law(ctx, imaginary_pow_even, x0, n0))
    ctx.rewrite(_law(ctx, P.pow_succ, x0, SS.even(n0)))
    ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))


@elementary.theorem
def exp_term_even() -> Prop:
    return ForAll([x, n], Eq(exp_term(imaginary(x), SS.even(n)), C.of_real(cos_term(x, n))))


@elementary.proof(exp_term_even)
def _prove_exp_term_even(ctx: ProofContext) -> None:
    x0, n0 = ctx.intro(), ctx.intro()
    ctx.rewrite(_law(ctx, imaginary_pow_even, x0, n0))
    ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))


@elementary.theorem
def exp_term_odd() -> Prop:
    return ForAll(
        [x, n], Eq(exp_term(imaginary(x), SS.odd(n)), C.mul(C.i, C.of_real(sin_term(x, n))))
    )


@elementary.proof(exp_term_odd)
def _prove_exp_term_odd(ctx: ProofContext) -> None:
    x0, n0 = ctx.intro(), ctx.intro()
    ctx.rewrite(_law(ctx, imaginary_pow_odd, x0, n0))
    ctx.exact(C.ring_eq(ctx, *ctx.goals[0].target.sides))


@elementary.theorem
def euler_partial_sum() -> Prop:
    return ForAll(
        [x, n],
        Eq(
            CA.partial_sum(exp_terms(imaginary(x)), SS.even(n)),
            C.mk(S.partial_sum(cos_terms(x), n), S.partial_sum(sin_terms(x), n)),
        ),
    )


@elementary.proof(euler_partial_sum)
def _prove_euler_partial_sum(ctx: ProofContext) -> None:
    x0, n0 = ctx.intro(), ctx.intro()
    seq = exp_terms(imaginary(x0))
    coordinates = []
    for projection, parts, terms in (
        (C.re, CA.real_parts, cos_terms),
        (C.im, CA.imag_parts, sin_terms),
    ):
        source = SS.paired(parts(seq))
        target = terms(x0)
        same = ctx.have(ForAll(n, Eq(source(n), target(n))))
        with ctx.focus():
            k0 = ctx.intro()
            ctx.rewrite(_law(ctx, exp_term_even, x0, k0))
            ctx.rewrite(_law(ctx, exp_term_odd, x0, k0))
            even_value, odd_value = (
                C.of_real(cos_term(x0, k0)),
                C.mul(C.i, C.of_real(sin_term(x0, k0))),
            )
            for value in (even_value, odd_value):
                _, _, real_eq, imag_eq = C._parts(ctx, value)
                pr = real_eq if projection is C.re else imag_eq
                ctx.rewrite(pr)
            ctx.ring()
        congruent = ctx.spec(_use(ctx, S.partial_sum_congr, (source, target), same), n0)
        coordinates.append(
            ctx.trans(ctx.symm(_law(ctx, SS.paired_partial_sum, parts(seq), n0)), congruent)
        )
    ctx.exact(C._coordinate_equality(ctx, *ctx.goals[0].target.sides, *coordinates))


@elementary.theorem
def euler() -> Prop:
    return ForAll(x, Eq(exp(imaginary(x)), C.add(C.of_real(cos(x)), C.mul(C.i, C.of_real(sin(x))))))


@elementary.proof(euler)
def _prove_euler(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    seq = exp_terms(imaginary(x0))
    limit = exp(imaginary(x0))
    conv = _law(ctx, exp, imaginary(x0))
    grows = ctx.have(ForAll(n, NO.le(n, SS.even(n))))
    with ctx.focus():
        k0 = ctx.intro()
        ctx.exact(_law(ctx, NO.le_add, k0, k0))
    equalities = []
    for projection, parts, terms, function, component_conv, proj_law in (
        (C.re, CA.real_parts, cos_terms, cos, ctx.and_left(conv), C.re_mk),
        (C.im, CA.imag_parts, sin_terms, sin, ctx.and_right(conv), C.im_mk),
    ):
        source = Lam(n, projection(CA.partial_sum(seq, SS.even(n))))
        target = S.partials(terms(x0))
        component_conv = _use(
            ctx,
            S.tends_subsequence,
            (parts(CA.partials(seq)), projection(limit), Lam(n, SS.even(n))),
            grows,
            component_conv,
        )
        same = ctx.have(ForAll(n, Eq(source(n), target(n))))
        with ctx.focus():
            k0 = ctx.intro()
            finite = _law(ctx, euler_partial_sum, x0, k0)
            projected = ctx.congr(finite, (z, projection(z)))
            ctx.exact(
                ctx.trans(
                    projected,
                    _law(
                        ctx,
                        proj_law,
                        S.partial_sum(cos_terms(x0), k0),
                        S.partial_sum(sin_terms(x0), k0),
                    ),
                )
            )
        transferred = _use(
            ctx, S.tends_congr, (source, target, projection(limit)), same, component_conv
        )
        equalities.append(
            _use(
                ctx,
                AN.tends_unique,
                (target, projection(limit), function(x0)),
                transferred,
                _law(ctx, function, x0),
            )
        )
    target = C.mk(cos(x0), sin(x0))
    projected_limits = []
    for fact, law in zip(equalities, (C.re_mk, C.im_mk)):
        projected_limits.append(ctx.trans(fact, ctx.symm(_law(ctx, law, cos(x0), sin(x0)))))
    to_pair = _use(ctx, C.ext, (limit, target), *projected_limits)
    ctx.exact(ctx.trans(to_pair, C.ring_eq(ctx, target, ctx.goals[0].target.sides[1])))
