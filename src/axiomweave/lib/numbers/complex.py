"""Complex numbers as a one-constructor L5 datatype over the Dedekind reals (M16b).

Algebraic identities are proved by the constructor's extensionality and real ring
proofs. The coordinate normalizer only builds proof objects; it is not trusted.
"""

from collections.abc import Callable
from typing import Any

from axiomweave import Eq, ForAll, Lam, Prop, Term, Theory, Var
from axiomweave.language.proof import Fact, ProofContext
from axiomweave.lib.algebra.field import field
from axiomweave.lib.algebra.structures import Field
from axiomweave.lib.hol.choice import choice
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers import estimates as E
from axiomweave.lib.numbers import real as R
from axiomweave.lib.numbers.quotient import app_of, congr_args
from axiomweave.lib.numbers.series import _law, _use

complex_theory = Theory("num.complex", imports=[E.estimates, choice, field])
Complex = complex_theory.inductive("Complex", [], [("mk", (R.Real, R.Real))])
mk = Complex.mk
re = complex_theory.define_ind("re", [Complex], R.Real, {"mk": lambda x, y: x})
im = complex_theory.define_ind("im", [Complex], R.Real, {"mk": lambda x, y: y})
x, y = Var("x", R.Real), Var("y", R.Real)
z, w = Var("z", Complex), Var("w", Complex)


@complex_theory.theorem
def re_mk() -> Prop:
    return ForAll([x, y], Eq(re(mk(x, y)), x))


@complex_theory.proof(re_mk)
def _prove_re_mk(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    ctx.rewrite(_law(ctx, re, mk(x0, y0)))
    ctx.exact(ctx.spec(ctx.thm(Complex.rec_law("mk"), sorts={"R": R.Real}), Lam([x, y], x), x0, y0))


@complex_theory.theorem
def im_mk() -> Prop:
    return ForAll([x, y], Eq(im(mk(x, y)), y))


@complex_theory.proof(im_mk)
def _prove_im_mk(ctx: ProofContext) -> None:
    x0, y0 = ctx.intro(), ctx.intro()
    ctx.rewrite(_law(ctx, im, mk(x0, y0)))
    ctx.exact(ctx.spec(ctx.thm(Complex.rec_law("mk"), sorts={"R": R.Real}), Lam([x, y], y), x0, y0))


@complex_theory.theorem
def mk_re_im() -> Prop:
    return ForAll(z, Eq(mk(re(z), im(z)), z))


@complex_theory.proof(mk_re_im)
def _prove_mk_re_im(ctx: ProofContext) -> None:
    z0 = ctx.intro()
    ctx.cases(z0)
    x0, y0 = ctx.intro(), ctx.intro()
    ctx.rewrite(_law(ctx, re_mk, x0, y0))
    ctx.rewrite(_law(ctx, im_mk, x0, y0))
    ctx.rfl()


@complex_theory.theorem
def ext() -> Prop:
    return ForAll([z, w], Eq(re(z), re(w)) >> (Eq(im(z), im(w)) >> Eq(z, w)))


@complex_theory.proof(ext)
def _prove_ext(ctx: ProofContext) -> None:
    z0, w0, hr, hi = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    ctx.rewrite(_law(ctx, mk_re_im, z0), reverse=True)
    ctx.rewrite(_law(ctx, mk_re_im, w0), reverse=True)
    ctx.rewrite(hr)
    ctx.rewrite(hi)
    ctx.rfl()


_operations: list[tuple[Any, Callable[..., tuple[Term, Term]], Any, Any]] = []


def _operation(name: str, arity: int, formula: Callable[..., tuple[Term, Term]]) -> Any:
    def coordinates(*args: Term) -> tuple[Term, Term]:
        return formula(*(part for a in args for part in (re(a), im(a))))

    body = (lambda a: mk(*coordinates(a))) if arity == 1 else (lambda a, b: mk(*coordinates(a, b)))
    op = complex_theory.define(name, [Complex] * arity, Complex, body)
    variables = [Var(f"z{i}", Complex) for i in range(arity)]
    laws = []

    def projection_rule(axis: int, projection: Any, law: Any) -> Any:
        def statement() -> Prop:
            return ForAll(variables, Eq(projection(op(*variables)), coordinates(*variables)[axis]))

        statement.__name__ = ("re_" if axis == 0 else "im_") + name
        handle = complex_theory.theorem(statement)

        def proof(ctx: ProofContext) -> None:
            args = [ctx.intro() for _ in variables]
            ctx.rewrite(_law(ctx, op, *args))
            ctx.exact(_law(ctx, law, *coordinates(*args)))

        complex_theory.proof(handle)(proof)
        return handle

    for axis, projection, law in ((0, re, re_mk), (1, im, im_mk)):
        laws.append(projection_rule(axis, projection, law))
    _operations.append((op, formula, *laws))
    return op


add = _operation("add", 2, lambda a, b, c, d: (R.add(a, c), R.add(b, d)))
neg = _operation("neg", 1, lambda a, b: (R.neg(a), R.neg(b)))
mul = _operation(
    "mul", 2, lambda a, b, c, d: (R.sub(R.mul(a, c), R.mul(b, d)), R.add(R.mul(a, d), R.mul(b, c)))
)
conj = _operation("conj", 1, lambda a, b: (a, R.neg(b)))


def _inverse_parts(a: Term, b: Term) -> tuple[Term, Term]:
    inverse = R.inv(R.add(R.mul(a, a), R.mul(b, b)))
    return R.mul(a, inverse), R.neg(R.mul(b, inverse))


inv = _operation("inv", 1, _inverse_parts)
zero, one, i = mk(R.zero, R.zero), mk(R.one, R.zero), mk(R.zero, R.one)


def of_real(x: Term) -> Term:
    return mk(x, R.zero)


def sub(z: Term, w: Term) -> Term:
    return add(z, neg(w))


def div(z: Term, w: Term) -> Term:
    return mul(z, inv(w))


def norm_sq(z: Term) -> Term:
    return R.add(R.mul(re(z), re(z)), R.mul(im(z), im(z)))


def norm(z: Term) -> Term:
    return R.sqrt(norm_sq(z))


def _parts(ctx: ProofContext, t: Term) -> tuple[Term, Term, Fact, Fact]:
    args = app_of(t, mk)
    if args is not None:
        return args[0], args[1], _law(ctx, re_mk, *args), _law(ctx, im_mk, *args)
    for op, formula, rlaw, ilaw in _operations:
        args = app_of(t, op)
        if args is None:
            continue
        children = [_parts(ctx, arg) for arg in args]
        raw = tuple(part for arg in args for part in (re(arg), im(arg)))
        values = tuple(part for child in children for part in child[:2])
        facts = tuple(fact for child in children for fact in child[2:])
        xr, xi = formula(*values)
        er = congr_args(ctx, lambda *parts, fn=formula: fn(*parts)[0], raw, facts)
        ei = congr_args(ctx, lambda *parts, fn=formula: fn(*parts)[1], raw, facts)
        return xr, xi, ctx.trans(_law(ctx, rlaw, *args), er), ctx.trans(_law(ctx, ilaw, *args), ei)
    return re(t), im(t), ctx.refl(re(t)), ctx.refl(im(t))


def _coordinate_equality(
    ctx: ProofContext, lhs: Term, rhs: Term, real_eq: Fact, imag_eq: Fact
) -> Fact:
    _, _, lr, li = _parts(ctx, lhs)
    _, _, rr, ri = _parts(ctx, rhs)
    er = ctx.trans(lr, ctx.trans(real_eq, ctx.symm(rr)))
    ei = ctx.trans(li, ctx.trans(imag_eq, ctx.symm(ri)))
    return _use(ctx, ext, (lhs, rhs), er, ei)


def ring_eq(ctx: ProofContext, lhs: Term, rhs: Term) -> Fact:
    a, b, _, _ = _parts(ctx, lhs)
    c, d, _, _ = _parts(ctx, rhs)
    return _coordinate_equality(ctx, lhs, rhs, R.ring_eq(ctx, a, c), R.ring_eq(ctx, b, d))


def real_ring_eq(ctx: ProofContext, lhs: Term, rhs: Term) -> Fact:
    """Prove a real polynomial identity containing projections of complex terms.

    Coordinate expansion uses the projection theorems; the final real identity
    uses the existing proof-producing ring normalizer.
    """

    def expand(term: Term) -> Fact:
        for projection, axis in ((re, 0), (im, 1)):
            args = app_of(term, projection)
            if args is not None:
                _, _, real_eq, imag_eq = _parts(ctx, args[0])
                return real_eq if axis == 0 else imag_eq
        for op in (R.add, R.mul, R.neg):
            args = app_of(term, op)
            if args is not None:
                return congr_args(ctx, op, args, [expand(arg) for arg in args])
        return ctx.refl(term)

    left, right = expand(lhs), expand(rhs)
    return ctx.trans(
        left, ctx.trans(R.ring_eq(ctx, left.prop.sides[1], right.prop.sides[1]), ctx.symm(right))
    )


def _identity(name: str, count: int, build: Callable[..., tuple[Term, Term]]) -> Any:
    variables = [Var(f"v{j}", Complex) for j in range(count)]

    def statement() -> Prop:
        value = Eq(*build(*variables))
        return ForAll(variables, value) if variables else value

    statement.__name__ = name
    handle = complex_theory.theorem(statement)

    @complex_theory.proof(handle)
    def proof(ctx: ProofContext) -> None:
        args = [ctx.intro() for _ in variables]
        ctx.exact(ring_eq(ctx, *build(*args)))

    return handle


add_assoc = _identity("add_assoc", 3, lambda a, b, c: (add(add(a, b), c), add(a, add(b, c))))
add_comm = _identity("add_comm", 2, lambda a, b: (add(a, b), add(b, a)))
add_zero = _identity("add_zero", 1, lambda a: (add(a, zero), a))
zero_add = _identity("zero_add", 1, lambda a: (add(zero, a), a))
add_neg = _identity("add_neg", 1, lambda a: (add(a, neg(a)), zero))
neg_add_self = _identity("neg_add_self", 1, lambda a: (add(neg(a), a), zero))
neg_neg = _identity("neg_neg", 1, lambda a: (neg(neg(a)), a))
mul_assoc = _identity("mul_assoc", 3, lambda a, b, c: (mul(mul(a, b), c), mul(a, mul(b, c))))
mul_comm = _identity("mul_comm", 2, lambda a, b: (mul(a, b), mul(b, a)))
mul_one = _identity("mul_one", 1, lambda a: (mul(a, one), a))
one_mul = _identity("one_mul", 1, lambda a: (mul(one, a), a))
mul_zero = _identity("mul_zero", 1, lambda a: (mul(a, zero), zero))
zero_mul = _identity("zero_mul", 1, lambda a: (mul(zero, a), zero))
mul_add = _identity("mul_add", 3, lambda a, b, c: (mul(a, add(b, c)), add(mul(a, b), mul(a, c))))
conj_conj = _identity("conj_conj", 1, lambda a: (conj(conj(a)), a))
conj_add = _identity("conj_add", 2, lambda a, b: (conj(add(a, b)), add(conj(a), conj(b))))
conj_mul = _identity("conj_mul", 2, lambda a, b: (conj(mul(a, b)), mul(conj(a), conj(b))))
i_sq = _identity("i_sq", 0, lambda: (mul(i, i), neg(one)))

COMPLEX = Field(Complex, add, mul, zero, one, neg, inv)


@complex_theory.theorem
def complex_comm_ring() -> Prop:
    return COMPLEX.ring.holds


@complex_theory.proof(complex_comm_ring)
def _prove_comm_ring(ctx: ProofContext) -> None:
    def close() -> None:
        goal = ctx._current().target
        if goal.tag == "and":
            ctx.split()
            close()
            close()
        elif goal.tag == "forall":
            ctx.intro()
            close()
        else:
            ctx.exact(ring_eq(ctx, *goal.sides))

    close()


@complex_theory.theorem
def norm_sq_nonneg() -> Prop:
    return ForAll(z, R.le(R.zero, norm_sq(z)))


@complex_theory.proof(norm_sq_nonneg)
def _prove_norm_sq_nonneg(ctx: ProofContext) -> None:
    z0 = ctx.intro()
    ctx.exact(
        _use(
            ctx,
            R.add_nonneg,
            (R.mul(re(z0), re(z0)), R.mul(im(z0), im(z0))),
            _law(ctx, AN.sq_nonneg, re(z0)),
            _law(ctx, AN.sq_nonneg, im(z0)),
        )
    )


@complex_theory.theorem
def zero_ne_one() -> Prop:
    return ~Eq(zero, one)


@complex_theory.proof(zero_ne_one)
def _prove_zero_ne_one(ctx: ProofContext) -> None:
    equal = ctx.intro()
    same = ctx.congr(equal, (z, re(z)))
    same = ctx.trans(
        ctx.symm(_law(ctx, re_mk, R.zero, R.zero)), ctx.trans(same, _law(ctx, re_mk, R.one, R.zero))
    )
    ctx.exact(ctx.mp(ctx.thm(R.zero_ne_one), same))


@complex_theory.theorem
def norm_sq_eq_zero() -> Prop:
    return ForAll(z, Eq(norm_sq(z), R.zero) >> Eq(z, zero))


@complex_theory.proof(norm_sq_eq_zero)
def _prove_norm_sq_zero(ctx: ProofContext) -> None:
    z0, hz = ctx.intro(), ctx.intro()
    a, b = re(z0), im(z0)
    aa, bb = R.mul(a, a), R.mul(b, b)
    ha, hb = _law(ctx, AN.sq_nonneg, a), _law(ctx, AN.sq_nonneg, b)
    left = _use(ctx, R.le_add_of_nonneg, (bb, aa), hb)
    left = ctx.subst(_law(ctx, R.add_comm, bb, aa), left)
    left = ctx.subst(hz, left)
    right = ctx.subst(hz, _use(ctx, R.le_add_of_nonneg, (aa, bb), ha))
    ea = _use(ctx, E.square_eq_zero, (a,), _use(ctx, R.le_antisymm, (aa, R.zero), left, ha))
    eb = _use(ctx, E.square_eq_zero, (b,), _use(ctx, R.le_antisymm, (bb, R.zero), right, hb))
    ctx.exact(_coordinate_equality(ctx, z0, zero, ea, eb))


@complex_theory.theorem
def mul_inv() -> Prop:
    return ForAll(z, ~Eq(z, zero) >> Eq(mul(z, inv(z)), one))


@complex_theory.proof(mul_inv)
def _prove_mul_inv(ctx: ProofContext) -> None:
    z0, hz = ctx.intro(), ctx.intro()
    nonzero = ctx.have(~Eq(norm_sq(z0), R.zero))
    with ctx.focus():
        h = ctx.intro()
        ctx.exact(ctx.mp(hz, _use(ctx, norm_sq_eq_zero, (z0,), h)))
    unit = _use(ctx, R.mul_inv, (norm_sq(z0),), nonzero)
    result = mul(z0, inv(z0))
    a, b, _, _ = _parts(ctx, result)
    er = R.linear(ctx, a, R.one, [(unit, R.one)])
    ei = R.ring_eq(ctx, b, R.zero)
    ctx.exact(_coordinate_equality(ctx, result, one, er, ei))


inv_zero = _identity("inv_zero", 0, lambda: (inv(zero), zero))


@complex_theory.theorem
def complex_field() -> Prop:
    return COMPLEX.holds


@complex_theory.proof(complex_field)
def _prove_field(ctx: ProofContext) -> None:
    ctx.exact(
        ctx.and_intro(
            ctx.thm(complex_comm_ring), ctx.and_intro(ctx.thm(zero_ne_one), ctx.thm(mul_inv))
        )
    )


def _norm_sq_parts(ctx: ProofContext, z0: Term) -> Fact:
    _, _, er, ei = _parts(ctx, z0)
    return congr_args(ctx, lambda a, b: R.add(R.mul(a, a), R.mul(b, b)), (re(z0), im(z0)), (er, ei))


@complex_theory.theorem
def norm_nonneg() -> Prop:
    return ForAll(z, R.le(R.zero, norm(z)))


@complex_theory.proof(norm_nonneg)
def _prove_norm_nonneg(ctx: ProofContext) -> None:
    z0 = ctx.intro()
    ctx.exact(_law(ctx, R.sqrt_nonneg, norm_sq(z0)))


@complex_theory.theorem
def norm_square() -> Prop:
    return ForAll(z, Eq(R.mul(norm(z), norm(z)), norm_sq(z)))


@complex_theory.proof(norm_square)
def _prove_norm_square(ctx: ProofContext) -> None:
    z0 = ctx.intro()
    ctx.exact(_use(ctx, R.sqrt_mul_self, (norm_sq(z0),), _law(ctx, norm_sq_nonneg, z0)))


@complex_theory.theorem
def norm_sq_mul() -> Prop:
    return ForAll([z, w], Eq(norm_sq(mul(z, w)), R.mul(norm_sq(z), norm_sq(w))))


@complex_theory.proof(norm_sq_mul)
def _prove_norm_sq_mul(ctx: ProofContext) -> None:
    z0, w0 = ctx.intro(), ctx.intro()
    expanded = _norm_sq_parts(ctx, mul(z0, w0))
    ctx.exact(
        ctx.trans(expanded, R.ring_eq(ctx, expanded.prop.sides[1], R.mul(norm_sq(z0), norm_sq(w0))))
    )


@complex_theory.theorem
def norm_mul() -> Prop:
    return ForAll([z, w], Eq(norm(mul(z, w)), R.mul(norm(z), norm(w))))


@complex_theory.proof(norm_mul)
def _prove_norm_mul(ctx: ProofContext) -> None:
    z0, w0 = ctx.intro(), ctx.intro()
    a, b = norm(z0), norm(w0)
    nonneg = _use(ctx, R.mul_nonneg, (a, b), _law(ctx, norm_nonneg, z0), _law(ctx, norm_nonneg, w0))
    square = R.linear(
        ctx,
        R.mul(R.mul(a, b), R.mul(a, b)),
        R.mul(norm_sq(z0), norm_sq(w0)),
        [(_law(ctx, norm_square, z0), R.mul(b, b)), (_law(ctx, norm_square, w0), norm_sq(z0))],
    )
    square = ctx.trans(square, ctx.symm(_law(ctx, norm_sq_mul, z0, w0)))
    ctx.exact(
        ctx.symm(_use(ctx, R.sqrt_unique, (norm_sq(mul(z0, w0)), R.mul(a, b)), nonneg, square))
    )


@complex_theory.theorem
def norm_zero() -> Prop:
    return Eq(norm(zero), R.zero)


@complex_theory.proof(norm_zero)
def _prove_norm_zero(ctx: ProofContext) -> None:
    expanded = _norm_sq_parts(ctx, zero)
    ctx.rewrite(expanded)
    ctx.rewrite(R.ring_eq(ctx, expanded.prop.sides[1], R.zero))
    ctx.exact(
        ctx.symm(
            _use(
                ctx,
                R.sqrt_unique,
                (R.zero, R.zero),
                _law(ctx, R.le_refl, R.zero),
                R.ring_eq(ctx, R.mul(R.zero, R.zero), R.zero),
            )
        )
    )


def _abs_square(ctx: ProofContext, a: Term) -> Fact:
    sq = R.mul(a, a)
    return ctx.trans(
        ctx.symm(_law(ctx, AN.abs_mul, a, a)),
        _use(ctx, AN.abs_of_nonneg, (sq,), _law(ctx, AN.sq_nonneg, a)),
    )


@complex_theory.theorem
def norm_of_real() -> Prop:
    return ForAll(x, Eq(norm(of_real(x)), AN.abs_(x)))


@complex_theory.proof(norm_of_real)
def _prove_norm_of_real(ctx: ProofContext) -> None:
    x0 = ctx.intro()
    expanded = _norm_sq_parts(ctx, of_real(x0))
    square = ctx.trans(
        _abs_square(ctx, x0),
        ctx.trans(R.ring_eq(ctx, R.mul(x0, x0), expanded.prop.sides[1]), ctx.symm(expanded)),
    )
    ctx.exact(
        ctx.symm(
            _use(
                ctx,
                R.sqrt_unique,
                (norm_sq(of_real(x0)), AN.abs_(x0)),
                _law(ctx, AN.abs_nonneg, x0),
                square,
            )
        )
    )


def _norm_invariant(name: str, op: Any) -> Any:
    def statement() -> Prop:
        return ForAll(z, Eq(norm(op(z)), norm(z)))

    statement.__name__ = name
    handle = complex_theory.theorem(statement)

    @complex_theory.proof(handle)
    def proof(ctx: ProofContext) -> None:
        z0 = ctx.intro()
        expanded = _norm_sq_parts(ctx, op(z0))
        same = ctx.trans(expanded, R.ring_eq(ctx, expanded.prop.sides[1], norm_sq(z0)))
        square = ctx.trans(_law(ctx, norm_square, z0), ctx.symm(same))
        ctx.exact(
            ctx.symm(
                _use(
                    ctx,
                    R.sqrt_unique,
                    (norm_sq(op(z0)), norm(z0)),
                    _law(ctx, norm_nonneg, z0),
                    square,
                )
            )
        )

    return handle


norm_neg = _norm_invariant("norm_neg", neg)
norm_conj = _norm_invariant("norm_conj", conj)


def _component_bound(name: str, projection: Any, other: Any, swap: bool) -> Any:
    def statement() -> Prop:
        return ForAll(z, R.le(AN.abs_(projection(z)), norm(z)))

    statement.__name__ = name
    handle = complex_theory.theorem(statement)

    @complex_theory.proof(handle)
    def proof(ctx: ProofContext) -> None:
        z0 = ctx.intro()
        a, b = projection(z0), other(z0)
        aa, bb = R.mul(a, a), R.mul(b, b)
        bound = _use(ctx, R.le_add_of_nonneg, (bb, aa), _law(ctx, AN.sq_nonneg, b))
        if swap:
            bound = ctx.subst(_law(ctx, R.add_comm, bb, aa), bound)
        fresh = AN._var("component", R.Real, z0)
        bound = ctx.subst(
            ctx.symm(_abs_square(ctx, a)), bound, motive=(fresh, R.le(fresh, norm_sq(z0)))
        )
        bound = ctx.subst(ctx.symm(_law(ctx, norm_square, z0)), bound)
        ctx.exact(
            _use(
                ctx,
                E.le_of_square_le_square,
                (AN.abs_(a), norm(z0)),
                _law(ctx, norm_nonneg, z0),
                bound,
            )
        )

    return handle


abs_re_le_norm = _component_bound("abs_re_le_norm", re, im, True)
abs_im_le_norm = _component_bound("abs_im_le_norm", im, re, False)


@complex_theory.theorem
def norm_add_le() -> Prop:
    return ForAll([z, w], R.le(norm(add(z, w)), R.add(norm(z), norm(w))))


@complex_theory.proof(norm_add_le)
def _prove_norm_triangle(ctx: ProofContext) -> None:
    z0, w0 = ctx.intro(), ctx.intro()
    a, b, c, d = re(z0), im(z0), re(w0), im(w0)
    dot = R.add(R.mul(a, c), R.mul(b, d))
    det = R.sub(R.mul(a, d), R.mul(b, c))
    nz, nw = norm(z0), norm(w0)
    product = R.mul(nz, nw)
    cs = AN.le_by(
        ctx,
        R.mul(dot, dot),
        R.mul(norm_sq(z0), norm_sq(w0)),
        R.mul(det, det),
        _law(ctx, AN.sq_nonneg, det),
    )
    product_square = R.linear(
        ctx,
        R.mul(product, product),
        R.mul(norm_sq(z0), norm_sq(w0)),
        [(_law(ctx, norm_square, z0), R.mul(nw, nw)), (_law(ctx, norm_square, w0), norm_sq(z0))],
    )
    cs = ctx.subst(ctx.symm(product_square), cs)
    product_nonneg = _use(
        ctx, R.mul_nonneg, (nz, nw), _law(ctx, norm_nonneg, z0), _law(ctx, norm_nonneg, w0)
    )
    dot_bound = _use(ctx, E.le_of_square_le_square, (dot, product), product_nonneg, cs)
    two = R.add(R.one, R.one)
    two_nonneg = _use(
        ctx,
        R.add_nonneg,
        (R.one, R.one),
        _use(ctx, R.le_of_lt, (R.zero, R.one), ctx.thm(R.zero_lt_one)),
        _use(ctx, R.le_of_lt, (R.zero, R.one), ctx.thm(R.zero_lt_one)),
    )
    gap = R.mul(two, R.sub(product, dot))
    gap_nonneg = _use(
        ctx,
        R.mul_nonneg,
        (two, R.sub(product, dot)),
        two_nonneg,
        AN.gap_nonneg(ctx, dot, product, dot_bound),
    )
    whole, upper = norm(add(z0, w0)), R.add(nz, nw)
    expanded = _norm_sq_parts(ctx, add(z0, w0))
    square_bound = AN.le_by(
        ctx,
        R.mul(whole, whole),
        R.mul(upper, upper),
        gap,
        gap_nonneg,
        [
            (_law(ctx, norm_square, add(z0, w0)), R.one),
            (expanded, R.one),
            (_law(ctx, norm_square, z0), R.neg(R.one)),
            (_law(ctx, norm_square, w0), R.neg(R.one)),
        ],
    )
    upper_nonneg = _use(
        ctx, R.add_nonneg, (nz, nw), _law(ctx, norm_nonneg, z0), _law(ctx, norm_nonneg, w0)
    )
    ctx.exact(_use(ctx, E.le_of_square_le_square, (whole, upper), upper_nonneg, square_bound))
