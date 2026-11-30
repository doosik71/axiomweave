"""Functions: composition, identity, injective, surjective, bijective (`hol.function`,
language-spec §18.9).

`id_`, `comp`, `injective`, `surjective` and `bijective` are meta-level
abbreviations: Python functions that build terms and propositions, like `Not`
and `Iff`. Theorems are schemas over the sort parameters A, B, C, D, which L4
instantiates with any types. Only `id_comp` and `comp_id` use `hol.funext`.
"""

from axiomweave import Eq, Exists, ForAll, Fun, Lam, Prop, SortParam, Term, Theory, Var
from axiomweave.core.expressions import _fresh_name
from axiomweave.language.proof import ProofContext
from axiomweave.lib.hol.hol import hol

function = Theory("hol.function", imports=[hol])

A, B, C, D = SortParam("A"), SortParam("B"), SortParam("C"), SortParam("D")
f = Var("f", Fun(A, B))
g = Var("g", Fun(B, C))
h = Var("h", Fun(C, D))
k = Var("k", Fun(B, A))


def _var(base: str, sort: object, fn: Term, *avoid: Term) -> Term:
    """A variable for a binder over `fn`'s domain or codomain, named after `fn` when it is a
    variable (one name may not have two sorts in a proposition), and free in none of the
    terms."""
    if fn.is_var:
        base = f"{base}_{fn.name}"
    taken = {name for t in (fn, *avoid) for name in (t._names or ())}
    var: Term = Var(base if base not in taken else _fresh_name(base, taken), sort)
    return var


def _domain(fn: Term) -> object:
    if not isinstance(fn.sort, Fun):
        raise TypeError(f"{fn} is not a function")
    return fn.sort.domain


def _codomain(fn: Term) -> object:
    if not isinstance(fn.sort, Fun):
        raise TypeError(f"{fn} is not a function")
    return fn.sort.codomain


def id_(sort: object) -> Term:
    """λx. x."""
    x = Var("x", sort)
    return Lam(x, x)


def comp(second: Term, first: Term) -> Term:
    """second ∘ first = λx. second(first(x))."""
    x = _var("x", _domain(first), first, second)
    result = Lam(x, second(first(x)))
    assert isinstance(result, Term)
    return result


def injective(fn: Term) -> Prop:
    """∀x y. fn(x) = fn(y) → x = y."""
    x, y = _var("x", _domain(fn), fn), _var("y", _domain(fn), fn)
    return ForAll([x, y], Eq(fn(x), fn(y)) >> Eq(x, y))


def surjective(fn: Term) -> Prop:
    """∀w. ∃x. fn(x) = w (w ranges over the codomain, so it is not named y as in
    `injective`)."""
    x, w = _var("x", _domain(fn), fn), _var("w", _codomain(fn), fn)
    return ForAll(w, Exists(x, Eq(fn(x), w)))


def bijective(fn: Term) -> Prop:
    return injective(fn) & surjective(fn)


# --- composition ---------------------------------------------------------------------


@function.theorem
def comp_assoc() -> Prop:
    """Both sides are λx. h(g(f(x))): reflexivity, no axiom."""
    return ForAll([f, g, h], Eq(comp(h, comp(g, f)), comp(comp(h, g), f)))


@function.proof(comp_assoc)
def _prove_comp_assoc(ctx: ProofContext) -> None:
    for _ in range(3):
        ctx.intro()
    ctx.rfl()


@function.theorem
def id_comp() -> Prop:
    """id ∘ f = f (funext: the left side is λx. f(x))."""
    return ForAll(f, Eq(comp(id_(B), f), f))


@function.proof(id_comp)
def _prove_id_comp(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.funext()
    ctx.rfl()


@function.theorem
def comp_id() -> Prop:
    """f ∘ id = f (funext)."""
    return ForAll(f, Eq(comp(f, id_(A)), f))


@function.proof(comp_id)
def _prove_comp_id(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.funext()
    ctx.rfl()


# --- injective, surjective, bijective -------------------------------------------------


@function.theorem
def injective_comp() -> Prop:
    return ForAll([f, g], injective(f) >> (injective(g) >> injective(comp(g, f))))


@function.proof(injective_comp)
def _prove_injective_comp(ctx: ProofContext) -> None:
    f0, g0 = ctx.intro(), ctx.intro()
    inj_f, inj_g = ctx.intro(), ctx.intro()
    a, b = ctx.intro(), ctx.intro()
    same = ctx.intro()  # g(f(a)) = g(f(b))
    inner = ctx.mp(ctx.spec(inj_g, f0(a), f0(b)), same)
    ctx.exact(ctx.mp(ctx.spec(inj_f, a, b), inner))
    del g0


@function.theorem
def surjective_comp() -> Prop:
    return ForAll([f, g], surjective(f) >> (surjective(g) >> surjective(comp(g, f))))


@function.proof(surjective_comp)
def _prove_surjective_comp(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    onto_f, onto_g = ctx.intro(), ctx.intro()
    c = ctx.intro()
    b, gb = ctx.obtain(ctx.spec(onto_g, c))  # g(b) = c
    a, fa = ctx.obtain(ctx.spec(onto_f, b))  # f(a) = b
    ctx.exists(a)
    ctx.rewrite(fa)
    ctx.exact(gb)


@function.theorem
def bijective_comp() -> Prop:
    return ForAll([f, g], bijective(f) >> (bijective(g) >> bijective(comp(g, f))))


@function.proof(bijective_comp)
def _prove_bijective_comp(ctx: ProofContext) -> None:
    f0, g0 = ctx.intro(), ctx.intro()
    bij_f, bij_g = ctx.intro(), ctx.intro()
    ctx.split()
    inj = ctx.spec(ctx.thm(injective_comp), f0, g0)
    ctx.exact(ctx.mp(ctx.mp(inj, ctx.and_left(bij_f)), ctx.and_left(bij_g)))
    onto = ctx.spec(ctx.thm(surjective_comp), f0, g0)
    ctx.exact(ctx.mp(ctx.mp(onto, ctx.and_right(bij_f)), ctx.and_right(bij_g)))


@function.theorem
def injective_of_left_inverse() -> Prop:
    """k ∘ f = id pointwise makes f injective."""
    x = Var("x", A)
    return ForAll([f, k], ForAll(x, Eq(k(f(x)), x)) >> injective(f))


@function.proof(injective_of_left_inverse)
def _prove_injective_of_left_inverse(ctx: ProofContext) -> None:
    ctx.intro()
    k0 = ctx.intro()
    left = ctx.intro()
    a, b = ctx.intro(), ctx.intro()
    same = ctx.intro()  # f(a) = f(b)
    z = Var("z", B)
    images = ctx.congr(same, (z, k0(z)))  # k(f(a)) = k(f(b))
    ctx.exact(ctx.trans(ctx.trans(ctx.symm(ctx.spec(left, a)), images), ctx.spec(left, b)))


@function.theorem
def surjective_of_right_inverse() -> Prop:
    """f ∘ k = id pointwise makes f surjective."""
    y = Var("y", B)
    return ForAll([f, k], ForAll(y, Eq(f(k(y)), y)) >> surjective(f))


@function.proof(surjective_of_right_inverse)
def _prove_surjective_of_right_inverse(ctx: ProofContext) -> None:
    ctx.intro()
    k0 = ctx.intro()
    right = ctx.intro()
    y0 = ctx.intro()
    ctx.exists(k0(y0))
    ctx.exact(ctx.spec(right, y0))


@function.theorem
def bijective_of_inverse() -> Prop:
    """A two-sided inverse makes f bijective. The converse needs a choice principle,
    which M11 does not have (logic-spec §18.11)."""
    x, y = Var("x", A), Var("y", B)
    inverse = ForAll(x, Eq(k(f(x)), x)) & ForAll(y, Eq(f(k(y)), y))
    return ForAll([f, k], inverse >> bijective(f))


@function.proof(bijective_of_inverse)
def _prove_bijective_of_inverse(ctx: ProofContext) -> None:
    f0, k0 = ctx.intro(), ctx.intro()
    both = ctx.intro()
    ctx.split()
    left = ctx.spec(ctx.thm(injective_of_left_inverse), f0, k0)
    ctx.exact(ctx.mp(left, ctx.and_left(both)))
    right = ctx.spec(ctx.thm(surjective_of_right_inverse), f0, k0)
    ctx.exact(ctx.mp(right, ctx.and_right(both)))
