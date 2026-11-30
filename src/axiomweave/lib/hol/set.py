"""Sets as predicates (`hol.set`, language-spec §18.9).

`Set(A)` is the type A → Prop. Membership, inclusion and the set operations are
meta-level abbreviations (Python functions building terms and propositions).
Equalities of sets need extensionality: `set_ext` uses `hol.funext` and
`hol.propext`, so this theory is verified with `allowed_axioms=EXTENSIONAL_AXIOMS`.
Inclusion facts and `preimage_inter` need no axiom.
"""

from axiomweave import (
    Eq,
    Exists,
    Falsehood,
    ForAll,
    Fun,
    Iff,
    Lam,
    Not,
    Prop,
    SortParam,
    Term,
    Theory,
    Truth,
    Var,
)
from axiomweave.core.expressions import _fresh_name
from axiomweave.language.proof import ProofContext
from axiomweave.lib.hol.hol import hol

set_theory = Theory("hol.set", imports=[hol])

A, B = SortParam("A"), SortParam("B")


def Set(sort: object) -> Fun:
    """The type of sets of elements of `sort`: sort → Prop."""
    return Fun(sort, Prop)


S, T, U = Var("S", Set(A)), Var("T", Set(A)), Var("U", Set(A))
V, W = Var("V", Set(B)), Var("W", Set(B))
f = Var("f", Fun(A, B))


def _element(sort: object, *avoid: Term, base: str = "x") -> Term:
    taken = {name for t in avoid for name in (t._names or ())}
    var: Term = Var(base if base not in taken else _fresh_name(base, taken), sort)
    return var


def _elements(s: Term) -> object:
    if not isinstance(s.sort, Fun):
        raise TypeError(f"{s} is not a set")
    return s.sort.domain


def mem(x: "Term | Prop", s: Term) -> Prop:
    """x ∈ s, which is s(x)."""
    result = s(x)
    assert isinstance(result, Prop)
    return result


def subset(s: Term, t: Term) -> Prop:
    """s ⊆ t: ∀x. s(x) → t(x)."""
    x = _element(_elements(s), s, t)
    return ForAll(x, mem(x, s) >> mem(x, t))


def union(s: Term, t: Term) -> Term:
    x = _element(_elements(s), s, t)
    return Lam(x, mem(x, s) | mem(x, t))


def inter(s: Term, t: Term) -> Term:
    x = _element(_elements(s), s, t)
    return Lam(x, mem(x, s) & mem(x, t))


def compl(s: Term) -> Term:
    x = _element(_elements(s), s)
    return Lam(x, Not(mem(x, s)))


def empty(sort: object) -> Term:
    return Lam(Var("x", sort), Falsehood)


def univ(sort: object) -> Term:
    return Lam(Var("x", sort), Truth)


def image(fn: Term, s: Term) -> Term:
    """{fn(x) | x ∈ s} = λy. ∃x. x ∈ s ∧ fn(x) = y."""
    assert isinstance(fn.sort, Fun)
    x = _element(fn.sort.domain, fn, s)
    y = _element(fn.sort.codomain, fn, s, x, base="y")
    return Lam(y, Exists(x, mem(x, s) & Eq(fn(x), y)))


def preimage(fn: Term, t: Term) -> Term:
    """λx. fn(x) ∈ t."""
    assert isinstance(fn.sort, Fun)
    x = _element(fn.sort.domain, fn, t)
    return Lam(x, mem(fn(x), t))


# --- inclusion ----------------------------------------------------------------------


@set_theory.theorem
def subset_refl() -> Prop:
    return ForAll(S, subset(S, S))


@set_theory.proof(subset_refl)
def _prove_subset_refl(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.exact(ctx.intro())


@set_theory.theorem
def subset_trans() -> Prop:
    return ForAll([S, T, U], subset(S, T) >> (subset(T, U) >> subset(S, U)))


@set_theory.proof(subset_trans)
def _prove_subset_trans(ctx: ProofContext) -> None:
    for _ in range(3):
        ctx.intro()
    st, tu = ctx.intro(), ctx.intro()
    x = ctx.intro()
    member = ctx.intro()
    ctx.exact(ctx.mp(ctx.spec(tu, x), ctx.mp(ctx.spec(st, x), member)))


# --- extensionality -------------------------------------------------------------------


@set_theory.theorem
def set_ext() -> Prop:
    """Sets with the same elements are equal (funext and propext)."""
    x = Var("x", A)
    return ForAll([S, T], ForAll(x, Iff(mem(x, S), mem(x, T))) >> Eq(S, T))


@set_theory.proof(set_ext)
def _prove_set_ext(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    same = ctx.intro()
    x = ctx.funext()
    ctx.propext()
    ctx.exact(ctx.and_left(ctx.spec(same, x)))
    ctx.exact(ctx.and_right(ctx.spec(same, x)))


@set_theory.theorem
def subset_antisymm() -> Prop:
    return ForAll([S, T], subset(S, T) >> (subset(T, S) >> Eq(S, T)))


@set_theory.proof(subset_antisymm)
def _prove_subset_antisymm(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    st, ts = ctx.intro(), ctx.intro()
    ctx.apply(ctx.thm(set_ext, sorts={A: A}))  # higher-order pattern: S, T from the goal
    x = ctx.intro()
    ctx.split()
    ctx.exact(ctx.spec(st, x))
    ctx.exact(ctx.spec(ts, x))


def _by_elements(ctx: ProofContext) -> None:
    """Prove a set equality from set_ext, each element by intuitionistic logic."""
    ctx.apply(ctx.thm(set_ext, sorts={A: A}))
    ctx.intro()
    ctx.auto()


def _set_equation(left: Term, right: Term) -> Prop:
    return Eq(left, right)


@set_theory.theorem
def union_comm() -> Prop:
    return ForAll([S, T], _set_equation(union(S, T), union(T, S)))


@set_theory.theorem
def inter_comm() -> Prop:
    return ForAll([S, T], _set_equation(inter(S, T), inter(T, S)))


@set_theory.theorem
def union_assoc() -> Prop:
    return ForAll([S, T, U], _set_equation(union(union(S, T), U), union(S, union(T, U))))


@set_theory.theorem
def inter_assoc() -> Prop:
    return ForAll([S, T, U], _set_equation(inter(inter(S, T), U), inter(S, inter(T, U))))


@set_theory.theorem
def inter_union_distrib() -> Prop:
    return ForAll([S, T, U], _set_equation(inter(S, union(T, U)), union(inter(S, T), inter(S, U))))


@set_theory.theorem
def compl_union() -> Prop:
    """De Morgan's law in the direction that holds intuitionistically."""
    return ForAll([S, T], _set_equation(compl(union(S, T)), inter(compl(S), compl(T))))


@set_theory.theorem
def union_empty() -> Prop:
    return ForAll(S, _set_equation(union(S, empty(A)), S))


@set_theory.theorem
def inter_univ() -> Prop:
    return ForAll(S, _set_equation(inter(S, univ(A)), S))


for _theorem in (
    union_comm,
    inter_comm,
    union_assoc,
    inter_assoc,
    inter_union_distrib,
    compl_union,
    union_empty,
    inter_univ,
):

    @set_theory.proof(_theorem)
    def _prove_set_equation(ctx: ProofContext) -> None:
        while ctx.goals[0].target.tag == "forall":
            ctx.intro()
        _by_elements(ctx)


# --- images and preimages -------------------------------------------------------------


@set_theory.theorem
def preimage_inter() -> Prop:
    """Both sides are λx. f(x) ∈ V ∧ f(x) ∈ W: reflexivity, no axiom."""
    return ForAll([f, V, W], Eq(preimage(f, inter(V, W)), inter(preimage(f, V), preimage(f, W))))


@set_theory.proof(preimage_inter)
def _prove_preimage_inter(ctx: ProofContext) -> None:
    for _ in range(3):
        ctx.intro()
    ctx.rfl()


@set_theory.theorem
def image_mono() -> Prop:
    return ForAll([f, S, T], subset(S, T) >> subset(image(f, S), image(f, T)))


@set_theory.proof(image_mono)
def _prove_image_mono(ctx: ProofContext) -> None:
    for _ in range(3):
        ctx.intro()
    st = ctx.intro()
    y = ctx.intro()
    member = ctx.intro()  # ∃x. S(x) ∧ f(x) = y
    x, both = ctx.obtain(member)
    ctx.exists(x)
    ctx.split()
    ctx.exact(ctx.mp(ctx.spec(st, x), ctx.and_left(both)))
    ctx.exact(ctx.and_right(both))
    del y
