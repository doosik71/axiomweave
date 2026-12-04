"""Set families, image/preimage laws and equivalence relations (`hol.relation`, M18).

Extends `hol.set` without modifying it so existing declaration hashes stay unchanged:
- Set difference `diff`, family union/intersection `sUnion`/`sInter`, indexed family
  union/intersection `iUnion`/`iInter`.
- Image and preimage laws (`image_union`, `image_comp`, `image_iUnion`,
  `preimage_union`, `preimage_compl`, `preimage_diff`, `preimage_comp`,
  `preimage_iUnion`, `preimage_iInter`, `image_preimage_subset`,
  `subset_preimage_image`).
- Equivalence relations (`reflexive`, `symmetric`, `transitive`, `is_equivalence`)
  and equivalence classes (`equiv_class`, `equiv_class_eq_iff`,
  `equiv_class_disjoint_or_eq`).
"""

from axiomweave import (
    And,
    Eq,
    Exists,
    ForAll,
    Fun,
    Iff,
    Lam,
    Not,
    Or,
    Prop,
    SortParam,
    Term,
    Theory,
    Var,
)
from axiomweave.core.expressions import Sort
from axiomweave.language.proof import ProofContext
from axiomweave.lib.hol.function import comp, function
from axiomweave.lib.hol.set import (
    Set,
    _element,
    _elements,
    compl,
    empty,
    image,
    inter,
    mem,
    preimage,
    set_ext,
    set_theory,
    subset,
    union,
)
from axiomweave.lib.logic.classical import P as EM_P
from axiomweave.lib.logic.classical import classical, em

relation = Theory("hol.relation", imports=[set_theory, function, classical])

A, B, C, I = SortParam("A"), SortParam("B"), SortParam("C"), SortParam("I")


def Rel(sort: Sort) -> Fun:
    """The type of binary relations on `sort`: sort → sort → Prop."""
    return Fun(sort, sort, Prop)


def _rel_app(r: Term, x: Term, y: Term) -> Prop:
    res = r(x, y)
    assert isinstance(res, Prop)
    return res


def _fam_app(fam: Term, idx: Term) -> Term:
    res = fam(idx)
    assert isinstance(res, Term)
    return res


def _fn_app(fn: Term, x: Term) -> Term:
    res = fn(x)
    assert isinstance(res, Term)
    return res


def _tag(base: str, sort: object) -> str:
    short = getattr(sort, "short", "")
    return f"{base}_{short}" if isinstance(short, str) and short.isidentifier() else base


# --- meta-level set & relation abbreviations -------------------------------------------


def diff(s: Term, t: Term) -> Term:
    """Set difference s \\ t = λx. x ∈ s ∧ ¬(x ∈ t)."""
    elem = _elements(s)
    x = _element(elem, s, t, base=_tag("x", elem))
    return Lam(x, And(mem(x, s), Not(mem(x, t))))


def disjoint(s: Term, t: Term) -> Prop:
    """s and t have no common element: ∀x. ¬(x ∈ s ∧ x ∈ t)."""
    elem = _elements(s)
    x = _element(elem, s, t, base=_tag("x", elem))
    return ForAll(x, Not(And(mem(x, s), mem(x, t))))


def sUnion(fam: Term) -> Term:
    """Union of a family of sets `fam : Set(Set(A))`."""
    set_sort = _elements(fam)
    assert isinstance(set_sort, Fun)
    elem_sort = set_sort.domain
    x = _element(elem_sort, fam, base=_tag("x", elem_sort))
    s = _element(set_sort, fam, x, base="S")
    return Lam(x, Exists(s, And(mem(s, fam), mem(x, s))))


def sInter(fam: Term) -> Term:
    """Intersection of a family of sets `fam : Set(Set(A))`."""
    set_sort = _elements(fam)
    assert isinstance(set_sort, Fun)
    elem_sort = set_sort.domain
    x = _element(elem_sort, fam, base=_tag("x", elem_sort))
    s = _element(set_sort, fam, x, base="S")
    return Lam(x, ForAll(s, mem(s, fam) >> mem(x, s)))


def iUnion(fam: Term) -> Term:
    """Indexed union ⋃_{i:I} fam(i) for `fam : I → Set(A)`."""
    assert isinstance(fam.sort, Fun) and isinstance(fam.sort.codomain, Fun)
    idx_sort = fam.sort.domain
    elem_sort = fam.sort.codomain.domain
    x = _element(elem_sort, fam, base=_tag("x", elem_sort))
    i = _element(idx_sort, fam, x, base="i")
    return Lam(x, Exists(i, mem(x, _fam_app(fam, i))))


def iInter(fam: Term) -> Term:
    """Indexed intersection ⋂_{i:I} fam(i) for `fam : I → Set(A)`."""
    assert isinstance(fam.sort, Fun) and isinstance(fam.sort.codomain, Fun)
    idx_sort = fam.sort.domain
    elem_sort = fam.sort.codomain.domain
    x = _element(elem_sort, fam, base=_tag("x", elem_sort))
    i = _element(idx_sort, fam, x, base="i")
    return Lam(x, ForAll(i, mem(x, _fam_app(fam, i))))


def reflexive(rel: Term) -> Prop:
    assert isinstance(rel.sort, Fun)
    x = _element(rel.sort.domain, rel, base="x")
    return ForAll(x, _rel_app(rel, x, x))


def symmetric(rel: Term) -> Prop:
    assert isinstance(rel.sort, Fun)
    dom = rel.sort.domain
    x = _element(dom, rel, base="x")
    y = _element(dom, rel, x, base="y")
    return ForAll([x, y], _rel_app(rel, x, y) >> _rel_app(rel, y, x))


def transitive(rel: Term) -> Prop:
    assert isinstance(rel.sort, Fun)
    dom = rel.sort.domain
    x = _element(dom, rel, base="x")
    y = _element(dom, rel, x, base="y")
    z = _element(dom, rel, x, y, base="z")
    return ForAll([x, y, z], _rel_app(rel, x, y) >> (_rel_app(rel, y, z) >> _rel_app(rel, x, z)))


def is_equivalence(rel: Term) -> Prop:
    return And(And(reflexive(rel), symmetric(rel)), transitive(rel))


def equiv_class(rel: Term, a: Term) -> Term:
    """Equivalence class [a]_R = λx. R(a, x)."""
    assert isinstance(rel.sort, Fun)
    x = _element(rel.sort.domain, rel, a, base="x")
    return Lam(x, _rel_app(rel, a, x))


# --- shared variables ------------------------------------------------------------------

S, T = Var("S", Set(A)), Var("T", Set(A))
V, W = Var("V", Set(B)), Var("W", Set(B))
Z = Var("Z", Set(C))
F_fam, G_fam = Var("F", Set(Set(A))), Var("G", Set(Set(A)))
fam_a = Var("fam", Fun(I, Set(A)))
fam_b = Var("fam_b", Fun(I, Set(B)))
f = Var("f", Fun(A, B))
g = Var("g", Fun(B, C))
R_rel = Var("R", Rel(A))
a_v, b_v, x_v = Var("a", A), Var("b", A), Var("x", A)
i_v = Var("i", I)


# --- set difference and set families ---------------------------------------------------


@relation.theorem
def diff_eq_inter_compl() -> Prop:
    return ForAll([S, T], Eq(diff(S, T), inter(S, compl(T))))


@relation.proof(diff_eq_inter_compl)
def _prove_diff_eq_inter_compl(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.rfl()


@relation.theorem
def diff_empty() -> Prop:
    return ForAll(S, Eq(diff(S, empty(A)), S))


@relation.proof(diff_empty)
def _prove_diff_empty(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.apply(ctx.thm(set_ext, sorts={A: A}))
    ctx.intro()
    ctx.auto()


@relation.theorem
def diff_self() -> Prop:
    return ForAll(S, Eq(diff(S, S), empty(A)))


@relation.proof(diff_self)
def _prove_diff_self(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.apply(ctx.thm(set_ext, sorts={A: A}))
    ctx.intro()
    ctx.auto()


@relation.theorem
def subset_sUnion() -> Prop:
    return ForAll([F_fam, S], mem(S, F_fam) >> subset(S, sUnion(F_fam)))


@relation.proof(subset_sUnion)
def _prove_subset_sUnion(ctx: ProofContext) -> None:
    _f0, s0 = ctx.intro(), ctx.intro()
    hs = ctx.intro()
    _x0 = ctx.intro()
    hx = ctx.intro()
    ctx.exists(s0)
    ctx.exact(ctx.and_intro(hs, hx))


@relation.theorem
def sInter_subset() -> Prop:
    return ForAll([F_fam, S], mem(S, F_fam) >> subset(sInter(F_fam), S))


@relation.proof(sInter_subset)
def _prove_sInter_subset(ctx: ProofContext) -> None:
    _f0, s0 = ctx.intro(), ctx.intro()
    hs = ctx.intro()
    _x0 = ctx.intro()
    hx = ctx.intro()
    ctx.exact(ctx.mp(ctx.spec(hx, s0), hs))


@relation.theorem
def subset_iUnion() -> Prop:
    return ForAll([fam_a, i_v], subset(_fam_app(fam_a, i_v), iUnion(fam_a)))


@relation.proof(subset_iUnion)
def _prove_subset_iUnion(ctx: ProofContext) -> None:
    _f0, i0 = ctx.intro(), ctx.intro()
    _x0 = ctx.intro()
    hx = ctx.intro()
    ctx.exists(i0)
    ctx.exact(hx)


@relation.theorem
def iInter_subset() -> Prop:
    return ForAll([fam_a, i_v], subset(iInter(fam_a), _fam_app(fam_a, i_v)))


@relation.proof(iInter_subset)
def _prove_iInter_subset(ctx: ProofContext) -> None:
    _f0, i0 = ctx.intro(), ctx.intro()
    _x0 = ctx.intro()
    hx = ctx.intro()
    ctx.exact(ctx.spec(hx, i0))


@relation.theorem
def sUnion_mono() -> Prop:
    return ForAll(
        [F_fam, G_fam],
        ForAll(S, mem(S, F_fam) >> mem(S, G_fam)) >> subset(sUnion(F_fam), sUnion(G_fam)),
    )


@relation.proof(sUnion_mono)
def _prove_sUnion_mono(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    hfg = ctx.intro()
    _x0 = ctx.intro()
    hx = ctx.intro()
    s0, hs = ctx.obtain(hx)
    ctx.exists(s0)
    ctx.exact(ctx.and_intro(ctx.mp(ctx.spec(hfg, s0), ctx.and_left(hs)), ctx.and_right(hs)))


@relation.theorem
def sInter_anti() -> Prop:
    return ForAll(
        [F_fam, G_fam],
        ForAll(S, mem(S, F_fam) >> mem(S, G_fam)) >> subset(sInter(G_fam), sInter(F_fam)),
    )


@relation.proof(sInter_anti)
def _prove_sInter_anti(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    hfg = ctx.intro()
    _x0 = ctx.intro()
    hx = ctx.intro()
    s0 = ctx.intro()
    hs = ctx.intro()
    ctx.exact(ctx.mp(ctx.spec(hx, s0), ctx.mp(ctx.spec(hfg, s0), hs)))


# --- image and preimage laws -----------------------------------------------------------


@relation.theorem
def image_empty() -> Prop:
    return ForAll(f, Eq(image(f, empty(A)), empty(B)))


@relation.proof(image_empty)
def _prove_image_empty(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.apply(ctx.thm(set_ext, sorts={A: B}))
    ctx.intro()
    ctx.split()
    with ctx.focus():
        h = ctx.intro()
        _x0, hx = ctx.obtain(h)
        ctx.exact(ctx.and_left(hx))
    with ctx.focus():
        h = ctx.intro()
        ctx.exact(ctx.absurd(h, ctx.goals[0].target))


@relation.theorem
def image_union() -> Prop:
    y_b = Var("y_b", B)
    return ForAll(
        [f, S, T],
        Eq(image(f, union(S, T)), Lam(y_b, Or(mem(y_b, image(f, S)), mem(y_b, image(f, T))))),
    )


@relation.proof(image_union)
def _prove_image_union(ctx: ProofContext) -> None:
    for _ in range(3):
        ctx.intro()
    ctx.apply(ctx.thm(set_ext, sorts={A: B}))
    _y0 = ctx.intro()
    ctx.split()
    with ctx.focus():
        h = ctx.intro()
        x0, hx = ctx.obtain(h)
        hs, ht = ctx.cases(ctx.and_left(hx))
        with ctx.focus():
            ctx.left()
            ctx.exists(x0)
            ctx.exact(ctx.and_intro(hs, ctx.and_right(hx)))
        with ctx.focus():
            ctx.right()
            ctx.exists(x0)
            ctx.exact(ctx.and_intro(ht, ctx.and_right(hx)))
    with ctx.focus():
        h = ctx.intro()
        h1, h2 = ctx.cases(h)
        with ctx.focus():
            x0, hx = ctx.obtain(h1)
            ctx.exists(x0)
            ctx.split()
            with ctx.focus():
                ctx.left()
                ctx.exact(ctx.and_left(hx))
            with ctx.focus():
                ctx.exact(ctx.and_right(hx))
        with ctx.focus():
            x0, hx = ctx.obtain(h2)
            ctx.exists(x0)
            ctx.split()
            with ctx.focus():
                ctx.right()
                ctx.exact(ctx.and_left(hx))
            with ctx.focus():
                ctx.exact(ctx.and_right(hx))


@relation.theorem
def image_comp() -> Prop:
    return ForAll([f, g, S], Eq(image(comp(g, f), S), image(g, image(f, S))))


@relation.proof(image_comp)
def _prove_image_comp(ctx: ProofContext) -> None:
    f0, _g0, _s0 = ctx.intro(), ctx.intro(), ctx.intro()
    ctx.apply(ctx.thm(set_ext, sorts={A: C}))
    _z0 = ctx.intro("z_c")
    ctx.split()
    with ctx.focus():
        h = ctx.intro()
        x0, hx = ctx.obtain(h)
        ctx.exists(_fn_app(f0, x0))
        ctx.split()
        with ctx.focus():
            ctx.exists(x0)
            ctx.exact(ctx.and_intro(ctx.and_left(hx), ctx.refl(_fn_app(f0, x0))))
        with ctx.focus():
            ctx.exact(ctx.and_right(hx))
    with ctx.focus():
        h = ctx.intro()
        _y0, hy = ctx.obtain(h)
        x0, hx = ctx.obtain(ctx.and_left(hy))
        ctx.exists(x0)
        ctx.split()
        with ctx.focus():
            ctx.exact(ctx.and_left(hx))
        with ctx.focus():
            ctx.rewrite(ctx.and_right(hx))
            ctx.exact(ctx.and_right(hy))


@relation.theorem
def image_iUnion() -> Prop:
    return ForAll(
        [f, fam_a],
        Eq(image(f, iUnion(fam_a)), iUnion(Lam(i_v, image(f, _fam_app(fam_a, i_v))))),
    )


@relation.proof(image_iUnion)
def _prove_image_iUnion(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.apply(ctx.thm(set_ext, sorts={A: B}))
    _y0 = ctx.intro()
    ctx.split()
    with ctx.focus():
        h = ctx.intro()
        x0, hx = ctx.obtain(h)
        i0, hi = ctx.obtain(ctx.and_left(hx))
        ctx.exists(i0)
        ctx.exists(x0)
        ctx.exact(ctx.and_intro(hi, ctx.and_right(hx)))
    with ctx.focus():
        h = ctx.intro()
        i0, hi = ctx.obtain(h)
        x0, hx = ctx.obtain(hi)
        ctx.exists(x0)
        ctx.split()
        with ctx.focus():
            ctx.exists(i0)
            ctx.exact(ctx.and_left(hx))
        with ctx.focus():
            ctx.exact(ctx.and_right(hx))


@relation.theorem
def preimage_union() -> Prop:
    return ForAll(
        [f, V, W],
        Eq(preimage(f, union(V, W)), union(preimage(f, V), preimage(f, W))),
    )


@relation.proof(preimage_union)
def _prove_preimage_union(ctx: ProofContext) -> None:
    for _ in range(3):
        ctx.intro()
    ctx.rfl()


@relation.theorem
def preimage_compl() -> Prop:
    return ForAll([f, V], Eq(preimage(f, compl(V)), compl(preimage(f, V))))


@relation.proof(preimage_compl)
def _prove_preimage_compl(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.rfl()


@relation.theorem
def preimage_diff() -> Prop:
    return ForAll([f, V, W], Eq(preimage(f, diff(V, W)), diff(preimage(f, V), preimage(f, W))))


@relation.proof(preimage_diff)
def _prove_preimage_diff(ctx: ProofContext) -> None:
    for _ in range(3):
        ctx.intro()
    ctx.rfl()


@relation.theorem
def preimage_comp() -> Prop:
    return ForAll([f, g, Z], Eq(preimage(comp(g, f), Z), preimage(f, preimage(g, Z))))


@relation.proof(preimage_comp)
def _prove_preimage_comp(ctx: ProofContext) -> None:
    for _ in range(3):
        ctx.intro()
    ctx.rfl()


@relation.theorem
def preimage_iUnion() -> Prop:
    return ForAll(
        [f, fam_b],
        Eq(preimage(f, iUnion(fam_b)), iUnion(Lam(i_v, preimage(f, _fam_app(fam_b, i_v))))),
    )


@relation.proof(preimage_iUnion)
def _prove_preimage_iUnion(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.rfl()


@relation.theorem
def preimage_iInter() -> Prop:
    return ForAll(
        [f, fam_b],
        Eq(preimage(f, iInter(fam_b)), iInter(Lam(i_v, preimage(f, _fam_app(fam_b, i_v))))),
    )


@relation.proof(preimage_iInter)
def _prove_preimage_iInter(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.rfl()


@relation.theorem
def image_preimage_subset() -> Prop:
    return ForAll([f, V], subset(image(f, preimage(f, V)), V))


@relation.proof(image_preimage_subset)
def _prove_image_preimage_subset(ctx: ProofContext) -> None:
    _f0, v0 = ctx.intro(), ctx.intro()
    _y0 = ctx.intro()
    h = ctx.intro()
    _x0, hx = ctx.obtain(h)
    y_var = Var("_y", B)
    ctx.exact(ctx.subst(ctx.and_right(hx), ctx.and_left(hx), (y_var, mem(y_var, v0))))


@relation.theorem
def subset_preimage_image() -> Prop:
    return ForAll([f, S], subset(S, preimage(f, image(f, S))))


@relation.proof(subset_preimage_image)
def _prove_subset_preimage_image(ctx: ProofContext) -> None:
    f0, _s0 = ctx.intro(), ctx.intro()
    x0 = ctx.intro()
    hx = ctx.intro()
    ctx.exists(x0)
    ctx.exact(ctx.and_intro(hx, ctx.refl(_fn_app(f0, x0))))


# --- equivalence relations and equivalence classes -------------------------------------


@relation.theorem
def mem_equiv_class_self() -> Prop:
    return ForAll([R_rel, a_v], is_equivalence(R_rel) >> mem(a_v, equiv_class(R_rel, a_v)))


@relation.proof(mem_equiv_class_self)
def _prove_mem_equiv_class_self(ctx: ProofContext) -> None:
    _r0, a0 = ctx.intro(), ctx.intro()
    heq = ctx.intro()
    hrefl = ctx.and_left(ctx.and_left(heq))
    ctx.exact(ctx.spec(hrefl, a0))


@relation.theorem
def equiv_class_eq_of_rel() -> Prop:
    return ForAll(
        [R_rel, a_v, b_v],
        is_equivalence(R_rel)
        >> (_rel_app(R_rel, a_v, b_v) >> Eq(equiv_class(R_rel, a_v), equiv_class(R_rel, b_v))),
    )


@relation.proof(equiv_class_eq_of_rel)
def _prove_equiv_class_eq_of_rel(ctx: ProofContext) -> None:
    _r0, a0, b0 = ctx.intro(), ctx.intro(), ctx.intro()
    heq, hab = ctx.intro(), ctx.intro()
    hsym = ctx.and_right(ctx.and_left(heq))
    htrans = ctx.and_right(heq)
    hba = ctx.mp(ctx.spec(hsym, a0, b0), hab)
    ctx.apply(ctx.thm(set_ext, sorts={A: A}))
    x0 = ctx.intro()
    ctx.split()
    with ctx.focus():
        hax = ctx.intro()
        ctx.exact(ctx.mp(ctx.mp(ctx.spec(htrans, b0, a0, x0), hba), hax))
    with ctx.focus():
        hbx = ctx.intro()
        ctx.exact(ctx.mp(ctx.mp(ctx.spec(htrans, a0, b0, x0), hab), hbx))


@relation.theorem
def rel_of_equiv_class_eq() -> Prop:
    return ForAll(
        [R_rel, a_v, b_v],
        is_equivalence(R_rel)
        >> (Eq(equiv_class(R_rel, a_v), equiv_class(R_rel, b_v)) >> _rel_app(R_rel, a_v, b_v)),
    )


@relation.proof(rel_of_equiv_class_eq)
def _prove_rel_of_equiv_class_eq(ctx: ProofContext) -> None:
    _r0, _a0, b0 = ctx.intro(), ctx.intro(), ctx.intro()
    heq, hcl = ctx.intro(), ctx.intro()
    hrefl = ctx.and_left(ctx.and_left(heq))
    hbb = ctx.spec(hrefl, b0)  # b0 ∈ equiv_class(r0, b0)
    s_var = Var("_s", Set(A))
    ctx.exact(ctx.subst(ctx.symm(hcl), hbb, (s_var, mem(b0, s_var))))


@relation.theorem
def equiv_class_eq_iff() -> Prop:
    return ForAll(
        [R_rel, a_v, b_v],
        is_equivalence(R_rel)
        >> Iff(Eq(equiv_class(R_rel, a_v), equiv_class(R_rel, b_v)), _rel_app(R_rel, a_v, b_v)),
    )


@relation.proof(equiv_class_eq_iff)
def _prove_equiv_class_eq_iff(ctx: ProofContext) -> None:
    r0, a0, b0 = ctx.intro(), ctx.intro(), ctx.intro()
    heq = ctx.intro()
    ctx.split()
    with ctx.focus():
        ctx.exact(ctx.mp(ctx.spec(ctx.thm(rel_of_equiv_class_eq, sorts={A: A}), r0, a0, b0), heq))
    with ctx.focus():
        ctx.exact(ctx.mp(ctx.spec(ctx.thm(equiv_class_eq_of_rel, sorts={A: A}), r0, a0, b0), heq))


@relation.theorem
def equiv_class_eq_of_mem() -> Prop:
    return ForAll(
        [R_rel, a_v, b_v, x_v],
        is_equivalence(R_rel)
        >> (
            mem(x_v, equiv_class(R_rel, a_v))
            >> (
                mem(x_v, equiv_class(R_rel, b_v))
                >> Eq(equiv_class(R_rel, a_v), equiv_class(R_rel, b_v))
            )
        ),
    )


@relation.proof(equiv_class_eq_of_mem)
def _prove_equiv_class_eq_of_mem(ctx: ProofContext) -> None:
    r0, a0, b0, x0 = ctx.intro(), ctx.intro(), ctx.intro(), ctx.intro()
    heq, hax, hbx = ctx.intro(), ctx.intro(), ctx.intro()
    hsym = ctx.and_right(ctx.and_left(heq))
    htrans = ctx.and_right(heq)
    hxb = ctx.mp(ctx.spec(hsym, b0, x0), hbx)
    hab = ctx.mp(ctx.mp(ctx.spec(htrans, a0, x0, b0), hax), hxb)
    ctx.exact(
        ctx.mp(ctx.mp(ctx.spec(ctx.thm(equiv_class_eq_of_rel, sorts={A: A}), r0, a0, b0), heq), hab)
    )


@relation.theorem
def equiv_class_disjoint_or_eq() -> Prop:
    return ForAll(
        [R_rel, a_v, b_v],
        is_equivalence(R_rel)
        >> Or(
            disjoint(equiv_class(R_rel, a_v), equiv_class(R_rel, b_v)),
            Eq(equiv_class(R_rel, a_v), equiv_class(R_rel, b_v)),
        ),
    )


@relation.proof(equiv_class_disjoint_or_eq)
def _prove_equiv_class_disjoint_or_eq(ctx: ProofContext) -> None:
    r0, a0, b0 = ctx.intro(), ctx.intro(), ctx.intro()
    heq = ctx.intro()
    h_yes, h_no = ctx.cases(ctx.thm(em, {EM_P: _rel_app(r0, a0, b0)}))
    with ctx.focus():
        ctx.right()
        ctx.exact(
            ctx.mp(
                ctx.mp(ctx.spec(ctx.thm(equiv_class_eq_of_rel, sorts={A: A}), r0, a0, b0), heq),
                h_yes,
            )
        )
    with ctx.focus():
        ctx.left()
        x0 = ctx.intro()
        hboth = ctx.intro()
        hsym = ctx.and_right(ctx.and_left(heq))
        htrans = ctx.and_right(heq)
        hxb = ctx.mp(ctx.spec(hsym, b0, x0), ctx.and_right(hboth))
        hab = ctx.mp(ctx.mp(ctx.spec(htrans, a0, x0, b0), ctx.and_left(hboth)), hxb)
        ctx.exact(ctx.mp(h_no, hab))
