"""Fragment L5 in the DSL and basic datatype libraries (M14c, logic-spec §20,
kernel-spec §21): `thy.inductive`, polymorphic `thy.define`, `thy.define_ind`,
`ctx.induction`, `ctx.cases`, `hol.choice`, `Option`, `Sum`, `Prod`, `List`."""

import shutil
import subprocess
from pathlib import Path

import pytest

from axiomweave import (
    EXTENSIONAL_AXIOMS,
    STANDARD_AXIOMS,
    AxwTypeError,
    DeclarationError,
    Eq,
    Falsehood,
    ForAll,
    Fun,
    Lam,
    Prop,
    SortParam,
    TacticError,
    Theory,
    Var,
)
from axiomweave.backends.lean import check_axioms, export_lean
from axiomweave.kernel.certificate import canonical_json
from axiomweave.knowledge.graph import build_graph
from axiomweave.language import latex
from axiomweave.language.inductive import make_nat_rec
from axiomweave.language.proof import ProofContext
from axiomweave.lib.arithmetic.peano import Nat, add, arith, succ, zero
from axiomweave.lib.data import List, Option, list_thy, option, prod, sum_thy
from axiomweave.lib.data.list import append, cons, length, nil
from axiomweave.lib.data.prod import fst, pair
from axiomweave.lib.hol.choice import choice, unique_choice
from axiomweave.lib.hol.hol import hol

UC = "hol.choice.unique_choice"
HOL = frozenset({"hol.funext", "hol.propext"})


def test_hol_choice_matches_standard_hash() -> None:
    report = choice.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    assert choice._fragment == "L4"
    assert choice._export is not None
    decl = choice._export["declarations"][0]
    assert decl["name"] == UC
    assert decl["hash"] == EXTENSIONAL_AXIOMS[UC]
    # Rejected under STANDARD_AXIOMS
    bad = choice.check(allowed_axioms=STANDARD_AXIOMS)
    assert not bad.ok
    assert unique_choice.name == UC


@pytest.mark.parametrize(
    ("thy", "own_count"),
    [
        (option, 8),
        (sum_thy, 8),
        (prod, 7),
        (list_thy, 27),
    ],
)
def test_standard_data_libraries_verify(thy: Theory, own_count: int) -> None:
    report = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    assert thy._fragment == "L5"
    own = [r for r in report.results if r.name.startswith(thy.name + ".")]
    assert len(own) == own_count
    # Constructor-only theorems do NOT depend on unique_choice (M4)
    for r in own:
        short = r.name.rsplit(".", 1)[1]
        if short.endswith(("_inj", "_ne_some", "_ne_inr", "_ne_cons")):
            assert r.axioms == HOL, f"{r.name}: {r.axioms}"
        else:
            assert r.axioms is not None and UC in r.axioms, f"{r.name}: {r.axioms}"


def test_type_inference_on_poly_constructors_and_defs() -> None:
    n = Var("n", Nat)
    xs = Var("xs", List(Nat))
    assert cons(n, xs) == cons[Nat](n, xs)
    assert Option.some(n) == Option.some[Nat](n)
    p = pair(n, xs)
    assert p == pair[Nat, List(Nat)](n, xs)
    assert fst(p) == fst[Nat, List(Nat)](p)
    assert append(xs, nil[Nat]()) == append[Nat](xs, nil[Nat]())
    assert length(xs) == length[Nat](xs)
    with pytest.raises(AxwTypeError, match="cannot infer"):
        nil()


def test_zero_param_empty_and_tree_induction_and_cases() -> None:
    thy = Theory("demo.ind", imports=[arith, hol, choice])
    A = SortParam("A")
    Empty = thy.inductive("Empty", [], [])
    Color = thy.inductive("Color", [], [("red", ()), ("green", ())])
    Tree = thy.inductive("Tree", [A], lambda Self: [("leaf", ()), ("node", (A, Self, Self))])

    e = Var("e", Empty)
    c = Var("c", Color)
    t = Var("t", Tree(A))

    @thy.theorem
    def empty_elim() -> Prop:
        return ForAll(e, Falsehood)

    @thy.proof(empty_elim)
    def _(ctx: ProofContext) -> None:
        e0 = ctx.intro()
        ctx.cases(e0)

    @thy.theorem
    def empty_ind() -> Prop:
        return ForAll(e, Eq(e, e))

    @thy.proof(empty_ind)
    def _(ctx: ProofContext) -> None:
        ctx.induction()

    @thy.theorem
    def color_eq_self() -> Prop:
        return ForAll(c, Eq(c, c))

    @thy.proof(color_eq_self)
    def _(ctx: ProofContext) -> None:
        c0 = ctx.intro()
        ctx.cases(c0)
        with ctx.focus():
            ctx.rfl()
        with ctx.focus():
            ctx.rfl()

    size = thy.define_ind(
        "size",
        [Tree(A)],
        Nat,
        {"leaf": lambda: zero, "node": lambda x, l, r, ihl, ihr: succ(add(ihl, ihr))},
        params=[A],
    )

    @thy.theorem
    def tree_refl() -> Prop:
        return ForAll(t, Eq(size[A](t), size[A](t)))

    @thy.proof(tree_refl)
    def _(ctx: ProofContext) -> None:
        ctx.induction()
        with ctx.focus():
            ctx.rfl()
        with ctx.focus():
            ctx.intro()
            ctx.intro()
            ctx.intro()
            ctx.intro()
            ctx.intro()
            ctx.rfl()

    report = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    assert thy._fragment == "L5"


def test_define_ind_on_nat_into_typedef() -> None:
    """`thy.define_ind` on `arith.Nat` with a typedef result type (M14/M16 partial sums)."""
    thy = Theory("demo.natrec", imports=[arith, hol, choice])
    n = Var("n", Nat)
    Pos = thy.typedef("Pos", Nat, Lam(n, Eq(n, n)))

    @thy.theorem
    def z_exists() -> Prop:
        return ctx_exists_zero(Pos)

    @thy.proof(z_exists)
    def _(ctx: ProofContext) -> None:
        ctx.exact(ctx.mp(ctx.lift(Pos, zero), ctx.refl(zero)))

    pzero = thy.specify("pzero", z_exists)
    _, nat_zero_law, _ = make_nat_rec(Nat, zero, succ)

    const_pos = thy.define_ind(
        "const_pos",
        [Nat],
        Pos,
        {"zero": lambda: pzero(), "succ": lambda k, ih: ih},
    )

    @thy.theorem
    def const_pos_zero() -> Prop:
        return Eq(const_pos(zero), pzero())

    @thy.proof(const_pos_zero)
    def _(ctx: ProofContext) -> None:
        ctx.rewrite(ctx.spec(ctx.thm(const_pos), zero))
        p = Var("p", Pos)
        k = Var("k", Nat)
        ctx.exact(ctx.spec(ctx.thm(nat_zero_law, sorts={"R": Pos}), pzero(), Lam([k, p], p)))

    report = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    assert thy._fragment == "L5"


def ctx_exists_zero(Pos: object) -> Prop:
    from axiomweave import Exists

    p = Var("p", Pos)
    return Exists(p, Eq(Pos.rep(p), zero))  # type: ignore[attr-defined]


def test_inductive_declaration_errors() -> None:
    A, B = SortParam("A"), SortParam("B")
    thy_no_hol = Theory("demo.nohol", imports=[arith])
    with pytest.raises(DeclarationError, match="hol.funext"):
        thy_no_hol.inductive("C", [], [("a", ())])

    thy = Theory("demo.bad", imports=[arith, hol, choice])
    with pytest.raises(DeclarationError, match="invalid datatype name"):
        thy.inductive("a.b", [], [])
    with pytest.raises(DeclarationError, match="duplicate type parameter"):
        thy.inductive("Dup", [A, A], [])
    with pytest.raises(DeclarationError, match="invalid constructor name"):
        thy.inductive("BadRec", [], [("rec", ())])
    with pytest.raises(DeclarationError, match="duplicate constructor"):
        thy.inductive("DupC", [], [("a", ()), ("a", ())])
    with pytest.raises(DeclarationError, match="P1"):
        thy.inductive("Inf", [A], lambda Self: [("mk", (Fun(Nat, Self),))])
    with pytest.raises(DeclarationError, match="undeclared type parameter"):
        thy.inductive("Unbound", [A], [("mk", (B,))])

    C = thy.inductive("C", [], [("c0", ())])
    with pytest.raises(DeclarationError, match="no arguments"):
        C.inj_law("c0")
    with pytest.raises(DeclarationError, match="ascending order"):
        C.distinct_law(0, 0)
    with pytest.raises(AxwTypeError, match="no type arguments"):
        C(Nat)

    # Calling ctx.thm on a DataType handle itself raises TacticError
    @thy.theorem
    def bad_thm() -> Prop:
        return Eq(C.c0(), C.c0())

    @thy.proof(bad_thm)
    def _(ctx: ProofContext) -> None:
        with pytest.raises(TacticError, match="inductive datatype"):
            ctx.thm(C)
        ctx.rfl()

    assert thy.check(allowed_axioms=EXTENSIONAL_AXIOMS).ok


def test_graph_smt_and_latex_support_l5() -> None:
    report = list_thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok
    assert list_thy._export is not None
    raw = canonical_json(list_thy._export)
    graph = build_graph(raw, EXTENSIONAL_AXIOMS)
    list_node = graph.node("data.list.List")
    assert list_node.kind == "inductive"
    assert "data.list.List" in graph.targets("data.list.append")
    assert "digraph" in graph.to_dot()
    assert "inductive" in graph.to_text()

    # LaTeX rendering of TypeApp and papp
    A = SortParam("A")
    xs = Var("xs", List(A))
    assert "List" in latex.sort(List(A))
    assert "nil" in latex.term(nil[A]())
    assert "append" in latex.term(append[A](xs, xs))

    # Z3 counterexample returns unknown on L5 goals (if Z3 is installed)
    pytest.importorskip("z3")
    from axiomweave.backends.smt import counterexample

    ce = counterexample(ForAll(xs, Eq(xs, xs)))
    assert ce.status == "unknown"


@pytest.mark.parametrize("thy", [option, sum_thy, prod, list_thy])
@pytest.mark.parametrize("share_proofs", [False, True])
def test_data_libraries_lean_cross_check(thy: Theory, share_proofs: bool, tmp_path: Path) -> None:
    report = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    assert thy._export is not None
    exported = export_lean(
        canonical_json(thy._export), EXTENSIONAL_AXIOMS, share_proofs=share_proofs
    )
    assert exported.report.ok
    assert not exported.skipped
    lean = shutil.which("lean")
    if lean is None:
        pytest.skip("lean is not installed")
    out = tmp_path / f"{thy.name.replace('.', '_')}.lean"
    out.write_text(exported.text, encoding="utf-8")
    proc = subprocess.run([lean, str(out)], capture_output=True, text=True, check=False)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert check_axioms(exported, proc.stdout) == []
