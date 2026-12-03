"""Automation, search, the knowledge graph and tactics in L4/L4T theories (evaluation
§5.3, step 4: P1-1, P1-2, P1-3, P1-5 and the tactic items of P2)."""

import json
import runpy
from pathlib import Path

import pytest

from axiomweave import (
    EXTENSIONAL_AXIOMS,
    Eq,
    ForAll,
    Fun,
    Lam,
    Not,
    ProofContext,
    Prop,
    SortParam,
    Status,
    TacticError,
    Theory,
    Var,
)
from axiomweave.knowledge.graph import MENTIONS, USES, build_graph
from axiomweave.lib.arithmetic.peano import Nat, add, arith, zero
from axiomweave.lib.hol.hol import hol

ROOT = Path(__file__).resolve().parents[2]
n = Var("n", Nat)


def own(thy: Theory) -> list[Status]:
    report = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    return [r.status for r in report.results if r.name.startswith(thy.name + ".")]


def test_ring_takes_lambdas_and_propositions_as_atoms() -> None:
    pytest.importorskip("sympy")  # ring on Nat needs SymPy
    F = Var("F", Fun(Fun(Nat, Nat), Nat))
    G = Var("G", Fun(Prop, Nat))
    thy = Theory("demo.l4.ring", imports=[arith, hol])

    @thy.theorem
    def with_lambda() -> Prop:
        return ForAll(F, Eq(add(F(Lam(n, n)), zero), F(Lam(n, n))))  # type: ignore[arg-type]

    @thy.proof(with_lambda)
    def _(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.ring()  # was: TypeError in atom_key

    @thy.theorem
    def with_prop() -> Prop:
        p = Eq(zero, zero)
        return ForAll(G, Eq(add(G(p), zero), G(p)))  # type: ignore[arg-type]

    @thy.proof(with_prop)
    def _(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.ring()  # was: IndexError

    assert own(thy) == [Status.VERIFIED, Status.VERIFIED]


def test_prove_works_when_hol_is_imported() -> None:
    P = Var("P", Fun(Nat, Prop))
    thy = Theory("demo.l4.prove", imports=[arith, hol])

    @thy.theorem
    def swap() -> Prop:
        return ForAll(P, ForAll(n, (P(n) & P(zero)) >> (P(zero) & P(n))))  # type: ignore[operator]

    @thy.proof(swap)
    def _(ctx: ProofContext) -> None:
        ctx.prove(timeout=30)  # was: TypeError in _shape

    assert own(thy) == [Status.VERIFIED]


def test_search_with_higher_order_lemmas() -> None:
    A = SortParam("A")
    Q = Var("Q", Fun(Nat, Prop))
    P = Var("P", Fun(Nat, Prop))
    m = Var("m", Nat)
    f = Var("f", Fun(A, A))
    g = Var("g", Fun(Nat, Nat))
    thy = Theory("demo.l4.search", imports=[arith, hol])
    found: list[list[str]] = []

    @thy.theorem
    def keep() -> Prop:
        return ForAll(Q, ForAll(m, Q(m) >> Q(m)))  # type: ignore[operator]

    @thy.proof(keep)
    def _(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.intro()
        ctx.exact(ctx.intro())

    @thy.theorem
    def same() -> Prop:
        return ForAll(f, Eq(f, f))

    @thy.proof(same)
    def _(ctx: ProofContext) -> None:
        ctx.exact(ctx.refl(ctx.intro()))

    @thy.theorem
    def prop_goal() -> Prop:
        return ForAll(P, ForAll(n, P(n) >> P(n)))  # type: ignore[operator]

    @thy.proof(prop_goal)
    def _(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.intro()
        h = ctx.intro()
        ctx.search()  # was: AttributeError on a Prop-typed term
        ctx.exact(h)

    @thy.theorem
    def fun_goal() -> Prop:
        return ForAll(g, Eq(g, g))

    @thy.proof(fun_goal)
    def _(ctx: ProofContext) -> None:
        v = ctx.intro()
        found.append([r.name for r in ctx.search()])  # A inside A → A matches Nat
        ctx.exact(ctx.refl(v))

    assert own(thy) == [Status.VERIFIED] * 4
    assert "demo.l4.search.same" in found[0]


def test_graph_of_definitions_type_definitions_and_specifications(tmp_path: Path) -> None:
    pytest.importorskip("sympy")  # ring on Nat needs SymPy
    thy = Theory("demo.l4.graph", imports=[arith])
    double = thy.define("double", [Nat], Nat, lambda k: add(k, k))

    @thy.theorem
    def at_zero() -> Prop:
        return Eq(double(zero), add(zero, zero))

    @thy.proof(at_zero)
    def _(ctx: ProofContext) -> None:
        ctx.exact(ctx.spec(ctx.thm(double), zero))

    assert thy.check().ok
    graph = build_graph(thy.export(tmp_path / "d.axwp").read_bytes(), EXTENSIONAL_AXIOMS)
    assert graph.targets("demo.l4.graph.at_zero", USES) == ["demo.l4.graph.double"]
    assert "arith.add" in graph.targets("demo.l4.graph.double", MENTIONS)
    assert graph.why("demo.l4.graph.at_zero", "demo.l4.graph.double") is not None
    assert "octagon" in graph.to_dot()  # was: KeyError 'definition'

    example = runpy.run_path(str(ROOT / "examples" / "logic" / "type_definitions.py"))
    typed = example["thy"]
    assert typed.check(allowed_axioms=EXTENSIONAL_AXIOMS).ok
    data = typed.export(tmp_path / "t.axwp").read_bytes()
    graph = build_graph(data, EXTENSIONAL_AXIOMS)
    name = typed.name
    kinds = {node.kind for node in graph.nodes}
    assert {"typedef", "spec"} <= kinds
    assert f"{name}.add_exists" in graph.targets(f"{name}.add", USES)  # the spec's theorem
    assert f"{name}.Int" in graph.targets(f"{name}.rep_add", MENTIONS)  # Int.rep → Int
    assert any(f"{name}.Int" in graph.targets(t, USES) for t in (f"{name}.add_exists",))
    assert "box3d" in graph.to_dot()
    edges = [(e.source, e.target, e.kind) for e in graph.edges]
    assert len(edges) == len(set(edges))


def test_axw_graph_dot_on_definitions(tmp_path: Path) -> None:
    from axiomweave.cli import main

    example = runpy.run_path(str(ROOT / "examples" / "arithmetic" / "functions.py"))
    assert example["thy"].check().ok
    certificate = example["thy"].export(tmp_path / "functions.axwp")
    out = tmp_path / "functions.dot"
    assert main(["graph", str(certificate), "--format", "dot", "-o", str(out)]) == 0
    assert out.read_text(encoding="utf-8").startswith("digraph")


def test_congr_and_subst_take_prop_variables() -> None:
    p, q, x = Var("p", Prop), Var("q", Prop), Var("x", Prop)
    thy = Theory("demo.l4.congr", imports=[hol])

    @thy.theorem
    def negations() -> Prop:
        return ForAll([p, q], Eq(p, q) >> Eq(Not(p), Not(q)))  # type: ignore[arg-type]

    @thy.proof(negations)
    def _(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.intro()
        h = ctx.intro()
        ctx.exact(ctx.congr(h, (x, Not(x))))  # type: ignore[arg-type]  # was: rejected

    assert own(thy) == [Status.VERIFIED]


def test_sort_arguments_inside_function_types() -> None:
    A, B = SortParam("A"), SortParam("B")
    f = Var("f", Fun(A, A))
    P = Prop.symbol("P", Fun(A, A))
    g = Var("g", Fun(Nat, Nat))
    thy = Theory("demo.l4.sorts", imports=[arith, hol])

    @thy.theorem
    def keep() -> Prop:
        return ForAll(f, P(f) >> P(f))

    @thy.proof(keep)
    def _(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.exact(ctx.intro())

    @thy.theorem
    def use() -> Prop:
        return ForAll(g, Eq(g, g) >> Eq(g, g))

    @thy.proof(use)
    def _(ctx: ProofContext) -> None:
        h = Var("h", Fun(Nat, Nat))
        key = Prop.symbol("P", Fun(Nat, Nat))
        # the sort of the key's argument, Nat → Nat, determines A = Nat
        ctx.exact(ctx.thm(keep, {key: (h, Eq(h, h))}))

    @thy.theorem
    def foreign() -> Prop:
        return Eq(zero, zero)

    @thy.proof(foreign)
    def _(ctx: ProofContext) -> None:
        with pytest.raises(TacticError):  # B is not a parameter of this theorem
            ctx.thm(keep, sorts={A: Fun(B, Nat)})
        ctx.rfl()

    assert own(thy) == [Status.VERIFIED] * 3


def test_dev_graph_json_round_trip(tmp_path: Path) -> None:
    thy = Theory("demo.l4.json", imports=[arith])
    double = thy.define("double", [Nat], Nat, lambda k: add(k, k))
    assert thy.check().ok and double is not None
    graph = build_graph(thy.export(tmp_path / "j.axwp").read_bytes(), EXTENSIONAL_AXIOMS)
    data = json.loads(json.dumps(graph.to_json()))
    assert any(node["kind"] == "definition" for node in data["nodes"])
