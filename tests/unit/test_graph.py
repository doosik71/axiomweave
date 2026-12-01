"""Dependency graph of a kernel-accepted certificate (tooling-spec §2)."""

import json

import pytest

from axiomweave.kernel import STANDARD_AXIOMS
from axiomweave.kernel.axioms import CLASSICAL_EM
from axiomweave.knowledge.graph import MENTIONS, USES, Edge, Graph, GraphError, build_graph
from tests.helpers import (
    atom,
    bundle,
    const,
    encode,
    forall,
    hyp,
    imp,
    imp_i,
    l1_bundle,
    pred,
    ref,
    sort,
    theorem,
    var,
)

P, Q = atom("P"), atom("Q")
EM_STATEMENT = ["or", P, imp(P, ["false"])]
EM = {**CLASSICAL_EM, "hash": STANDARD_AXIOMS["classical.em"]}
ID = theorem("demo.logic.id", imp(P, P), imp_i("h", P, hyp("h")))
TWICE = theorem("demo.logic.twice", imp(Q, Q), ref("thm", ID, {"P": Q}))
ID_AGAIN = theorem("demo.logic.id_again", imp(P, P), ref("thm", ID))
EM_INST = theorem("demo.logic.em_inst", EM_STATEMENT, ref("ax", EM), ("classical.em",))
ON_TOP = theorem("demo.logic.on_top", EM_STATEMENT, ref("thm", EM_INST), ("classical.em",))


def graph_of(data: object) -> Graph:
    return build_graph(encode(data), STANDARD_AXIOMS)


def test_uses_edges_and_queries() -> None:
    graph = graph_of(bundle(EM, ID, TWICE, ID_AGAIN))
    assert [n.name for n in graph.nodes] == [
        "classical.em",
        "demo.logic.id",
        "demo.logic.twice",
        "demo.logic.id_again",
    ]
    assert graph.node("classical.em").standard
    assert Edge("demo.logic.twice", "demo.logic.id", USES) in graph.edges
    assert graph.targets("demo.logic.twice") == ["demo.logic.id"]
    assert graph.dependents("demo.logic.id") == ["demo.logic.twice", "demo.logic.id_again"]
    assert graph.why("demo.logic.twice", "demo.logic.id") == ["demo.logic.twice", "demo.logic.id"]
    assert graph.why("demo.logic.id", "demo.logic.twice") is None


def test_classical_dependency_path() -> None:
    graph = graph_of(bundle(EM, ID, EM_INST, ON_TOP))
    assert graph.why("demo.logic.on_top", "classical.em") == [
        "demo.logic.on_top",
        "demo.logic.em_inst",
        "classical.em",
    ]
    assert graph.node("demo.logic.on_top").axioms == ("classical.em",)
    assert graph.why("demo.logic.id", "classical.em") is None
    assert graph.dependencies("demo.logic.on_top") == ["classical.em", "demo.logic.em_inst"]


def test_mentions_edges_for_sorts_and_constants() -> None:
    U = "demo.fol.U"
    a = ["app", "demo.fol.a", []]
    everyone = forall(U, pred("demo.fol.Even", var(0)))
    proof = imp_i("h", everyone, {"rule": "all_e", "of": hyp("h"), "term": a})
    inst = theorem("demo.fol.inst", imp(everyone, pred("demo.fol.Even", a)), proof)
    declarations = (sort(U), const("demo.fol.a", [], U), const("demo.fol.Even", [U], "prop"))
    graph = graph_of(l1_bundle(*declarations, inst))
    assert graph.targets("demo.fol.a", MENTIONS) == [U]
    assert graph.targets("demo.fol.Even", MENTIONS) == [U]
    assert graph.targets("demo.fol.inst", MENTIONS) == [U, "demo.fol.Even", "demo.fol.a"]
    assert graph.targets("demo.fol.inst", USES) == []
    assert graph.dependents(U) == ["demo.fol.a", "demo.fol.Even", "demo.fol.inst"]


def test_rejected_declarations_are_left_out() -> None:
    bad = theorem("demo.logic.bad", Q, imp_i("h", P, hyp("h")))
    user = theorem("demo.logic.user", Q, ref("thm", bad))
    graph = graph_of(bundle(ID, bad, user))
    assert [n.name for n in graph.nodes] == ["demo.logic.id"]
    assert graph.rejected == ("demo.logic.bad", "demo.logic.user")
    tampered = bundle(ID)
    tampered["bundle_hash"] = "sha256:" + "0" * 64
    with pytest.raises(GraphError):
        graph_of(tampered)


def test_output_formats_are_deterministic() -> None:
    graph = graph_of(bundle(EM, ID, TWICE))
    data = graph.to_json()
    assert json.loads(json.dumps(data)) == data
    assert data["edges"] == [{"from": "demo.logic.twice", "to": "demo.logic.id", "kind": "uses"}]
    dot = graph.to_dot()
    assert dot.startswith('digraph "demo.logic" {')
    assert '"demo.logic.twice" -> "demo.logic.id";' in dot
    assert 'fillcolor="lightgray"' in dot  # the standard axiom
    text = graph.to_text()
    assert "theorem  demo.logic.twice  [axioms: -]\n    uses: demo.logic.id\n" in text
    assert graph_of(bundle(EM, ID, TWICE)).to_dot() == dot


def test_higher_order_binders_mention_the_sorts_of_their_types() -> None:
    """A function type at a binder or λ is not a name (it crashed before M12b)."""
    u = "demo.hol.U"
    fun = ["fun", u, "prop"]
    proof = {
        "rule": "all_i",
        "sort": fun,
        "body": {"rule": "eq_refl", "term": var(0)},
    }
    eta = theorem("demo.hol.eta_refl", ["forall", fun, ["eq", var(0), var(0)]], proof)
    data = bundle(sort(u), eta, theory="demo.hol", fragment="L4")
    graph = graph_of(data)
    assert Edge("demo.hol.eta_refl", u, MENTIONS) in graph.edges
