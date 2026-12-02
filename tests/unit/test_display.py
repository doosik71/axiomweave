"""HTML rendering for Jupyter (tooling-spec §3)."""

from types import SimpleNamespace

import pytest

from axiomweave import ProofContext, Prop, Theory
from axiomweave.ai.search import SearchResults
from axiomweave.display import code, report_html, table
from axiomweave.kernel import STANDARD_AXIOMS
from axiomweave.knowledge.graph import build_graph
from axiomweave.lib.logic.propositional import propositional
from tests.helpers import bundle, encode, hyp, imp, imp_i, theorem

P, Q, R = Prop.symbol("P"), Prop.symbol("Q"), Prop.symbol("R")
P_JSON = ["atom", "P"]  # kernel encoding of P


def test_text_is_escaped() -> None:
    assert code("<b>&</b>") == "<code>&lt;b&gt;&amp;&lt;/b&gt;</code>"
    html = table(("a<b",), [[code("x<y")]])
    assert "a&lt;b" in html and "x&lt;y" in html and "<b>" not in html.replace("<b>a", "")
    fake = SimpleNamespace(
        theory="demo.<x>",
        ok=False,
        results=[
            SimpleNamespace(
                name="demo.t",
                status=SimpleNamespace(value="REJECTED"),
                axioms=None,
                diagnostics=["[elaboration] TacticError: <script>alert(1)</script>"],
            )
        ],
        rejected=[SimpleNamespace(name="demo.<c>", kind="const", diagnostic="[kernel] <script>")],
    )
    rendered = report_html(fake)
    assert "<script>" not in rendered
    assert "&lt;script&gt;" in rendered and "demo.&lt;x&gt;" in rendered
    assert "demo.&lt;c&gt;" in rendered  # rejected declarations are escaped too


def test_report_goals_and_search_render() -> None:
    thy = Theory("demo.display", imports=[propositional])
    captured: list[object] = []

    @thy.theorem
    def t() -> Prop:
        return (P >> Q) >> ((Q >> R) >> (P >> R))

    @thy.proof(t)
    def _(ctx: ProofContext) -> None:
        captured.append(ctx._repr_html_())
        captured.append(ctx.search(limit=2))
        h1 = ctx.intro()
        captured.append(ctx.goals[0]._repr_html_())
        h2 = ctx.intro()
        h3 = ctx.intro()
        ctx.exact(ctx.mp(h2, ctx.mp(h1, h3)))

    report = thy.check()
    html = report._repr_html_()
    assert "theory demo.display" in html and "demo.display.t" in html and "VERIFIED" in html
    assert "goal 1/1" in captured[0] and "⊢" in captured[0]
    results = captured[1]
    assert isinstance(results, SearchResults) and isinstance(results, tuple)
    assert results[0].name == "propositional.imp_trans"
    assert "propositional.imp_trans" in results._repr_html_()
    assert "search result" in results._repr_html_()
    assert "h1" in captured[2]
    assert report._repr_html_() == html  # deterministic


def test_graph_renders() -> None:
    ident = theorem("demo.logic.id", imp(P_JSON, P_JSON), imp_i("h", P_JSON, hyp("h")))
    graph = build_graph(encode(bundle(ident)), STANDARD_AXIOMS)
    html = graph._repr_html_()
    assert "graph of demo.logic: 1 nodes, 0 edges" in html
    assert "demo.logic.id" in html


def test_counterexample_renders() -> None:
    pytest.importorskip("z3")
    from axiomweave.backends.smt import counterexample

    html = counterexample(P >> Q)._repr_html_()
    assert "found" in html and "<code>P</code>" in html and "<code>true</code>" in html
