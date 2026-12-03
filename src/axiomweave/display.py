"""HTML rendering for Jupyter (tooling-spec §3).

Objects define `_repr_html_` by calling these functions. Every piece of text is
escaped, and the output depends only on the object, so it is deterministic.
"""

from collections.abc import Iterable, Sequence
from html import escape
from typing import Any

_STATUS_COLORS = {
    "VERIFIED": "#1a7f37",
    "ACCEPTED": "#1a7f37",
    "REJECTED": "#cf222e",
    "UNPROVEN": "#9a6700",
    "found": "#cf222e",
    "none": "#1a7f37",
    "unknown": "#9a6700",
}
_TABLE = 'style="border-collapse:collapse;text-align:left"'
_CELL = 'style="padding:2px 8px;border-bottom:1px solid #ddd;vertical-align:top"'


def badge(status: str) -> str:
    color = _STATUS_COLORS.get(status, "#57606a")
    return f'<span style="color:{color};font-weight:bold">{escape(status)}</span>'


def code(text: str) -> str:
    return f"<code>{escape(text)}</code>"


def table(headers: Sequence[str], rows: Iterable[Sequence[str]]) -> str:
    """A table whose cells are already HTML (escape text with `code` or `escape`)."""
    head = "".join(f"<th {_CELL}>{escape(h)}</th>" for h in headers)
    body = "".join(
        "<tr>" + "".join(f"<td {_CELL}>{cell}</td>" for cell in row) + "</tr>" for row in rows
    )
    return f"<table {_TABLE}><thead><tr>{head}</tr></thead><tbody>{body}</tbody></table>"


def section(title: str, body: str) -> str:
    return f'<div class="axiomweave"><div><b>{title}</b></div>{body}</div>'


# --- objects -------------------------------------------------------------------------


def goals_html(goals: Sequence[Any]) -> str:
    """Goal views (ProofContext.goals): variables, hypotheses and the target."""
    if not goals:
        return section("no goals", "")
    parts = []
    for i, goal in enumerate(goals, start=1):
        rows = [[code(v.name), code(str(v.sort))] for v in goal.variables]
        rows += [[code(name), code(str(prop))] for name, prop in goal.context]
        rows.append(["⊢", code(str(goal.target))])
        parts.append(section(f"goal {i}/{len(goals)}", table(("name", "type"), rows)))
    return "".join(parts)


def report_html(report: Any) -> str:
    """CheckReport: one row per theorem, then one per rejected declaration."""
    rows = []
    for r in report.results:
        axioms = ", ".join(sorted(r.axioms)) if r.axioms else ""
        notes = "<br>".join(escape(str(d).splitlines()[0]) for d in r.diagnostics)
        rows.append([code(r.name), badge(r.status.value), code(axioms) if axioms else "", notes])
    for issue in report.rejected:
        note = escape(f"{issue.kind}: " + str(issue.diagnostic).splitlines()[0])
        rows.append([code(issue.name), badge("REJECTED"), "", note])
    if report.ok:
        overall = "VERIFIED"
    elif report.rejected or any(r.status.value == "REJECTED" for r in report.results):
        overall = "REJECTED"
    else:
        overall = "UNPROVEN"  # only open proofs: shown as such, not as a rejection
    title = f"theory {escape(report.theory)}: {badge(overall)}"
    return section(title, table(("theorem", "status", "axioms", "diagnostics"), rows))


def counterexample_html(result: Any) -> str:
    title = f"counterexample search: {badge(result.status)} ({escape(result.solver)}; "
    title += f"premises: {escape(result.premises)})"
    body = ""
    if result.reason:
        body += f"<div>reason: {escape(result.reason)}</div>"
    if result.model is not None:
        rows = [[code(sort), code(", ".join(elements))] for sort, elements in result.model.domains]
        rows += [[code(name), code(value)] for name, value in result.model.values]
        body += table(("symbol", "value"), rows)
        if not result.checked:
            body += "<div>not re-checked</div>"
    return section(title, body)


def search_html(results: Sequence[Any]) -> str:
    rows = [
        [
            code(r.name),
            code(r.code),
            "<br>".join(code(str(p)) for p in r.premises),
            code(", ".join(sorted(r.axioms))) if r.axioms else "",
        ]
        for r in results
    ]
    title = f"{len(results)} search result{'s' if len(results) != 1 else ''}"
    return section(title, table(("name", "instance", "remaining goals", "axioms"), rows))


def graph_html(graph: Any) -> str:
    rows = []
    for n in graph.nodes:
        uses = ", ".join(graph.targets(n.name, "uses"))
        mentions = ", ".join(graph.targets(n.name, "mentions"))
        kind = escape(n.kind) + (" (standard)" if n.standard else "")
        rows.append([code(n.name), kind, badge(n.status), code(uses), code(mentions)])
    title = f"graph of {escape(graph.theory)}: {len(graph.nodes)} nodes, {len(graph.edges)} edges"
    body = table(("declaration", "kind", "status", "uses", "mentions"), rows)
    if graph.rejected:
        body += f"<div>rejected: {code(', '.join(graph.rejected))}</div>"
    return section(title, body)


# --- LaTeX for notebooks (tooling-spec §5) ---------------------------------------------


def latex(x: Any) -> str:
    """The LaTeX of a Prop, Term, Sort, GoalView or Fact, without `$` delimiters."""
    from axiomweave.core.expressions import Prop, Sort, Term
    from axiomweave.language import latex as render
    from axiomweave.language.proof import Fact, GoalView

    if isinstance(x, Prop):
        return render.prop(x)
    if isinstance(x, Term):
        return render.term(x)
    if isinstance(x, Sort):
        return render.sort(x)
    if isinstance(x, GoalView):
        return render.goal(x.variables, x.context, x.target)
    if isinstance(x, Fact):
        return render.prop(x.prop)
    raise TypeError(f"latex expects a Prop, Term, Sort, GoalView or Fact, got {x!r}")


class Formula:
    """Shows a Prop, Term, Sort, GoalView, Fact or ProofContext as Markdown math."""

    def __init__(self, value: Any) -> None:
        self.value = value

    def _repr_markdown_(self) -> str:
        from axiomweave.language.proof import ProofContext

        if isinstance(self.value, ProofContext):
            goals = self.value.goals
            if not goals:
                return "no goals"
            return "\n\n".join(
                f"goal {i}/{len(goals)}\n\n$${latex(g)}$$" for i, g in enumerate(goals, start=1)
            )
        return f"$${latex(self.value)}$$"

    def __str__(self) -> str:
        return str(self.value)

    def __repr__(self) -> str:
        return f"Formula({self.value!r})"


def formula(x: Any) -> Formula:
    """Wrap x so that a notebook shows it as math (tooling-spec §5.2)."""
    from axiomweave.language.proof import ProofContext

    if not isinstance(x, ProofContext):
        latex(x)  # TypeError for anything else
    return Formula(x)
