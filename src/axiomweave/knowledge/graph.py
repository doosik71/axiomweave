"""Dependency graph of a kernel-accepted certificate (tooling-spec §2).

Nodes are the accepted declarations of a bundle. A `uses` edge goes from a
theorem to each theorem or axiom its proof refers to (`thm`/`ax` nodes); a
`mentions` edge goes from a declaration to each sort or constant its statement
or signature contains. The graph is built only after the kernel has accepted
the bundle, from the same JSON the kernel checked.
"""

import json
from collections import deque
from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from typing import Any

from axiomweave.kernel import REJECTED, STANDARD_AXIOMS, check_bundle, load_bundle
from axiomweave.kernel.errors import Diagnostic

USES = "uses"
MENTIONS = "mentions"


class GraphError(Exception):
    """The kernel rejected the bundle, so no graph is built."""

    def __init__(self, diagnostic: Diagnostic) -> None:
        super().__init__(f"{diagnostic.code} at {diagnostic.path}: {diagnostic.message}")
        self.diagnostic = diagnostic


@dataclass(frozen=True)
class Node:
    name: str
    kind: str  # "sort", "const", "axiom", "theorem", and "definition", "typedef", "spec"
    status: str  # "ACCEPTED" or "VERIFIED"
    axioms: tuple[str, ...] = ()  # computed dependencies of a theorem
    standard: bool = False  # an axiom of the standard allow list


@dataclass(frozen=True)
class Edge:
    source: str
    target: str
    kind: str  # USES or MENTIONS


@dataclass(frozen=True)
class Graph:
    theory: str
    bundle_hash: str
    nodes: tuple[Node, ...]
    edges: tuple[Edge, ...]
    rejected: tuple[str, ...]

    def node(self, name: str) -> Node:
        for node in self.nodes:
            if node.name == name:
                return node
        raise KeyError(name)

    def targets(self, name: str, kind: str | None = None) -> list[str]:
        """Direct dependencies of `name`, in bundle order."""
        return [e.target for e in self.edges if e.source == name and kind in (None, e.kind)]

    def dependencies(self, name: str, kind: str | None = None) -> list[str]:
        """All declarations `name` depends on, transitively, in bundle order."""
        seen: set[str] = set()
        pending = [name]
        while pending:
            for target in self.targets(pending.pop(), kind):
                if target not in seen:
                    seen.add(target)
                    pending.append(target)
        return [n.name for n in self.nodes if n.name in seen]

    def dependents(self, name: str, kind: str | None = None) -> list[str]:
        """All declarations that depend on `name`, transitively, in bundle order."""
        return [n.name for n in self.nodes if name in self.dependencies(n.name, kind)]

    def why(self, source: str, target: str) -> list[str] | None:
        """A shortest chain of `uses` edges from source to target, or None."""
        previous: dict[str, str | None] = {source: None}
        queue = deque([source])
        while queue:
            current = queue.popleft()
            if current == target:
                path = [current]
                while previous[path[-1]] is not None:
                    path.append(previous[path[-1]])  # type: ignore[arg-type]
                return path[::-1]
            for nxt in self.targets(current, USES):
                if nxt not in previous:
                    previous[nxt] = current
                    queue.append(nxt)
        return None

    # --- output (tooling-spec §2.4) -------------------------------------------------

    def to_json(self) -> dict[str, Any]:
        return {
            "theory": self.theory,
            "bundle_hash": self.bundle_hash,
            "nodes": [
                {
                    "name": n.name,
                    "kind": n.kind,
                    "status": n.status,
                    "axioms": list(n.axioms),
                    "standard": n.standard,
                }
                for n in self.nodes
            ],
            "edges": [{"from": e.source, "to": e.target, "kind": e.kind} for e in self.edges],
            "rejected": list(self.rejected),
        }

    def to_dot(self) -> str:
        shapes = {
            "sort": "box",
            "const": "ellipse",
            "axiom": "diamond",
            "theorem": "box",
            "definition": "octagon",
            "typedef": "box3d",
            "spec": "hexagon",
            "inductive": "box3d",
        }
        lines = [f"digraph {json.dumps(self.theory)} {{", "  rankdir=BT;"]
        for n in self.nodes:
            attrs = [f"shape={shapes[n.kind]}", f"label={json.dumps(n.name)}"]
            if n.kind == "theorem":
                attrs.append('style="rounded"')
            if n.standard:
                attrs.append('style="filled"')
                attrs.append('fillcolor="lightgray"')
            lines.append(f"  {json.dumps(n.name)} [{', '.join(attrs)}];")
        for e in self.edges:
            style = "" if e.kind == USES else " [style=dashed]"
            lines.append(f"  {json.dumps(e.source)} -> {json.dumps(e.target)}{style};")
        lines.append("}")
        return "\n".join(lines) + "\n"

    def _repr_html_(self) -> str:
        from axiomweave.display import graph_html

        return graph_html(self)

    def to_text(self) -> str:
        lines = []
        for n in self.nodes:
            head = f"{n.kind:<8} {n.name}"
            if n.kind == "theorem":
                head += f"  [axioms: {', '.join(n.axioms) or '-'}]"
            if n.standard:
                head += "  (standard)"
            lines.append(head)
            uses = self.targets(n.name, USES)
            mentions = self.targets(n.name, MENTIONS)
            if uses:
                lines.append(f"    uses: {', '.join(uses)}")
            if mentions:
                lines.append(f"    mentions: {', '.join(mentions)}")
        for name in self.rejected:
            lines.append(f"rejected {name}")
        return "\n".join(lines) + "\n"


# --- building (tooling-spec §2.2–2.3) --------------------------------------------------


def _type_names(value: Any) -> Iterator[str]:
    """Sort and datatype names in a type (kernel-spec §19.2, §21.2)."""
    if isinstance(value, list) and value[:1] == ["fun"]:
        yield from _type_names(value[1])
        yield from _type_names(value[2])
    elif isinstance(value, list) and value[:1] == ["ty"]:
        yield value[1]
        for arg in value[2]:
            yield from _type_names(arg)
    elif isinstance(value, str) and value != "prop":
        yield value


def _symbols(value: Any) -> Iterator[str]:
    """Sort and constant names in a kernel proposition or term (kernel-spec §4, §13.3,
    §19.3, §21.2)."""
    if not isinstance(value, list) or not value:
        return
    tag = value[0]
    if tag in ("app", "pred"):
        yield value[1]
        for arg in value[2]:
            yield from _symbols(arg)
    elif tag == "papp":
        yield value[1]
        for ty in value[2]:
            yield from _type_names(ty)
        for arg in value[3]:
            yield from _symbols(arg)
    elif tag in ("forall", "exists", "lam"):
        yield from _type_names(value[1])
        yield from _symbols(value[2])
    elif tag in ("and", "or", "imp", "eq"):
        yield from _symbols(value[1])
        yield from _symbols(value[2])
    elif tag in ("pvar", "call"):
        for arg in value[2]:
            yield from _symbols(arg)


# derivation rules that refer to a declaration by name (kernel-spec §5, §18, §20, §21)
_REFERRING = (
    "thm",
    "ax",
    "def",
    "spec",
    "typedef_pred",
    "typedef_inj",
    "typedef_lift",
    "ind_inj",
    "ind_distinct",
    "ind_induct",
    "ind_rec",
)


def _references(value: Any) -> Iterator[str]:
    """Names of the declarations (theorems, axioms, definitions, type definitions and
    specifications) a derivation refers to."""
    if isinstance(value, dict):
        if value.get("rule") in _REFERRING:
            yield value["name"]
        for item in value.values():
            yield from _references(item)
    elif isinstance(value, list):
        for item in value:
            yield from _references(item)


def build_graph(data: bytes, allowed_axioms: Mapping[str, str]) -> Graph:
    """Check a certificate with the kernel and build the graph of its accepted part."""
    report = check_bundle(data, allowed_axioms)
    if not report.bundle_ok:
        assert report.bundle_error is not None
        raise GraphError(report.bundle_error)
    bundle = load_bundle(data)  # format 1 or 2, plain or gzip (kernel-spec §22.7)
    nodes: list[Node] = []
    edges: list[Edge] = []
    seen: set[Edge] = set()
    accepted: set[str] = set()
    typedefs: set[str] = set()
    owner: dict[str, str] = {}

    def declaration_of(symbol: str) -> str:
        """T.rep belongs to typedef T; constructors and D.rec belong to inductive D."""
        if symbol in owner:
            return owner[symbol]
        if symbol.endswith(".rep") and symbol[: -len(".rep")] in typedefs:
            return symbol[: -len(".rep")]
        return symbol

    for decl, result in zip(bundle["declarations"], report.results, strict=True):
        if result.status == REJECTED:
            continue
        name, kind = decl["name"], decl["kind"]
        accepted.add(name)
        standard = kind == "axiom" and STANDARD_AXIOMS.get(name) == decl["hash"]
        nodes.append(Node(name, kind, result.status, tuple(result.axioms or ()), standard))
        if kind == "typedef":
            typedefs.add(name)
        if kind == "inductive":
            owner[name + ".rec"] = name
            for ctor in decl["constructors"]:
                owner[ctor["name"]] = name
        mentioned: list[str] = []
        if kind in ("const", "definition", "spec"):
            for sort in [*decl["args"], decl["result"]]:
                mentioned.extend(_type_names(sort))
        if kind == "inductive":
            for ctor in decl["constructors"]:
                for arg in ctor["args"]:
                    mentioned.extend(_type_names(arg))
        if kind in ("axiom", "theorem", "definition"):
            mentioned.extend(_symbols(decl["statement"]))
        if kind == "typedef":
            mentioned.extend([*_type_names(decl["over"]), *_symbols(decl["pred"])])
        used = list(_references(decl["proof"])) if kind == "theorem" else []
        if kind == "spec":
            used.append(decl["exists"])  # the theorem ∃y. Q(y) that justifies it
        for target, edge_kind in [*((u, USES) for u in used), *((m, MENTIONS) for m in mentioned)]:
            edge = Edge(name, declaration_of(target), edge_kind)
            if edge.target in accepted and edge.target != name and edge not in seen:
                seen.add(edge)
                edges.append(edge)
    rejected = tuple(r.name for r in report.results if r.status == REJECTED)
    return Graph(bundle["theory"], bundle["bundle_hash"], tuple(nodes), tuple(edges), rejected)
