"""Certificate format 2: structure sharing for export (kernel-spec §22.3, §22.7).

`share(bundle)` turns a v1 bundle into a v2 bundle whose `shared` table holds every
array or object subtree of the declarations that occurs more than once and is longer
than a reference. Hashes do not change: the kernel defines them on the expanded v1
bundle. Not trusted: the kernel expands and checks whatever this module writes.
"""

import gzip
from typing import Any

from axiomweave.kernel.certificate import SHARED_FORMAT_VERSION, canonical_json

_MIN_SHARED_BYTES = 16  # a reference {"#":N} takes 7–14 bytes


def share(bundle: dict[str, Any]) -> dict[str, Any]:
    """The v2 bundle of a v1 bundle (same hashes after expansion)."""
    keys: dict[tuple[Any, ...], int] = {}  # structural key -> node id (hash-consing)
    nodes: list[tuple[str, Any]] = []  # node id -> ("list", child ids) | ("dict", items)
    sizes: list[int] = []
    uses: list[int] = []

    def intern(value: Any) -> Any:
        """A node id for a container, or the value itself for a scalar."""
        if isinstance(value, list):
            children = tuple(intern(v) for v in value)
            key: tuple[Any, ...] = ("l", *(_child_key(c) for c in children))
            node: tuple[str, Any] = ("list", children)
            size = 2 + max(len(children) - 1, 0) + sum(_size(c, sizes) for c in children)
        elif isinstance(value, dict):
            items = tuple((k, intern(value[k])) for k in sorted(value))
            key = ("d", *((k, _child_key(c)) for k, c in items))
            node = ("dict", items)
            size = 2 + max(len(items) - 1, 0)
            size += sum(len(canonical_json(k)) + 1 + _size(c, sizes) for k, c in items)
        else:
            return _Scalar(value)
        found = keys.get(key)
        if found is None:
            found = keys[key] = len(nodes)
            nodes.append(node)
            sizes.append(size)
            uses.append(0)
            for child in _children(node):
                if isinstance(child, int):
                    uses[child] += 1
        return found

    roots = []
    for decl in bundle["declarations"]:
        fields = {}
        for key, value in decl.items():
            if key in ("hash", "axioms") or not isinstance(value, list | dict):
                fields[key] = _Scalar(value)
            else:
                node_id = intern(value)
                uses[node_id] += 1
                fields[key] = node_id
        roots.append(fields)

    table: list[Any] = []
    index: dict[int, int] = {}

    def emit(node_id: int) -> Any:
        """The encoding of a node: a reference if it is shared, else its JSON."""
        if node_id in index:
            return {"#": index[node_id]}
        kind, content = nodes[node_id]
        if kind == "list":
            value: Any = [_encode(c, emit) for c in content]
        else:
            value = {k: _encode(c, emit) for k, c in content}
        if uses[node_id] >= 2 and sizes[node_id] > _MIN_SHARED_BYTES:
            index[node_id] = len(table)
            table.append(value)
            return {"#": index[node_id]}
        return value

    declarations = [{k: _encode(v, emit) for k, v in fields.items()} for fields in roots]
    result = {k: v for k, v in bundle.items() if k not in ("declarations", "bundle_hash")}
    result["format_version"] = SHARED_FORMAT_VERSION
    result["shared"] = table
    result["declarations"] = declarations
    result["bundle_hash"] = bundle["bundle_hash"]
    return result


class _Scalar:
    __slots__ = ("value",)

    def __init__(self, value: Any) -> None:
        self.value = value


def _child_key(child: Any) -> Any:
    if isinstance(child, _Scalar):
        return ("s", type(child.value).__name__, child.value)
    return child


def _children(node: tuple[str, Any]) -> list[Any]:
    kind, content = node
    return list(content) if kind == "list" else [c for _, c in content]


def _size(child: Any, sizes: list[int]) -> int:
    if isinstance(child, _Scalar):
        return len(canonical_json(child.value))
    return sizes[child]


def _encode(child: Any, emit: Any) -> Any:
    if isinstance(child, _Scalar):
        return child.value
    return emit(child)


def compress(data: bytes) -> bytes:
    """gzip with a fixed timestamp, so the same bundle gives the same file."""
    return gzip.compress(data, compresslevel=9, mtime=0)
