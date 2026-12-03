"""JSON restrictions, canonical form, hashes and decoding of L0/L1 certificates.

Implements kernel-spec §3 (names), §4 (propositions), §5 (derivation trees),
§6 (bundle structure), §7 (canonical JSON and SHA-256 hashes) and, for
fragment L1, §13.2–13.6 (terms, quantifiers, declarations, de Bruijn operations)
and, for fragment L2, §14 (equality); fragment L2S adds sort parameters (§16), L4
higher-order terms (§19), L4T type definitions and constant specifications (§20) and L5
inductive datatypes and polymorphic constants (§21).
"""

import hashlib
import json
import re
import zlib
from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any, NoReturn

from axiomweave.kernel.errors import (
    E_FORMAT,
    E_FRAGMENT,
    E_LIMIT,
    E_NAME,
    E_TYPE,
    E_VAR_ESCAPE,
    E_VERSION,
    KernelError,
)

FORMAT = "axwp"
FORMAT_VERSION = 1  # the version of the expanded bundle that hashes are defined on
SHARED_FORMAT_VERSION = 2  # structure sharing (kernel-spec §22)
GZIP_MAGIC = b"\x1f\x8b"
L0, L1, L2, L2S, L2D, L4, L4T, L5 = "L0", "L1", "L2", "L2S", "L2D", "L4", "L4T", "L5"
FRAGMENTS = frozenset({L0, L1, L2, L2S, L2D, L4, L4T, L5})
FIRST_ORDER = frozenset({L1, L2, L2S, L2D, L4, L4T, L5})  # terms, sorts and quantifiers
EQUALITY = frozenset({L2, L2S, L2D, L4, L4T, L5})  # fragments with equality
SORT_PARAMS = frozenset({L2S, L2D, L4, L4T, L5})  # fragments with sort parameters (§16)
DEFINITIONS = frozenset({L2D, L4, L4T, L5})  # fragments with definitions (kernel-spec §18)
HIGHER_ORDER = frozenset({L4, L4T, L5})  # fragments with higher-order terms (kernel-spec §19)
TYPE_DEFINITIONS = frozenset({L4T, L5})  # typedef and spec (kernel-spec §20)

RESERVED_WORDS = frozenset({"and", "or", "imp", "false"})
PROP_RESULT = "prop"  # `result` of a const declaration whose type ends in Prop
PROP_TYPE = "prop"  # the type Prop in fragment L4 (kernel-spec §19.2)

# Tags outside each fragment that are reported as E_FRAGMENT (kernel-spec §4, §13.3, §14.2).
_OUTSIDE_L2_TAGS = frozenset({"lam", "call", "papp"})
_OUTSIDE_L1_TAGS = _OUTSIDE_L2_TAGS | {"eq"}
_OUTSIDE_L0_TAGS = _OUTSIDE_L1_TAGS | {"pvar", "pred", "forall", "exists", "var", "app"}
_OUTSIDE_TAGS = {
    L0: _OUTSIDE_L0_TAGS,
    L1: _OUTSIDE_L1_TAGS,
    L2: _OUTSIDE_L2_TAGS,
    L2S: _OUTSIDE_L2_TAGS,
    L2D: _OUTSIDE_L2_TAGS,
    L4: frozenset(),
    L4T: frozenset(),
    L5: frozenset(),
}

_IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
_HASH = re.compile(r"sha256:[0-9a-f]{64}")
_MAX_IDENTIFIER = 255
_MAX_DECL_NAME = 1023


@dataclass(frozen=True)
class Limits:
    """Resource limits (kernel-spec §8.5)."""

    max_bytes: int = 64 * 1024 * 1024
    max_depth: int = 512
    max_nodes: int = 10_000_000
    max_declarations: int = 100_000
    max_beta: int = 1_000_000  # β-reductions per declaration (L4, kernel-spec §19.7)
    max_nesting: int = 4_096  # nested β-reductions (L4)
    # format v2 (kernel-spec §22.5): shared entries, and the size of the expanded bundle
    max_shared: int = 10_000_000
    max_expanded_bytes: int = 1024 * 1024 * 1024
    max_expanded_nodes: int = 100_000_000


DEFAULT_LIMITS = Limits()


def _fail(code: str, path: str, message: str) -> NoReturn:
    raise KernelError(code, path, message)


# --- canonical JSON and hashes (kernel-spec §7.2–7.4) -------------------------


def canonical_json(value: Any) -> bytes:
    """Return the canonical ASCII bytes of a JSON value that satisfies §7.1."""
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode(
        "ascii"
    )


def sha256_tag(value: Any) -> str:
    return "sha256:" + hashlib.sha256(canonical_json(value)).hexdigest()


def declaration_hash(decl: dict[str, Any]) -> str:
    """Hash of a declaration object without its `hash` and `axioms` keys (§7.3)."""
    core = {k: v for k, v in decl.items() if k not in ("hash", "axioms")}
    return sha256_tag(core)


def bundle_hash(bundle: dict[str, Any]) -> str:
    """Hash of a bundle object without its `bundle_hash` key (§7.4)."""
    return sha256_tag({k: v for k, v in bundle.items() if k != "bundle_hash"})


# --- parsing with JSON restrictions (kernel-spec §7.1, §8.5) ------------------


def _nesting_depth(text: str) -> int:
    """Maximum array/object nesting depth, ignoring brackets inside strings."""
    depth = deepest = 0
    in_string = escaped = False
    for ch in text:
        if in_string:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_string = False
        elif ch == '"':
            in_string = True
        elif ch in "[{":
            depth += 1
            deepest = max(deepest, depth)
        elif ch in "]}":
            depth -= 1
    return deepest


def _reject_float(text: str) -> NoReturn:
    _fail(E_FORMAT, "$", f"non-integer number {text!r} is not allowed")


def _reject_constant(text: str) -> NoReturn:
    _fail(E_FORMAT, "$", f"constant {text} is not allowed")


def _no_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            _fail(E_FORMAT, "$", f"duplicate key {key!r}")
        result[key] = value
    return result


def _check_values(value: Any, path: str) -> None:
    """Allow only objects, arrays, printable-ASCII strings and non-negative integers."""
    if isinstance(value, dict):
        for key, item in value.items():
            _check_string(key, path)
            _check_values(item, f"{path}.{key}")
    elif isinstance(value, list):
        for index, item in enumerate(value):
            _check_values(item, f"{path}[{index}]")
    elif isinstance(value, str):
        _check_string(value, path)
    elif type(value) is int:
        if value < 0:
            _fail(E_FORMAT, path, "negative integers are not allowed")
    else:
        _fail(E_FORMAT, path, f"JSON value {value!r} is not allowed")


def _check_string(text: str, path: str) -> None:
    if not all(" " <= ch <= "~" for ch in text):
        _fail(E_FORMAT, path, "strings must be printable ASCII")


def parse_json(data: bytes, limits: Limits) -> Any:
    """Parse certificate bytes, enforcing size, depth and §7.1 value restrictions."""
    if not isinstance(data, bytes):
        _fail(E_FORMAT, "$", "input must be bytes")
    if len(data) > limits.max_bytes:
        _fail(E_LIMIT, "$", f"input exceeds {limits.max_bytes} bytes")
    if data.startswith(b"\xef\xbb\xbf"):
        _fail(E_FORMAT, "$", "UTF-8 BOM is not allowed")
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        _fail(E_FORMAT, "$", "input is not valid UTF-8")
    if _nesting_depth(text) > limits.max_depth:
        _fail(E_LIMIT, "$", f"nesting depth exceeds {limits.max_depth}")
    try:
        value = json.loads(
            text,
            object_pairs_hook=_no_duplicate_keys,
            parse_float=_reject_float,
            parse_constant=_reject_constant,
        )
    except json.JSONDecodeError as exc:
        _fail(E_FORMAT, "$", f"invalid JSON: {exc.msg}")
    _check_values(value, "$")
    return value


# --- format v2 and gzip (kernel-spec §22) -------------------------------------


def gunzip(data: bytes, limits: Limits) -> bytes:
    """The bytes of a certificate file: unwrapped if it is gzip (§22.4). At most one byte
    more than the size limit is decompressed, so that `parse_json` rejects a larger
    content."""
    if not isinstance(data, bytes) or not data.startswith(GZIP_MAGIC):
        return data  # parse_json checks the type and size
    inflater = zlib.decompressobj(16 + zlib.MAX_WBITS)  # gzip header, one member
    try:
        result = inflater.decompress(data, limits.max_bytes + 1)
    except zlib.error as exc:
        _fail(E_FORMAT, "$", f"invalid gzip data: {exc}")
    if len(result) > limits.max_bytes:
        return result  # rejected by parse_json (E_LIMIT)
    if not inflater.eof:
        _fail(E_FORMAT, "$", "truncated gzip data")
    if inflater.unused_data:
        _fail(E_FORMAT, "$", "gzip data with more than one member or trailing bytes")
    return result


def _is_ref(value: object) -> bool:
    return isinstance(value, dict) and "#" in value


def expand_shared(bundle: dict[str, Any], limits: Limits) -> dict[str, Any]:
    """The v1 bundle of a v2 bundle (kernel-spec §22.2–22.3, §22.5). Shared entries are
    resolved once and then referenced, not copied; the expanded size, node count and depth
    are computed per entry before anything is expanded."""
    shared = bundle.get("shared")
    if not isinstance(shared, list):
        _fail(E_FORMAT, "$.shared", "a format 2 bundle needs a 'shared' array")
    if len(shared) > limits.max_shared:
        _fail(E_LIMIT, "$.shared", f"more than {limits.max_shared} shared entries")
    resolved: list[Any] = []
    stats: list[tuple[int, int, int]] = []  # (canonical bytes, nodes, depth) per entry
    totals = [0, 0]

    def account(size: int, nodes: int, path: str) -> None:
        if size > limits.max_expanded_bytes:
            _fail(E_LIMIT, path, f"the expanded bundle exceeds {limits.max_expanded_bytes} bytes")
        if nodes > limits.max_expanded_nodes:
            _fail(E_LIMIT, path, f"the expanded bundle exceeds {limits.max_expanded_nodes} nodes")

    def resolve(value: Any, path: str, bound: int) -> tuple[Any, int, int, int]:
        """(expanded value, canonical bytes, JSON nodes, container depth)."""
        if _is_ref(value):
            index = value.get("#")
            if len(value) != 1 or type(index) is not int:
                _fail(E_FORMAT, path, "a reference is an object {'#': index}")
            if index >= bound:
                _fail(E_FORMAT, path, f"reference {index} must point to an earlier shared entry")
            return (resolved[index], *stats[index])
        if isinstance(value, list):
            items = [resolve(v, f"{path}[{i}]", bound) for i, v in enumerate(value)]
            size = 2 + max(len(items) - 1, 0) + sum(item[1] for item in items)
            nodes = 1 + sum(item[2] for item in items)
            depth = 1 + max((item[3] for item in items), default=0)
            account(size, nodes, path)
            return [item[0] for item in items], size, nodes, depth
        if isinstance(value, dict):
            entries = {k: resolve(v, f"{path}.{k}", bound) for k, v in value.items()}
            size = 2 + max(len(entries) - 1, 0)
            size += sum(len(canonical_json(k)) + 1 + e[1] for k, e in entries.items())
            nodes = 1 + sum(e[2] for e in entries.values())
            depth = 1 + max((e[3] for e in entries.values()), default=0)
            account(size, nodes, path)
            return {k: e[0] for k, e in entries.items()}, size, nodes, depth
        return value, len(canonical_json(value)), 1, 0

    for j, entry in enumerate(shared):
        path = f"$.shared[{j}]"
        if not isinstance(entry, list | dict) or _is_ref(entry):
            _fail(E_FORMAT, path, "a shared entry must be an array or an object")
        value, size, nodes, depth = resolve(entry, path, j)
        resolved.append(value)
        stats.append((size, nodes, depth))

    declarations = bundle.get("declarations")
    if not isinstance(declarations, list):
        _fail(E_FORMAT, "$.declarations", "declarations must be an array")
    expanded_decls = []
    for i, decl in enumerate(declarations):
        path = f"$.declarations[{i}]"
        if not isinstance(decl, dict) or _is_ref(decl):
            _fail(E_FORMAT, path, "a declaration must be an object, not a reference")
        result = {}
        for key, item in decl.items():
            if key in ("hash", "axioms") and _is_ref(item):
                _fail(E_FORMAT, f"{path}.{key}", f"'{key}' may not be a reference")
            value, size, nodes, depth = resolve(item, f"{path}.{key}", len(shared))
            if depth + 3 > limits.max_depth:  # bundle, declarations, declaration
                _fail(E_LIMIT, f"{path}.{key}", f"nesting depth exceeds {limits.max_depth}")
            totals[0] += size
            totals[1] += nodes
            account(totals[0], totals[1], path)
            result[key] = value
        expanded_decls.append(result)
    for key, item in bundle.items():
        if key != "declarations" and _is_ref(item):
            _fail(E_FORMAT, f"$.{key}", "bundle keys may not be references")
    expanded = {k: v for k, v in bundle.items() if k != "shared"}
    expanded["format_version"] = FORMAT_VERSION
    expanded["declarations"] = expanded_decls
    return expanded


def load_bundle(data: bytes, limits: Limits = DEFAULT_LIMITS) -> Any:
    """Parse a certificate file of format 1 or 2, plain or gzip, into the JSON value of
    its (expanded) v1 bundle (kernel-spec §22.7). Tools that read certificates use this."""
    value = parse_json(gunzip(data, limits), limits)
    if isinstance(value, dict) and value.get("format") == FORMAT:
        version = value.get("format_version")
        if type(version) is int and version == SHARED_FORMAT_VERSION:
            return expand_shared(value, limits)
        if type(version) is int and version != FORMAT_VERSION:
            _fail(E_VERSION, "$.format_version", f"unsupported version {version}")
    return value  # a v1 bundle with `shared` fails the key check of stage 2


# --- names (kernel-spec §3) ---------------------------------------------------


def _is_identifier(text: object) -> bool:
    return (
        isinstance(text, str)
        and len(text) <= _MAX_IDENTIFIER
        and _IDENTIFIER.fullmatch(text) is not None
    )


def check_local_name(name: object, path: str) -> str:
    """Validate an atom, schematic predicate or hypothesis name."""
    if not _is_identifier(name) or name in RESERVED_WORDS:
        _fail(E_NAME, path, f"invalid atom or hypothesis name {name!r}")
    assert isinstance(name, str)
    return name


def check_decl_name(name: object, path: str, min_segments: int = 2) -> str:
    """Validate a dotted declaration (or theory) name."""
    if not isinstance(name, str) or len(name) > _MAX_DECL_NAME:
        _fail(E_NAME, path, f"invalid declaration name {name!r}")
    segments = name.split(".")
    if len(segments) < min_segments or not all(_is_identifier(s) for s in segments):
        _fail(E_NAME, path, f"invalid declaration name {name!r}")
    return name


def check_hash(value: object, path: str) -> str:
    if not isinstance(value, str) or _HASH.fullmatch(value) is None:
        _fail(E_FORMAT, path, "hash must be 'sha256:' followed by 64 lowercase hex digits")
    return value


def check_keys(obj: object, expected: set[str], path: str) -> dict[str, Any]:
    if not isinstance(obj, dict):
        _fail(E_FORMAT, path, "expected an object")
    if set(obj) != expected:
        missing = sorted(expected - set(obj))
        extra = sorted(set(obj) - expected)
        _fail(E_FORMAT, path, f"wrong keys (missing {missing}, unexpected {extra})")
    return obj


def check_str(value: object, path: str) -> str:
    if not isinstance(value, str):
        _fail(E_FORMAT, path, "expected a string")
    return value


# --- propositions and terms (kernel-spec §4, §13.3, §13.6) --------------------

Prop = int  # index into a PropTable (propositions and L1 terms share the table)

# A type (kernel-spec §19.2): a sort or sort-parameter name, PROP_TYPE, or
# ("fun", domain, codomain). Before fragment L4 every type is a sort name.
Type = Any

# A schematic substitution value: (argument types, body). An atom has no
# argument types; the body of a `pvar` value lives under one binder per type.
SubstValue = tuple[tuple[Type, ...], Prop]

_BINDERS = ("forall", "exists", "lam")
_PAIRS = ("and", "or", "imp", "eq")
# ("papp", c, args, types): a polymorphic constant applied to types and terms (§21.2)
_APPLICATIONS = ("app", "pred", "pvar", "call", "papp")


def is_fun(ty: Type) -> bool:
    """True for a function type ("fun", τ, σ); a datatype application is ("ty", D, args)."""
    return isinstance(ty, tuple) and ty[0] == "fun"


def show_type(ty: Type) -> str:
    if isinstance(ty, tuple) and ty[0] == "ty":
        args = " ".join(
            f"({show_type(a)})" if isinstance(a, tuple) else show_type(a) for a in ty[2]
        )
        return f"{ty[1]} {args}"
    if isinstance(ty, tuple):
        domain = show_type(ty[1])
        if isinstance(ty[1], tuple):
            domain = f"({domain})"
        return f"{domain} → {show_type(ty[2])}"
    return "Prop" if ty == PROP_TYPE else str(ty)


def rename_type(ty: Type, mapping: Mapping[str, Type]) -> Type:
    """Replace sort-parameter names in a type (kernel-spec §16.4, §19.5, §21.2)."""
    if isinstance(ty, tuple):
        if ty[0] == "ty":
            return ("ty", ty[1], tuple(rename_type(a, mapping) for a in ty[2]))
        return ("fun", rename_type(ty[1], mapping), rename_type(ty[2], mapping))
    return mapping.get(ty, ty)


class PropTable:
    """Hash-consed proposition and term nodes, so that structural equality is integer equality.

    Nodes are ("atom", name), ("false",), (tag, left_id, right_id) for tag in
    {"and", "or", "imp"}, and in fragment L1 additionally ("pvar", name, args),
    ("pred", const, args), ("forall", sort, body), ("exists", sort, body),
    ("var", index) and ("app", const, args), where args is a tuple of term ids;
    in fragment L2 also ("eq", left_term, right_term); in fragment L4 also
    ("lam", type, body) and ("call", index, args), and binders carry types.
    Bound variables are de Bruijn indices (0 = innermost binder).
    """

    def __init__(self) -> None:
        self.nodes: list[tuple[Any, ...]] = []
        self._depth: list[int] = []
        self._index: dict[tuple[Any, ...], int] = {}
        self._budget: int | None = None
        self._atoms: dict[int, frozenset[str]] = {}
        self._loose: dict[int, int] = {}
        # Normalization limits of fragment L4 (kernel-spec §19.7); None = unlimited.
        self._max_depth: int | None = None
        self._beta: int | None = None
        self._max_nesting: int | None = None
        self._nesting = 0

    def set_budget(self, budget: int | None) -> None:
        """Limit the number of new nodes until the next call (None = unlimited)."""
        self._budget = budget

    def set_normalization(
        self, max_depth: int | None, max_beta: int | None, max_nesting: int | None
    ) -> None:
        """Limit the depth of new nodes, the number of β-reductions and their nesting."""
        self._max_depth, self._beta, self._max_nesting = max_depth, max_beta, max_nesting
        self._nesting = 0

    def _children(self, node: tuple[Any, ...]) -> tuple[int, ...]:
        tag = node[0]
        if tag in _PAIRS:
            return (node[1], node[2])
        if tag in _BINDERS:
            return (node[2],)
        if tag in _APPLICATIONS:
            return tuple(node[2])
        return ()

    def make(self, node: tuple[Any, ...]) -> Prop:
        found = self._index.get(node)
        if found is not None:
            return found
        depth = 1 + max((self._depth[c] for c in self._children(node)), default=0)
        if self._max_depth is not None and depth > self._max_depth:
            _fail(E_LIMIT, "$", f"a computed term is deeper than {self._max_depth}")
        if self._budget is not None:
            if self._budget <= 0:
                _fail(E_LIMIT, "$", "too many proposition nodes")
            self._budget -= 1
        self.nodes.append(node)
        self._depth.append(depth)
        self._index[node] = len(self.nodes) - 1
        return len(self.nodes) - 1

    def atoms(self, prop: Prop) -> frozenset[str]:
        """Names of the schematic variables (atoms and `pvar`s) occurring in `prop`."""
        cached = self._atoms.get(prop)
        if cached is not None:
            return cached
        node = self.nodes[prop]
        tag = node[0]
        result: frozenset[str] = frozenset()
        if tag == "atom":
            result = frozenset({node[1]})
        for child in self._children(node):
            result = result | self.atoms(child)
        if tag == "pvar":
            result = result | {node[1]}
        self._atoms[prop] = result
        return result

    def loose(self, prop: Prop) -> int:
        """One more than the largest free de Bruijn index (0 if there is none)."""
        cached = self._loose.get(prop)
        if cached is not None:
            return cached
        node = self.nodes[prop]
        tag = node[0]
        if tag == "var":
            result = node[1] + 1
        elif tag in _BINDERS:
            result = max(self.loose(node[2]) - 1, 0)
        else:
            result = max((self.loose(c) for c in self._children(node)), default=0)
            if tag == "call":
                result = max(result, node[1] + 1)
        self._loose[prop] = result
        return result

    def _map_vars(self, prop: Prop, leaf: Any, threshold: int) -> Prop:
        """Rebuild `prop`, replacing each ("var", i) at binder depth j by leaf(i, j) when
        i >= threshold + j; a ("call", i, args) there becomes apply(leaf(i, j), args).

        Subterms whose free indices are all below `threshold + j` are kept as is.
        """
        memo: dict[tuple[Prop, int], Prop] = {}

        def go(p: Prop, depth: int) -> Prop:
            if self.loose(p) <= threshold + depth:
                return p
            key = (p, depth)
            found = memo.get(key)
            if found is not None:
                return found
            node = self.nodes[p]
            tag = node[0]
            if tag == "var":
                result: Prop = leaf(node[1], depth)
            elif tag == "call":
                args = tuple(go(a, depth) for a in node[2])
                if node[1] < threshold + depth:
                    result = self.make(("call", node[1], args))
                else:
                    result = self.apply(leaf(node[1], depth), args)
            elif tag in ("app", "pred", "pvar"):
                result = self.make((tag, node[1], tuple(go(a, depth) for a in node[2])))
            elif tag == "papp":
                args = tuple(go(a, depth) for a in node[2])
                result = self.make(("papp", node[1], args, node[3]))
            elif tag in _BINDERS:
                result = self.make((tag, node[1], go(node[2], depth + 1)))
            else:  # and, or, imp, eq
                result = self.make((tag, go(node[1], depth), go(node[2], depth)))
            memo[key] = result
            return result

        return go(prop, 0)

    def apply(self, head: Prop, args: tuple[Prop, ...]) -> Prop:
        """Apply a β-normal term to β-normal arguments, reducing the redexes this creates
        (hereditary substitution, kernel-spec §19.5)."""
        while args:
            node = self.nodes[head]
            tag = node[0]
            if tag == "var":
                return self.make(("call", node[1], args))
            if tag == "call":
                return self.make(("call", node[1], (*node[2], *args)))
            if tag == "app":
                return self.make(("app", node[1], (*node[2], *args)))
            if tag == "papp":
                return self.make(("papp", node[1], (*node[2], *args), node[3]))
            if tag != "lam":
                _fail(E_TYPE, "$", f"{self.show(head)} is applied but is not a function")
            if self._beta is not None:
                if self._beta <= 0:
                    _fail(E_LIMIT, "$", "too many β-reductions")
                self._beta -= 1
            self._nesting += 1
            try:
                if self._max_nesting is not None and self._nesting > self._max_nesting:
                    _fail(E_LIMIT, "$", f"β-reductions nested deeper than {self._max_nesting}")
                head = self.instantiate(node[2], (args[0],))
            finally:
                self._nesting -= 1
            args = args[1:]
        return head

    def shift(self, prop: Prop, amount: int, cutoff: int = 0) -> Prop:
        """Add `amount` to free indices >= cutoff (kernel-spec §13.6 shift, shift')."""
        if amount == 0:
            return prop
        return self._map_vars(prop, lambda i, j: self.make(("var", i + amount)), cutoff)

    def instantiate(self, prop: Prop, terms: tuple[Prop, ...]) -> Prop:
        """Replace the n innermost free indices by `terms` (kernel-spec §13.6 inst; in L4
        the hereditary substitution of §19.5).

        `prop` lives under n extra binders; the last term replaces index 0.
        """
        n = len(terms)

        def leaf(i: int, j: int) -> Prop:
            if i < j + n:
                return self.shift(terms[n - 1 - (i - j)], j)
            return self.make(("var", i - n))

        return self._map_vars(prop, leaf, 0)

    def lower(self, prop: Prop, path: str) -> Prop:
        """Drop the innermost binder from scope; fail if it occurs (kernel-spec §13.6)."""

        def leaf(i: int, j: int) -> Prop:
            if i == j:
                _fail(E_VAR_ESCAPE, path, "the witness variable occurs in the conclusion")
            return self.make(("var", i - 1))

        return self._map_vars(prop, leaf, 0)

    def substitute(self, prop: Prop, subst: dict[str, SubstValue]) -> Prop:
        """Simultaneous schematic substitution (logic-spec §6.1, §12.6; kernel-spec §13.6)."""
        memo: dict[tuple[Prop, int], Prop] = {}

        def go(p: Prop, depth: int) -> Prop:
            if not (self.atoms(p) & subst.keys()):
                return p
            key = (p, depth)
            found = memo.get(key)
            if found is not None:
                return found
            node = self.nodes[p]
            tag = node[0]
            if tag == "atom":
                result = self.shift(subst[node[1]][1], depth)
            elif tag == "pvar":
                args = tuple(go(a, depth) for a in node[2])
                if node[1] in subst:
                    params, body = subst[node[1]]
                    result = self.instantiate(self.shift(body, depth, len(params)), args)
                else:
                    result = self.make(("pvar", node[1], args))
            elif tag in ("app", "pred", "call"):
                result = self.make((tag, node[1], tuple(go(a, depth) for a in node[2])))
            elif tag == "papp":
                args = tuple(go(a, depth) for a in node[2])
                result = self.make(("papp", node[1], args, node[3]))
            elif tag in _BINDERS:
                result = self.make((tag, node[1], go(node[2], depth + 1)))
            else:  # and, or, imp, eq; other nodes contain no schematic variables
                result = self.make((tag, go(node[1], depth), go(node[2], depth)))
            memo[key] = result
            return result

        return go(prop, 0)

    def rename_sorts(self, prop: Prop, mapping: Mapping[str, Type]) -> Prop:
        """Replace sort-parameter names in the types of binders (sort-parameter
        instantiation, kernel-spec §16.4, §19.5). Terms carry types only at binders."""
        memo: dict[Prop, Prop] = {}

        def go(p: Prop) -> Prop:
            found = memo.get(p)
            if found is not None:
                return found
            node = self.nodes[p]
            tag = node[0]
            if tag in _BINDERS:
                result = self.make((tag, rename_type(node[1], mapping), go(node[2])))
            elif tag in _PAIRS:
                result = self.make((tag, go(node[1]), go(node[2])))
            elif tag == "papp":  # its type arguments are renamed too (§21.2)
                types = tuple(rename_type(ty, mapping) for ty in node[3])
                result = self.make(("papp", node[1], tuple(go(a) for a in node[2]), types))
            elif tag in _APPLICATIONS:
                result = self.make((tag, node[1], tuple(go(a) for a in node[2])))
            else:  # atoms, false and variables have no types
                result = p
            memo[p] = result
            return result

        return go(prop)

    def show(self, prop: Prop) -> str:
        node = self.nodes[prop]
        tag = node[0]
        if tag == "atom":
            return str(node[1])
        if tag == "false":
            return "⊥"
        if tag == "var":
            return f"#{node[1]}"
        if tag in ("app", "pred", "pvar"):
            return f"{node[1]}({', '.join(self.show(a) for a in node[2])})"
        if tag == "papp":
            types = ", ".join(show_type(ty) for ty in node[3])
            return f"{node[1]}[{types}]({', '.join(self.show(a) for a in node[2])})"
        if tag == "call":
            return f"#{node[1]}({', '.join(self.show(a) for a in node[2])})"
        if tag == "eq":
            return f"({self.show(node[1])} = {self.show(node[2])})"
        if tag in _BINDERS:
            binder = {"forall": "∀", "exists": "∃", "lam": "λ"}[tag]
            return f"({binder}:{show_type(node[1])}. {self.show(node[2])})"
        symbol = {"and": "∧", "or": "∨", "imp": "→"}[tag]
        return f"({self.show(node[1])} {symbol} {self.show(node[2])})"


def decode_term(value: object, table: PropTable, path: str) -> Prop:
    """Decode an L1 individual term (kernel-spec §13.3)."""
    if not isinstance(value, list) or not value or not isinstance(value[0], str):
        _fail(E_FORMAT, path, "a term must be an array starting with a tag")
    tag = value[0]
    if tag == "var" and len(value) == 2 and type(value[1]) is int:
        return table.make(("var", value[1]))
    if tag == "app" and len(value) == 3:
        name = check_decl_name(value[1], f"{path}[1]")
        return table.make(("app", name, _decode_args(value[2], table, f"{path}[2]")))
    if tag in _OUTSIDE_L2_TAGS:  # lambda and variable application are L4 terms
        _fail(E_FRAGMENT, path, f"'{tag}' is outside fragments L1-L2D")
    _fail(E_FORMAT, path, f"malformed term with tag {tag!r} and {len(value)} elements")


def _decode_args(value: object, table: PropTable, path: str) -> tuple[Prop, ...]:
    if not isinstance(value, list):
        _fail(E_FORMAT, path, "arguments must be an array")
    return tuple(decode_term(v, table, f"{path}[{i}]") for i, v in enumerate(value))


def decode_type(value: object, path: str, fragment: str = L4) -> Type:
    """A type of fragment L4 (kernel-spec §19.2); in L5 also a datatype application
    ["ty", D, [τ1, …]] (§21.2)."""
    if value == PROP_TYPE:
        return PROP_TYPE
    if isinstance(value, str):
        return check_sort_name(value, path, L4)
    if isinstance(value, list) and len(value) == 3 and value[0] == "fun":
        return (
            "fun",
            decode_type(value[1], f"{path}[1]", fragment),
            decode_type(value[2], f"{path}[2]", fragment),
        )
    if isinstance(value, list) and value[:1] == ["ty"]:
        if fragment != L5:
            _fail(E_FRAGMENT, path, f"datatype applications are outside fragment {fragment}")
        if len(value) != 3 or not isinstance(value[2], list) or not value[2]:
            _fail(E_FORMAT, path, "a datatype application is ['ty', D, [τ1, …]] with τ1, … given")
        name = check_decl_name(value[1], f"{path}[1]")
        args = tuple(decode_type(a, f"{path}[2][{i}]", fragment) for i, a in enumerate(value[2]))
        return ("ty", name, args)
    _fail(E_FORMAT, path, f"malformed type {value!r}")


def decode_hol(value: object, table: PropTable, path: str, fragment: str = L4) -> Prop:
    """A term of fragment L4 (kernel-spec §19.3). Propositions are terms of type Prop,
    so no position restricts the tags; the type checker decides. L5 adds 'papp'."""
    if not isinstance(value, list) or not value or not isinstance(value[0], str):
        _fail(E_FORMAT, path, "a term must be an array starting with a tag")
    tag, n = value[0], len(value)

    def sub(i: int) -> Prop:
        return decode_hol(value[i], table, f"{path}[{i}]", fragment)

    def args(i: int) -> tuple[Prop, ...]:
        items = value[i]
        if not isinstance(items, list):
            _fail(E_FORMAT, f"{path}[{i}]", "arguments must be an array")
        return tuple(
            decode_hol(v, table, f"{path}[{i}][{k}]", fragment) for k, v in enumerate(items)
        )

    if tag == "var" and n == 2 and type(value[1]) is int:
        return table.make(("var", value[1]))
    if tag == "call" and n == 3 and type(value[1]) is int:
        arguments = args(2)
        if not arguments:
            _fail(E_FORMAT, path, "a 'call' without arguments must be written as 'var'")
        return table.make(("call", value[1], arguments))
    if tag in ("lam", "forall", "exists") and n == 3:
        return table.make((tag, decode_type(value[1], f"{path}[1]", fragment), sub(2)))
    if tag == "papp":
        if fragment != L5:
            _fail(E_FRAGMENT, path, f"'papp' is outside fragment {fragment}")
        if n != 4 or not isinstance(value[2], list) or not value[2]:
            _fail(E_FORMAT, path, "'papp' is ['papp', c, [τ1, …], [t1, …]] with τ1, … given")
        name = check_decl_name(value[1], f"{path}[1]")
        types = tuple(decode_type(ty, f"{path}[2][{i}]", fragment) for i, ty in enumerate(value[2]))
        return table.make(("papp", name, args(3), types))
    if tag in ("app", "pred") and n == 3:
        return table.make((tag, check_decl_name(value[1], f"{path}[1]"), args(2)))
    if tag == "atom" and n == 2:
        return table.make(("atom", check_local_name(value[1], f"{path}[1]")))
    if tag == "pvar" and n == 3:
        name = check_local_name(value[1], f"{path}[1]")
        arguments = args(2)
        if not arguments:
            _fail(E_FORMAT, path, "a 'pvar' without arguments must be written as 'atom'")
        return table.make(("pvar", name, arguments))
    if tag == "false" and n == 1:
        return table.make(("false",))
    if tag in ("and", "or", "imp", "eq") and n == 3:
        return table.make((tag, sub(1), sub(2)))
    _fail(E_FORMAT, path, f"malformed term with tag {tag!r} and {n} elements")


def decode_prop(value: object, table: PropTable, path: str, fragment: str = L0) -> Prop:
    if fragment in HIGHER_ORDER:
        return decode_hol(value, table, path, fragment)
    if not isinstance(value, list) or not value or not isinstance(value[0], str):
        _fail(E_FORMAT, path, "a proposition must be an array starting with a tag")
    tag = value[0]
    if tag == "atom" and len(value) == 2:
        return table.make(("atom", check_local_name(value[1], f"{path}[1]")))
    if tag == "false" and len(value) == 1:
        return table.make(("false",))
    if tag in ("and", "or", "imp") and len(value) == 3:
        left = decode_prop(value[1], table, f"{path}[1]", fragment)
        right = decode_prop(value[2], table, f"{path}[2]", fragment)
        return table.make((tag, left, right))
    if fragment in EQUALITY and tag == "eq" and len(value) == 3:
        left = decode_term(value[1], table, f"{path}[1]")
        return table.make(("eq", left, decode_term(value[2], table, f"{path}[2]")))
    if fragment in FIRST_ORDER:
        if tag == "pvar" and len(value) == 3:
            name = check_local_name(value[1], f"{path}[1]")
            args = _decode_args(value[2], table, f"{path}[2]")
            if not args:
                _fail(E_FORMAT, path, "a 'pvar' without arguments must be written as 'atom'")
            return table.make(("pvar", name, args))
        if tag == "pred" and len(value) == 3:
            name = check_decl_name(value[1], f"{path}[1]")
            return table.make(("pred", name, _decode_args(value[2], table, f"{path}[2]")))
        if tag in ("forall", "exists") and len(value) == 3:
            sort = check_sort_name(value[1], f"{path}[1]", fragment)
            return table.make((tag, sort, decode_prop(value[2], table, f"{path}[2]", fragment)))
    if tag in _OUTSIDE_TAGS[fragment]:
        _fail(E_FRAGMENT, path, f"'{tag}' is outside fragment {fragment}")
    _fail(E_FORMAT, path, f"malformed proposition with tag {tag!r} and {len(value)} elements")


# --- derivation trees (kernel-spec §5, §13.5) ---------------------------------

# Decoded derivation node: (rule, path, *fields). Fields keep the visiting
# order of kernel-spec §8.4 and §13.8.
Node = tuple[Any, ...]

# Field kinds: D = derivation, P = proposition, H = local (hypothesis) name,
# N = declaration name, X = hash, S = substitution, T = term, Y = sort name.
_RULE_FIELDS: dict[str, tuple[tuple[str, str], ...]] = {
    "hyp": (("name", "H"),),
    "and_i": (("left", "D"), ("right", "D")),
    "and_e1": (("of", "D"),),
    "and_e2": (("of", "D"),),
    "or_i1": (("of", "D"), ("right", "P")),
    "or_i2": (("left", "P"), ("of", "D")),
    "or_e": (("of", "D"), ("left_name", "H"), ("left", "D"), ("right_name", "H"), ("right", "D")),
    "imp_i": (("name", "H"), ("hyp", "P"), ("body", "D")),
    "imp_e": (("fn", "D"), ("arg", "D")),
    "false_e": (("of", "D"), ("goal", "P")),
    "thm": (("name", "N"), ("hash", "X"), ("subst", "S")),
    "ax": (("name", "N"), ("hash", "X"), ("subst", "S")),
}
_L1_RULE_FIELDS: dict[str, tuple[tuple[str, str], ...]] = {
    "all_i": (("sort", "Y"), ("body", "D")),
    "all_e": (("of", "D"), ("term", "T")),
    "ex_i": (("prop", "P"), ("witness", "T"), ("of", "D")),
    "ex_e": (("of", "D"), ("name", "H"), ("body", "D")),
}
_L2_RULE_FIELDS: dict[str, tuple[tuple[str, str], ...]] = {
    "eq_refl": (("term", "T"),),
    "eq_e": (("eq", "D"), ("motive", "P"), ("of", "D")),
}
_L2D_RULE_FIELDS: dict[str, tuple[tuple[str, str], ...]] = {
    "def": (("name", "N"), ("hash", "X")),
}
# Reference nodes of fragment L4T (kernel-spec §20.3); L = an array of types.
_L4T_RULE_FIELDS: dict[str, tuple[tuple[str, str], ...]] = {
    "typedef_pred": (("name", "N"), ("hash", "X")),
    "typedef_inj": (("name", "N"), ("hash", "X")),
    "typedef_lift": (("name", "N"), ("hash", "X"), ("args", "L")),
    "spec": (("name", "N"), ("hash", "X")),
}
# Reference nodes of fragment L5 (kernel-spec §21.4); I = an integer, J = two integers.
_L5_RULE_FIELDS: dict[str, tuple[tuple[str, str], ...]] = {
    "ind_inj": (("name", "N"), ("hash", "X"), ("ctor", "I"), ("types", "L")),
    "ind_distinct": (("name", "N"), ("hash", "X"), ("ctors", "J"), ("types", "L")),
    "ind_induct": (("name", "N"), ("hash", "X"), ("types", "L")),
    "ind_rec": (("name", "N"), ("hash", "X"), ("ctor", "I"), ("types", "L")),
    "nat_rec": (("ctor", "I"), ("types", "L")),
}


def decode_derivation(value: object, table: PropTable, path: str, fragment: str = L0) -> Node:
    if not isinstance(value, dict) or not isinstance(value.get("rule"), str):
        _fail(E_FORMAT, path, "a derivation node must be an object with a 'rule' string")
    rule = value["rule"]
    fields_spec = _RULE_FIELDS.get(rule)
    if fields_spec is None and rule in _L1_RULE_FIELDS:
        if fragment not in FIRST_ORDER:
            _fail(E_FRAGMENT, path, f"rule {rule!r} is outside fragment {fragment}")
        fields_spec = _L1_RULE_FIELDS[rule]
    if fields_spec is None and rule in _L2_RULE_FIELDS:
        if fragment not in EQUALITY:
            _fail(E_FRAGMENT, path, f"rule {rule!r} is outside fragment {fragment}")
        fields_spec = _L2_RULE_FIELDS[rule]
    if fields_spec is None and rule in _L2D_RULE_FIELDS:
        if fragment not in DEFINITIONS:
            _fail(E_FRAGMENT, path, f"rule {rule!r} is outside fragment {fragment}")
        fields_spec = _L2D_RULE_FIELDS[rule]
    if fields_spec is None and rule in _L4T_RULE_FIELDS:
        if fragment not in TYPE_DEFINITIONS:
            _fail(E_FRAGMENT, path, f"rule {rule!r} is outside fragment {fragment}")
        fields_spec = _L4T_RULE_FIELDS[rule]
    if fields_spec is None and rule in _L5_RULE_FIELDS:
        if fragment != L5:
            _fail(E_FRAGMENT, path, f"rule {rule!r} is outside fragment {fragment}")
        fields_spec = _L5_RULE_FIELDS[rule]
    if fields_spec is None:
        _fail(E_FORMAT, path, f"unknown rule {rule!r}")
    keys = {"rule", *(key for key, _ in fields_spec)}
    has_sorts = rule in ("thm", "ax") and isinstance(value, dict) and "sorts" in value
    if has_sorts and fragment not in SORT_PARAMS:
        _fail(E_FRAGMENT, f"{path}.sorts", f"sort arguments are outside fragment {fragment}")
    has_def_types = rule == "def" and isinstance(value, dict) and "types" in value
    if has_def_types and fragment != L5:
        _fail(
            E_FRAGMENT, f"{path}.types", f"type arguments on 'def' are outside fragment {fragment}"
        )
    optional = ({"sorts"} if has_sorts else set()) | ({"types"} if has_def_types else set())
    check_keys(value, keys | optional, path)

    fields: list[Any] = []
    for key, kind in fields_spec:
        item = value[key]
        sub = f"{path}.{key}"
        if kind == "D":
            fields.append(decode_derivation(item, table, sub, fragment))
        elif kind == "P":
            fields.append(decode_prop(item, table, sub, fragment))
        elif kind == "H":
            fields.append(check_local_name(item, sub))
        elif kind == "N":
            fields.append(check_decl_name(item, sub))
        elif kind == "Y":
            fields.append(
                decode_type(item, sub, fragment)
                if fragment in HIGHER_ORDER
                else check_sort_name(item, sub, fragment)
            )
        elif kind == "X":
            fields.append(check_hash(item, sub))
        elif kind == "T":
            fields.append(
                decode_hol(item, table, sub, fragment)
                if fragment in HIGHER_ORDER
                else decode_term(item, table, sub)
            )
        elif kind == "L":
            if not isinstance(item, list):
                _fail(E_FORMAT, sub, "expected an array of types")
            fields.append(
                tuple(decode_type(t, f"{sub}[{i}]", fragment) for i, t in enumerate(item))
            )
        elif kind == "I":
            if type(item) is not int or item < 0:
                _fail(E_FORMAT, sub, "expected a non-negative integer")
            fields.append(item)
        elif kind == "J":
            if (
                not isinstance(item, list)
                or len(item) != 2
                or any(type(i) is not int or i < 0 for i in item)
                or item[0] >= item[1]
            ):
                _fail(E_FORMAT, sub, "expected two increasing non-negative integers")
            fields.append((item[0], item[1]))
        else:  # "S"
            fields.append(decode_subst(item, table, sub, fragment))
    if rule in ("thm", "ax"):
        sorts = _decode_sort_args(value["sorts"], f"{path}.sorts", fragment) if has_sorts else {}
        fields.append(sorts)
    if rule == "def":
        if has_def_types:
            raw_types = value["types"]
            if not isinstance(raw_types, list) or not raw_types:
                _fail(E_FORMAT, f"{path}.types", "types must be a non-empty array of types")
            def_types = tuple(
                decode_type(t, f"{path}.types[{i}]", fragment) for i, t in enumerate(raw_types)
            )
        else:
            def_types = ()
        fields.append(def_types)
    return (rule, path, *fields)


def check_sort_name(name: object, path: str, fragment: str) -> str:
    """A sort position: a declared sort, or in L2S, L2D and L4 also a sort parameter
    (kernel-spec §16)."""
    if isinstance(name, list) and name[:1] == ["fun"]:
        _fail(E_FRAGMENT, path, f"function types are outside fragment {fragment}")
    if isinstance(name, list) and name[:1] == ["ty"]:
        _fail(E_FRAGMENT, path, f"datatype applications are outside fragment {fragment}")
    if fragment in SORT_PARAMS and _is_identifier(name):
        return check_local_name(name, path)
    return check_decl_name(name, path)


def _decode_sort_args(value: object, path: str, fragment: str) -> dict[str, Type]:
    """The `sorts` of a thm/ax node: sort parameter -> sort (kernel-spec §16.3), or in
    L4 any type (§19.4)."""
    if not isinstance(value, dict) or not value:
        _fail(E_FORMAT, path, "sorts must be a non-empty object")
    return {
        check_local_name(key, f"{path}.{key}"): (
            decode_type(value[key], f"{path}.{key}", fragment)
            if fragment in HIGHER_ORDER
            else check_sort_name(value[key], f"{path}.{key}", L2S)
        )
        for key in sorted(value)
    }


def _decode_sort_params(value: object, path: str, fragment: str) -> tuple[str, ...]:
    """The `sort_params` of an axiom or theorem (kernel-spec §16.2, §19.2)."""
    if not isinstance(value, list) or not value:
        _fail(E_FORMAT, path, "sort_params must be a non-empty array")
    names = tuple(check_local_name(v, f"{path}[{i}]") for i, v in enumerate(value))
    if fragment in HIGHER_ORDER and PROP_TYPE in names:
        _fail(E_NAME, path, f"{PROP_TYPE!r} is the type Prop in fragment L4, not a parameter")
    if len(set(names)) != len(names):
        _fail(E_FORMAT, path, "sort_params must not repeat a name")
    return names


def decode_subst(
    value: object, table: PropTable, path: str, fragment: str = L0
) -> dict[str, SubstValue]:
    """Decode a substitution. Array values are propositions for atoms; in L1, objects
    with exactly `params` and `body` are predicate abstractions (kernel-spec §13.5)."""
    if not isinstance(value, dict):
        _fail(E_FORMAT, path, "a substitution must be an object")
    result: dict[str, SubstValue] = {}
    for key in sorted(value):
        name = check_local_name(key, f"{path}.{key}")
        item = value[key]
        sub = f"{path}.{key}"
        if isinstance(item, dict):
            if fragment not in FIRST_ORDER:
                _fail(E_FRAGMENT, sub, f"predicate substitution is outside fragment {fragment}")
            check_keys(item, {"params", "body"}, sub)
            params = item["params"]
            if not isinstance(params, list) or not params:
                _fail(E_FORMAT, f"{sub}.params", "params must be a non-empty array of sorts")
            sorts = tuple(
                decode_type(s, f"{sub}.params[{i}]", fragment)
                if fragment in HIGHER_ORDER
                else check_sort_name(s, f"{sub}.params[{i}]", fragment)
                for i, s in enumerate(params)
            )
            result[name] = (sorts, decode_prop(item["body"], table, f"{sub}.body", fragment))
        else:
            result[name] = ((), decode_prop(item, table, sub, fragment))
    return result


# --- bundle structure (kernel-spec §6, §13.4) ---------------------------------

_BUNDLE_KEYS = {
    "format",
    "format_version",
    "spec_version",
    "fragment",
    "kernel_version",
    "theory",
    "declarations",
    "bundle_hash",
}
_DECL_KEYS: dict[str, set[str]] = {
    "axiom": {"kind", "name", "statement", "hash"},
    "theorem": {"kind", "name", "statement", "proof", "hash", "axioms"},
    "sort": {"kind", "name", "hash"},
    "const": {"kind", "name", "args", "result", "hash"},
    "definition": {"kind", "name", "args", "result", "statement", "hash"},
    "typedef": {"kind", "name", "over", "pred", "hash"},
    "spec": {"kind", "name", "args", "result", "exists", "exists_hash", "hash"},
    "inductive": {"kind", "name", "params", "constructors", "hash"},
}
_L1_KINDS = frozenset({"sort", "const"})
_L4T_KINDS = frozenset({"typedef", "spec"})


@dataclass(frozen=True)
class Declaration:
    """A structurally valid declaration (kernel-spec §6.1, §13.4)."""

    index: int
    kind: str
    name: str
    statement: Prop | None  # axioms, theorems and definitions
    proof: Node | None  # theorems
    recorded_hash: str
    computed_hash: str
    recorded_axioms: tuple[str, ...]
    path: str
    args: tuple[str, ...] = ()  # const, definition and spec argument sorts
    result: str = ""  # const, definition and spec result sort, or PROP_RESULT
    sort_params: tuple[str, ...] = ()  # axioms and theorems of fragments L2S, L2D and L4
    over: Type = None  # typedef: the underlying type (kernel-spec §20.2)
    pred: Prop | None = None  # typedef: the predicate
    exists: str = ""  # spec: the existence theorem and its hash
    exists_hash: str = ""
    # L5 (kernel-spec §21.3): type parameters of an inductive datatype or a definition,
    # and the constructors (name, argument types) of a datatype
    type_params: tuple[str, ...] = ()
    constructors: tuple[tuple[str, tuple[Type, ...]], ...] = ()


def check_bundle_header(bundle: object, limits: Limits) -> dict[str, Any]:
    """Stage 2: bundle keys, version fields and bundle hash."""
    obj = check_keys(bundle, _BUNDLE_KEYS, "$")
    if obj["format"] != FORMAT:
        _fail(E_VERSION, "$.format", f"unsupported format {obj['format']!r}")
    if type(obj["format_version"]) is not int:
        _fail(E_FORMAT, "$.format_version", "format_version must be an integer")
    if obj["format_version"] != FORMAT_VERSION:
        _fail(E_VERSION, "$.format_version", f"unsupported version {obj['format_version']}")
    if obj["fragment"] not in FRAGMENTS:
        _fail(E_VERSION, "$.fragment", f"unsupported fragment {obj['fragment']!r}")
    check_str(obj["spec_version"], "$.spec_version")
    check_str(obj["kernel_version"], "$.kernel_version")
    check_decl_name(obj["theory"], "$.theory", min_segments=1)
    if not isinstance(obj["declarations"], list):
        _fail(E_FORMAT, "$.declarations", "declarations must be an array")
    if len(obj["declarations"]) > limits.max_declarations:
        _fail(E_LIMIT, "$.declarations", f"more than {limits.max_declarations} declarations")
    check_hash(obj["bundle_hash"], "$.bundle_hash")
    return obj


def decode_declaration(
    value: object, index: int, table: PropTable, fragment: str = L0
) -> Declaration:
    """Stage 3: structure, names and encodings of one declaration."""
    path = f"$.declarations[{index}]"
    if not isinstance(value, dict):
        _fail(E_FORMAT, path, "a declaration must be an object")
    kind = value.get("kind")
    if not isinstance(kind, str) or kind not in _DECL_KEYS:
        _fail(E_FORMAT, f"{path}.kind", f"unknown declaration kind {kind!r}")
    if kind in _L1_KINDS and fragment not in FIRST_ORDER:
        _fail(E_FRAGMENT, f"{path}.kind", f"'{kind}' declarations are outside fragment {fragment}")
    if kind == "definition" and fragment not in DEFINITIONS:
        _fail(E_FRAGMENT, f"{path}.kind", f"'{kind}' declarations are outside fragment {fragment}")
    if kind in _L4T_KINDS and fragment not in TYPE_DEFINITIONS:
        _fail(E_FRAGMENT, f"{path}.kind", f"'{kind}' declarations are outside fragment {fragment}")
    if kind == "inductive" and fragment != L5:
        _fail(E_FRAGMENT, f"{path}.kind", f"'{kind}' declarations are outside fragment {fragment}")
    has_params = kind in ("axiom", "theorem") and "sort_params" in value
    if has_params and fragment not in SORT_PARAMS:
        _fail(E_FRAGMENT, f"{path}.sort_params", f"sort parameters are outside fragment {fragment}")
    has_type_params = kind == "definition" and "type_params" in value
    if has_type_params and fragment != L5:
        _fail(E_FRAGMENT, f"{path}.type_params", f"type parameters are outside fragment {fragment}")
    optional = ({"sort_params"} if has_params else set()) | (
        {"type_params"} if has_type_params else set()
    )
    check_keys(value, _DECL_KEYS[kind] | optional, path)

    name = check_decl_name(value["name"], f"{path}.name")
    sort_params = (
        _decode_sort_params(value["sort_params"], f"{path}.sort_params", fragment)
        if has_params
        else ()
    )
    statement = None
    proof = None
    axioms: tuple[str, ...] = ()
    args: tuple[str, ...] = ()
    result = ""
    if kind in ("axiom", "theorem", "definition"):
        statement = decode_prop(value["statement"], table, f"{path}.statement", fragment)
    if kind == "theorem":
        proof = decode_derivation(value["proof"], table, f"{path}.proof", fragment)
        axioms = _decode_axiom_list(value["axioms"], f"{path}.axioms")
    over: Type = None
    pred = None
    exists = exists_hash = ""
    if kind == "typedef":
        over = decode_type(value["over"], f"{path}.over", fragment)
        pred = decode_hol(value["pred"], table, f"{path}.pred", fragment)
    if kind == "spec":
        exists = check_decl_name(value["exists"], f"{path}.exists")
        exists_hash = check_hash(value["exists_hash"], f"{path}.exists_hash")
    type_params: tuple[str, ...] = ()
    constructors: tuple[tuple[str, tuple[Type, ...]], ...] = ()
    if kind == "definition" and fragment == L5:  # any types (kernel-spec §21.3)
        if not isinstance(value["args"], list):
            _fail(E_FORMAT, f"{path}.args", "args must be an array of types")
        args = tuple(
            decode_type(s, f"{path}.args[{i}]", fragment) for i, s in enumerate(value["args"])
        )
        result = decode_type(value["result"], f"{path}.result", fragment)
        if has_type_params:
            type_params = _decode_type_params(value["type_params"], f"{path}.type_params", True)
    elif kind in ("const", "definition", "spec"):
        if not isinstance(value["args"], list):
            _fail(E_FORMAT, f"{path}.args", "args must be an array of sort names")
        args = tuple(check_decl_name(s, f"{path}.args[{i}]") for i, s in enumerate(value["args"]))
        result = value["result"]
        if result != PROP_RESULT:
            result = check_decl_name(result, f"{path}.result")
    if kind == "inductive":
        type_params = _decode_type_params(value["params"], f"{path}.params", False)
        constructors = _decode_constructors(value["constructors"], f"{path}.constructors")
    recorded = check_hash(value["hash"], f"{path}.hash")
    return Declaration(
        index=index,
        kind=kind,
        name=name,
        statement=statement,
        proof=proof,
        recorded_hash=recorded,
        computed_hash=declaration_hash(value),
        recorded_axioms=axioms,
        path=path,
        args=args,
        result=result,
        sort_params=sort_params,
        over=over,
        pred=pred,
        exists=exists,
        exists_hash=exists_hash,
        type_params=type_params,
        constructors=constructors,
    )


def _decode_type_params(value: object, path: str, nonempty: bool) -> tuple[str, ...]:
    """The `params` of an inductive datatype or the `type_params` of a definition (§21.3)."""
    if not isinstance(value, list) or (nonempty and not value):
        _fail(
            E_FORMAT,
            path,
            "type parameters must be a" + (" non-empty" if nonempty else "n") + " array",
        )
    names = tuple(check_local_name(v, f"{path}[{i}]") for i, v in enumerate(value))
    if PROP_TYPE in names:
        _fail(E_NAME, path, f"{PROP_TYPE!r} is the type Prop, not a parameter")
    if len(set(names)) != len(names):
        _fail(E_FORMAT, path, "type parameters must not repeat a name")
    return names


def _decode_constructors(value: object, path: str) -> tuple[tuple[str, tuple[Type, ...]], ...]:
    if not isinstance(value, list):
        _fail(E_FORMAT, path, "constructors must be an array")
    result = []
    for i, item in enumerate(value):
        sub = f"{path}[{i}]"
        obj = check_keys(item, {"name", "args"}, sub)
        name = check_decl_name(obj["name"], f"{sub}.name")
        if not isinstance(obj["args"], list):
            _fail(E_FORMAT, f"{sub}.args", "args must be an array of types")
        args = tuple(decode_type(a, f"{sub}.args[{k}]", L5) for k, a in enumerate(obj["args"]))
        result.append((name, args))
    return tuple(result)


def _decode_axiom_list(value: object, path: str) -> tuple[str, ...]:
    if not isinstance(value, list):
        _fail(E_FORMAT, path, "axioms must be an array")
    names = tuple(check_decl_name(v, f"{path}[{i}]") for i, v in enumerate(value))
    if list(names) != sorted(set(names)):
        _fail(E_FORMAT, path, "axioms must be sorted and without duplicates")
    return names
