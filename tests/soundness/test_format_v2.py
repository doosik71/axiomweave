"""Certificate format 2: structure sharing and gzip (kernel-spec §22).

A v2 file means the v1 bundle it expands to: the same verdicts and the same declaration
and bundle hashes. Each rejection case of §22.8 is checked here, including bundles whose
expansion would be exponentially large (a DAG bomb) and gzip bombs."""

import copy
import gzip
import json
from pathlib import Path
from typing import Any

from axiomweave import EXTENSIONAL_AXIOMS, STANDARD_AXIOMS
from axiomweave.kernel import DEFAULT_LIMITS, Limits, check_bundle, load_bundle
from axiomweave.kernel.certificate import bundle_hash
from axiomweave.kernel.errors import E_FORMAT, E_HASH_MISMATCH, E_LIMIT, E_VERSION
from axiomweave.language.sharing import compress, share
from tests.helpers import P, Q, and_, and_e1, and_i, bundle, hyp, imp, imp_i, theorem

JSON = Any
# (P ∧ Q) → (P ∧ Q) → P: the conjunction occurs four times
PQ = and_(P, Q)
STATEMENT = imp(PQ, imp(PQ, P))
PROOF = imp_i("h", PQ, imp_i("k", PQ, and_e1(and_i(and_e1(hyp("h")), and_e1(hyp("k"))))))


def v1() -> JSON:
    return bundle(theorem("demo.v2.t", STATEMENT, PROOF), theory="demo.v2")


def v2_by_hand() -> JSON:
    """v1() with the conjunction shared by hand."""
    b = copy.deepcopy(v1())
    ref = {"#": 0}
    decl = b["declarations"][0]
    decl["statement"] = imp(ref, imp(ref, P))
    decl["proof"]["hyp"] = ref
    decl["proof"]["body"]["hyp"] = ref
    b["format_version"] = 2
    b["shared"] = [PQ]
    return b


def encode(value: JSON) -> bytes:
    return json.dumps(value, separators=(",", ":")).encode("ascii")


def verdict(data: bytes, limits: Limits = DEFAULT_LIMITS) -> Any:
    return check_bundle(data, STANDARD_AXIOMS, limits)


def bundle_code(data: bytes, limits: Limits = DEFAULT_LIMITS) -> str:
    report = verdict(data, limits)
    assert not report.bundle_ok, "the bundle was accepted"
    return str(report.bundle_error.code)


# --- the same meaning, the same hashes ---------------------------------------------------


def test_a_v2_bundle_means_its_expansion() -> None:
    plain, shared = v1(), v2_by_hand()
    assert load_bundle(encode(shared)) == plain
    for data in (encode(plain), encode(shared), compress(encode(shared))):
        report = verdict(data)
        assert report.ok
        assert [(r.name, r.status, r.axioms) for r in report.results] == [
            ("demo.v2.t", "VERIFIED", ())
        ]
    assert shared["bundle_hash"] == plain["bundle_hash"] == bundle_hash(plain)


def test_share_keeps_hashes_and_verdicts(tmp_path: Path) -> None:
    """Exports of a library theory in format 1, 2 and 2 with gzip expand alike."""
    from axiomweave.lib.hol.set import set_theory

    assert set_theory.check(allowed_axioms=EXTENSIONAL_AXIOMS).ok
    files = [
        set_theory.export(tmp_path / "s1.axwp", format_version=1),
        set_theory.export(tmp_path / "s2.axwp"),
        set_theory.export(tmp_path / "s2.axwp.gz"),
    ]
    data = [f.read_bytes() for f in files]
    assert json.loads(data[1])["format_version"] == 2 and json.loads(data[1])["shared"]
    assert data[2][:2] == b"\x1f\x8b"
    assert len(data[2]) < len(data[1]) < len(data[0])
    expanded = [load_bundle(d) for d in data]
    assert expanded[0] == expanded[1] == expanded[2] == json.loads(data[0])
    reports = [check_bundle(d, EXTENSIONAL_AXIOMS) for d in data]
    assert all(r.ok for r in reports)
    assert len({tuple((x.name, x.status, x.axioms) for x in r.results) for r in reports}) == 1
    # sharing is deterministic: the same bundle gives the same bytes
    again = set_theory.export(tmp_path / "again.axwp.gz").read_bytes()
    assert again == data[2]


def test_share_writes_each_entry_after_what_it_references() -> None:
    shared = share(v1() | {"declarations": [theorem("demo.v2.t", STATEMENT, PROOF)] * 1})
    for j, entry in enumerate(shared["shared"]):
        for ref in _refs(entry):
            assert ref < j
    assert load_bundle(encode(shared)) == v1()


def _refs(value: JSON) -> list[int]:
    if isinstance(value, dict) and "#" in value:
        return [value["#"]]
    if isinstance(value, dict):
        return [r for v in value.values() for r in _refs(v)]
    if isinstance(value, list):
        return [r for v in value for r in _refs(v)]
    return []


# --- rejected (kernel-spec §22.8) --------------------------------------------------------


def test_unsupported_version() -> None:
    b = v2_by_hand()
    b["format_version"] = 3
    assert bundle_code(encode(b)) == E_VERSION


def test_malformed_sharing() -> None:
    def variant(change: Any) -> bytes:
        b = v2_by_hand()
        change(b)
        return encode(b)

    cases = [
        lambda b: b.update(format_version=1),  # shared in a v1 bundle
        lambda b: b.update(shared=[["false"], 7]),  # a scalar shared entry
        lambda b: b.update(shared=[{"#": 0}]),  # an entry that is a reference
        lambda b: b.update(shared=[PQ, and_({"#": 1}, P)]),  # a forward reference
        lambda b: b["declarations"][0].update(statement=imp({"#": 5}, P)),  # out of range
        lambda b: b["declarations"][0].update(statement=imp({"#": 0, "x": 1}, P)),
        lambda b: b["declarations"][0].update(statement=imp({"#": "0"}, P)),
        lambda b: b.update(declarations=[{"#": 0}]),  # a declaration as a reference
        lambda b: b["declarations"][0].update(hash={"#": 0}),
        lambda b: b.update(theory={"#": 0}),  # a bundle key as a reference
        lambda b: b.pop("shared"),  # a format 2 bundle without shared entries
        lambda b: (b.pop("shared"), b.update(declarations=v1()["declarations"])),  # no refs
        lambda b: b.update(shared={}),  # shared entries not in an array
    ]
    for i, change in enumerate(cases):
        assert bundle_code(variant(change)) == E_FORMAT, i


def test_tampered_shared_entry_is_a_hash_mismatch() -> None:
    b = v2_by_hand()
    b["shared"] = [and_(Q, P)]  # same shape, different meaning
    assert bundle_code(encode(b)) == E_HASH_MISMATCH


def test_dag_bomb() -> None:
    """Each entry doubles the previous one: 2^60 nodes from 60 entries."""
    b = v2_by_hand()
    b["shared"] = [PQ] + [["and", {"#": i}, {"#": i}] for i in range(60)]
    b["declarations"][0]["statement"] = imp({"#": 60}, P)
    assert bundle_code(encode(b)) == E_LIMIT


def test_expanded_limits() -> None:
    shared = encode(v2_by_hand())
    assert bundle_code(shared, Limits(max_shared=0)) == E_LIMIT
    assert bundle_code(shared, Limits(max_expanded_nodes=5)) == E_LIMIT
    assert bundle_code(shared, Limits(max_expanded_bytes=40)) == E_LIMIT
    deep = v2_by_hand()  # a chain of references deeper than the depth limit
    deep["shared"] = [PQ] + [["and", {"#": i}, P] for i in range(600)]
    deep["declarations"][0]["statement"] = imp({"#": 600}, P)
    assert bundle_code(encode(deep)) == E_LIMIT


def test_gzip() -> None:
    data = encode(v2_by_hand())
    assert verdict(gzip.compress(data)).ok
    assert bundle_code(gzip.compress(data)[:-5]) == E_FORMAT  # truncated
    assert bundle_code(b"\x1f\x8b" + b"not gzip at all") == E_FORMAT
    assert bundle_code(gzip.compress(data) + gzip.compress(data)) == E_FORMAT  # two members
    bomb = gzip.compress(b" " * (DEFAULT_LIMITS.max_bytes + 1))
    assert len(bomb) < 1_000_000
    assert bundle_code(bomb) == E_LIMIT
    # only one byte more than the limit is decompressed
    small = Limits(max_bytes=len(data) - 1)
    assert bundle_code(gzip.compress(data), small) == E_LIMIT
