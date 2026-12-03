"""Boundary cases audited while building the independent checker (M15c)."""

from axiomweave.kernel import STANDARD_AXIOMS, check_bundle, declaration_hash
from tests.helpers import FALSE, bundle, encode, eq, theorem, var


def test_first_order_constant_cannot_take_propositions() -> None:
    decl = {"kind": "const", "name": "demo.boundary.c", "args": ["prop"], "result": "prop"}
    decl["hash"] = declaration_hash(decl)
    assert not check_bundle(encode(bundle(decl, fragment="L4")), STANDARD_AXIOMS).ok


def test_l4_cannot_define_a_proposition_constant() -> None:
    decl = {
        "kind": "definition",
        "name": "demo.boundary.p",
        "args": [],
        "result": "prop",
        "statement": eq(["pred", "demo.boundary.p", []], FALSE),
    }
    decl["hash"] = declaration_hash(decl)
    report = check_bundle(encode(bundle(decl, fragment="L4")), STANDARD_AXIOMS)
    assert report.bundle_ok and not report.ok


def test_arbitrary_precision_index_reaches_type_checking() -> None:
    decl = theorem("demo.boundary.huge", eq(FALSE, FALSE), {"rule": "eq_refl", "term": var(2**80)})
    report = check_bundle(encode(bundle(decl, fragment="L4")), STANDARD_AXIOMS)
    assert report.bundle_ok and report.results[0].status == "REJECTED"


def test_prop_is_a_legacy_l2s_sort_parameter() -> None:
    decl = theorem(
        "demo.boundary.legacy",
        ["forall", "prop", eq(var(0), var(0))],
        {"rule": "all_i", "sort": "prop", "body": {"rule": "eq_refl", "term": var(0)}},
    )
    decl["sort_params"] = ["prop"]
    decl["hash"] = declaration_hash(decl)
    assert check_bundle(encode(bundle(decl, fragment="L2S")), STANDARD_AXIOMS).ok
