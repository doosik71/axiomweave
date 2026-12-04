"""M18: set families, equivalence relations, finite-index bigop and Binomial Theorem."""

import copy
import json
from pathlib import Path

import pytest

from axiomweave import EXTENSIONAL_AXIOMS, STANDARD_AXIOMS, Eq, Prop, Theory
from axiomweave.kernel import check_bundle, load_bundle
from axiomweave.kernel.certificate import bundle_hash, declaration_hash
from axiomweave.language.proof import ProofContext
from axiomweave.lib.algebra import binomial as BN
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.data import fin_bigop as FB
from axiomweave.lib.data import finset as FS
from axiomweave.lib.data import list as L


@pytest.fixture(scope="module")
def binomial_checked():  # type: ignore[no-untyped-def]
    report = BN.binomial.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    return report


@pytest.fixture(scope="module")
def binomial_certificate(binomial_checked, tmp_path_factory):  # type: ignore[no-untyped-def]
    target = tmp_path_factory.mktemp("m18") / "binomial.axwp"
    return BN.binomial.export(target).read_bytes()


def test_hol_relation_verified(binomial_checked) -> None:  # type: ignore[no-untyped-def]
    own = {r.name: r for r in binomial_checked.results if r.name.startswith("hol.relation.")}
    assert len(own) == 27
    for name in (
        "hol.relation.diff_eq_inter_compl",
        "hol.relation.subset_sUnion",
        "hol.relation.sInter_subset",
        "hol.relation.subset_iUnion",
        "hol.relation.iInter_subset",
        "hol.relation.image_union",
        "hol.relation.image_comp",
        "hol.relation.image_iUnion",
        "hol.relation.preimage_union",
        "hol.relation.preimage_compl",
        "hol.relation.preimage_diff",
        "hol.relation.preimage_comp",
        "hol.relation.preimage_iUnion",
        "hol.relation.preimage_iInter",
        "hol.relation.equiv_class_eq_iff",
        "hol.relation.equiv_class_disjoint_or_eq",
    ):
        assert own[name].status.name == "VERIFIED", name
    assert all(r.status.name == "VERIFIED" for r in own.values())
    assert set().union(*(r.axioms or set() for r in own.values())) <= set(EXTENSIONAL_AXIOMS)


def test_data_fin_bigop_verified(binomial_checked) -> None:  # type: ignore[no-untyped-def]
    own = {r.name: r for r in binomial_checked.results if r.name.startswith("data.fin_bigop.")}
    assert len(own) == 22
    for name in (
        "data.fin_bigop.bigop_nodup_equiv",
        "data.fin_bigop.finset_bigop_unique",
        "data.fin_bigop.bigop_disjoint_union",
        "data.fin_bigop.bigop_split_filter",
        "data.fin_bigop.bigop_reindex_bij",
        "data.fin_bigop.card_prod",
        "data.fin_bigop.bigop_product",
        "data.fin_bigop.bigop_swap",
        "data.fin_bigop.length_range",
        "data.fin_bigop.mem_range_iff",
        "data.fin_bigop.nodup_range",
        "data.fin_bigop.bigop_range_succ",
        "data.fin_bigop.bigop_range_succ_shift",
    ):
        assert own[name].status.name == "VERIFIED", name
    assert all(r.status.name == "VERIFIED" for r in own.values())
    assert set().union(*(r.axioms or set() for r in own.values())) <= set(EXTENSIONAL_AXIOMS)


def test_alg_binomial_verified(binomial_checked) -> None:  # type: ignore[no-untyped-def]
    own = {r.name: r for r in binomial_checked.results if r.name.startswith("alg.binomial.")}
    assert len(own) == 17
    for name in (
        "alg.binomial.choose_zero_zero",
        "alg.binomial.choose_zero_succ",
        "alg.binomial.choose_succ_zero",
        "alg.binomial.choose_succ_succ",
        "alg.binomial.choose_self",
        "alg.binomial.choose_eq_zero_of_lt",
        "alg.binomial.binomial_theorem",
    ):
        assert own[name].status.name == "VERIFIED", name
    assert all(r.status.name == "VERIFIED" for r in own.values())
    assert set().union(*(r.axioms or set() for r in own.values())) <= set(EXTENSIONAL_AXIOMS)


def test_v2_serialization_round_trip(binomial_certificate, tmp_path: Path) -> None:  # type: ignore[no-untyped-def]
    original = load_bundle(binomial_certificate)
    for version, zipped in ((1, False), (2, True)):
        path = BN.binomial.export(
            tmp_path / f"m18_v{version}.axwp", format_version=version, compress=zipped
        )
        data = path.read_bytes()
        assert load_bundle(data) == original
        assert check_bundle(data, EXTENSIONAL_AXIOMS).ok


def test_concrete_number_systems_share_binomial_api() -> None:
    import importlib.util

    spec = importlib.util.spec_from_file_location(
        "examples_binomial", Path("examples/algebra/binomial.py")
    )
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    report = mod.thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    own = {r.name: r for r in report.results if r.name.startswith("examples.binomial.")}
    for name in (
        "examples.binomial.binomial_nat",
        "examples.binomial.binomial_int",
        "examples.binomial.binomial_real",
    ):
        assert own[name].status.name == "VERIFIED", name


# --- rejection boundaries ---------------------------------------------------------------


def test_policy_rejects_without_extensional_axioms(binomial_certificate) -> None:  # type: ignore[no-untyped-def]
    report = check_bundle(binomial_certificate, STANDARD_AXIOMS)
    assert not report.ok
    assert not report.bundle_ok
    assert report.bundle_error is not None
    assert report.bundle_error.code == "E_AXIOM_NOT_ALLOWED"


def test_mutated_pascal_proof_rejected(binomial_certificate) -> None:  # type: ignore[no-untyped-def]
    bundle = copy.deepcopy(load_bundle(binomial_certificate))
    decls = {d["name"]: d for d in bundle["declarations"]}
    pascal = decls["alg.binomial.choose_succ_succ"]
    pascal["proof"] = copy.deepcopy(decls["alg.binomial.choose_self"]["proof"])
    pascal["hash"] = declaration_hash(pascal)
    bundle["bundle_hash"] = bundle_hash(bundle)
    report = check_bundle(json.dumps(bundle).encode(), EXTENSIONAL_AXIOMS)
    assert report.bundle_ok
    assert not report.ok
    assert (
        next(r for r in report.results if r.name == "alg.binomial.choose_succ_succ").status
        == "REJECTED"
    )


def test_duplicate_list_rejected_by_nodup() -> None:
    bad = Theory("test.bad_nodup", imports=[FB.fin_bigop_thy])
    dup = L.cons[N.Nat](N.zero, L.cons[N.Nat](N.zero, L.nil[N.Nat]()))

    @bad.theorem
    def false_nodup() -> Prop:
        return FS.nodup[N.Nat](dup)

    @bad.proof(false_nodup)
    def _prove_false_nodup(ctx: ProofContext) -> None:
        ctx.exact(ctx.thm(FS.nodup_nil, sorts={FS.A: N.Nat}))

    report = bad.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert not report.ok
    assert (
        next(r for r in report.results if r.name == "test.bad_nodup.false_nodup").status.name
        == "REJECTED"
    )


def test_wrong_binomial_value_rejected() -> None:
    bad = Theory("test.bad_choose", imports=[BN.binomial])

    @bad.theorem
    def wrong_choose() -> Prop:
        return Eq(BN.choose(N.zero, N.succ(N.zero)), N.succ(N.zero))

    @bad.proof(wrong_choose)
    def _prove_wrong_choose(ctx: ProofContext) -> None:
        ctx.exact(ctx.thm(BN.choose_zero_zero))

    report = bad.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert not report.ok
    assert (
        next(r for r in report.results if r.name == "test.bad_choose.wrong_choose").status.name
        == "REJECTED"
    )
