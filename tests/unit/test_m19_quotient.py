"""M19: abstract quotients, quotient groups/rings, 1st isomorphism, cyclic groups and actions."""

import copy
import importlib.util
import json
from pathlib import Path

import pytest

from axiomweave import EXTENSIONAL_AXIOMS, STANDARD_AXIOMS, ForAll, Prop, SortParam, Theory
from axiomweave.kernel import check_bundle, load_bundle
from axiomweave.kernel.certificate import bundle_hash, declaration_hash
from axiomweave.language.proof import ProofContext
from axiomweave.lib.algebra import action as ACT
from axiomweave.lib.algebra import quotient as Q
from axiomweave.lib.algebra.structures import CommRing, is_comm_ring


@pytest.fixture(scope="module")
def quotient_checked():  # type: ignore[no-untyped-def]
    report = Q.quotient.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    return report


@pytest.fixture(scope="module")
def quotient_certificate(quotient_checked, tmp_path_factory):  # type: ignore[no-untyped-def]
    target = tmp_path_factory.mktemp("m19") / "quotient.axwp"
    return Q.quotient.export(target).read_bytes()


@pytest.fixture(scope="module")
def action_checked():  # type: ignore[no-untyped-def]
    report = ACT.action.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    return report


def test_alg_quotient_verified(quotient_checked) -> None:  # type: ignore[no-untyped-def]
    own = {r.name: r for r in quotient_checked.results if r.name.startswith("alg.quotient.")}
    assert len(own) == 24
    for name in (
        "alg.quotient.quotient_lift_exists",
        "alg.quotient.quotient_lift_unique",
        "alg.quotient.quotient_lift2_exists",
        "alg.quotient.quotient_lift2_unique",
        "alg.quotient.coset_rel_equiv",
        "alg.quotient.coset_rel_mul_respects",
        "alg.quotient.coset_rel_inv_respects",
        "alg.quotient.quotient_group_exists",
        "alg.quotient.quotient_group_ump",
        "alg.quotient.group_first_isomorphism",
        "alg.quotient.ideal_rel_equiv",
        "alg.quotient.ideal_rel_add_respects",
        "alg.quotient.ideal_rel_mul_respects",
        "alg.quotient.ideal_rel_neg_respects",
        "alg.quotient.quotient_ring_exists",
        "alg.quotient.quotient_ring_ump",
        "alg.quotient.ring_first_isomorphism",
        "alg.quotient.comm_ring_is_ring",
        "alg.quotient.ring_zero_mul",
        "alg.quotient.ring_mul_zero",
        "alg.quotient.ring_neg_mul",
        "alg.quotient.ring_mul_neg",
        "alg.quotient.subring_univ",
        "alg.quotient.subring_inter",
    ):
        assert own[name].status.name == "VERIFIED", name
    assert all(r.status.name == "VERIFIED" for r in own.values())
    assert set().union(*(r.axioms or set() for r in own.values())) <= set(EXTENSIONAL_AXIOMS)


def test_alg_action_verified(action_checked) -> None:  # type: ignore[no-untyped-def]
    own = {r.name: r for r in action_checked.results if r.name.startswith("alg.action.")}
    assert len(own) == 9
    for name in (
        "alg.action.cpow_add",
        "alg.action.cpow_comm",
        "alg.action.comm_inv_right",
        "alg.action.cyclic_is_comm_group",
        "alg.action.act_inv_cancel",
        "alg.action.orbit_rel_equiv",
        "alg.action.stabilizer_subgroup",
        "alg.action.action_left_mul_is_action",
        "alg.action.action_conj_is_action",
    ):
        assert own[name].status.name == "VERIFIED", name
    assert all(r.status.name == "VERIFIED" for r in own.values())
    assert set().union(*(r.axioms or set() for r in own.values())) <= set(EXTENSIONAL_AXIOMS)


def test_v2_serialization_round_trip(quotient_certificate, tmp_path: Path) -> None:  # type: ignore[no-untyped-def]
    original = load_bundle(quotient_certificate)
    for version, zipped in ((1, False), (2, True)):
        path = Q.quotient.export(
            tmp_path / f"m19_v{version}.axwp", format_version=version, compress=zipped
        )
        data = path.read_bytes()
        assert load_bundle(data) == original
        assert check_bundle(data, EXTENSIONAL_AXIOMS).ok


def _load_example(path: str, name: str):  # type: ignore[no-untyped-def]
    spec = importlib.util.spec_from_file_location(name, Path(path))
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_examples_quotient_int_and_cyclic_group() -> None:
    qint = _load_example("examples/algebra/quotient_int.py", "examples_quotient_int")
    r1 = qint.thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert r1.ok, str(r1)
    assert (
        next(
            r for r in r1.results if r.name == "examples.quotient_int.zmod2_quotient_ring"
        ).status.name
        == "VERIFIED"
    )

    cyc = _load_example("examples/algebra/cyclic_group.py", "examples_cyclic_group")
    r2 = cyc.thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert r2.ok, str(r2)
    for name in (
        "examples.cyclic_group.c2_is_cyclic",
        "examples.cyclic_group.c2_is_comm_group",
        "examples.cyclic_group.c2_left_mul_orbit_equiv",
        "examples.cyclic_group.c2_stabilizer_subgroup",
    ):
        assert next(r for r in r2.results if r.name == name).status.name == "VERIFIED", name


# --- rejection boundaries ---------------------------------------------------------------


def test_policy_rejects_without_extensional_axioms(quotient_certificate) -> None:  # type: ignore[no-untyped-def]
    report = check_bundle(quotient_certificate, STANDARD_AXIOMS)
    assert not report.ok
    assert not report.bundle_ok
    assert report.bundle_error is not None
    assert report.bundle_error.code == "E_AXIOM_NOT_ALLOWED"


def test_mutated_first_isomorphism_proof_rejected(quotient_certificate) -> None:  # type: ignore[no-untyped-def]
    bundle = copy.deepcopy(load_bundle(quotient_certificate))
    decls = {d["name"]: d for d in bundle["declarations"]}
    iso = decls["alg.quotient.group_first_isomorphism"]
    iso["proof"] = copy.deepcopy(decls["alg.quotient.subring_univ"]["proof"])
    iso["hash"] = declaration_hash(iso)
    bundle["bundle_hash"] = bundle_hash(bundle)
    report = check_bundle(json.dumps(bundle).encode(), EXTENSIONAL_AXIOMS)
    assert report.bundle_ok
    assert not report.ok
    assert (
        next(r for r in report.results if r.name == "alg.quotient.group_first_isomorphism").status
        == "REJECTED"
    )


def test_non_comm_ring_not_accepted_as_comm_ring() -> None:
    bad = Theory("test.bad_ring_comm", imports=[Q.quotient])
    s_a = SortParam("A")
    r_a = CommRing.over(s_a)

    @bad.theorem
    def false_ring_is_comm() -> Prop:
        return ForAll(
            [*r_a.ops],
            Q.is_ring(r_a.add, r_a.mul, r_a.zero, r_a.one, r_a.neg)
            >> is_comm_ring(r_a.add, r_a.mul, r_a.zero, r_a.one, r_a.neg),
        )

    @bad.proof(false_ring_is_comm)
    def _prove_false_ring_is_comm(ctx: ProofContext) -> None:
        ctx.exact(ctx.thm(Q.comm_ring_is_ring, sorts={Q.A: s_a}))

    report = bad.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert not report.ok
    assert (
        next(
            r for r in report.results if r.name == "test.bad_ring_comm.false_ring_is_comm"
        ).status.name
        == "REJECTED"
    )
