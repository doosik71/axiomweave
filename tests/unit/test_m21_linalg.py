"""Tests for M21 linear algebra and matrices (`alg.linalg`, `alg.matrix`, and Q example)."""

from __future__ import annotations

import copy
import importlib.util
import json
from pathlib import Path
from types import ModuleType

import pytest

from axiomweave import EXTENSIONAL_AXIOMS, STANDARD_AXIOMS, Eq, ProofContext, Prop, Theory
from axiomweave.kernel import check_bundle, load_bundle
from axiomweave.kernel.certificate import bundle_hash, declaration_hash
from axiomweave.lib.algebra import instances as I
from axiomweave.lib.algebra import linalg as LA
from axiomweave.lib.algebra import matrix as MAT
from axiomweave.lib.arithmetic import peano as N


def _load_example(rel_path: str, module_name: str) -> ModuleType:
    root = Path(__file__).resolve().parents[2]
    path = root / rel_path
    spec = importlib.util.spec_from_file_location(module_name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


@pytest.fixture(scope="module")
def linalg_checked():  # type: ignore[no-untyped-def]
    report = LA.linalg.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    return report


@pytest.fixture(scope="module")
def matrix_checked():  # type: ignore[no-untyped-def]
    report = MAT.matrix.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    return report


def test_alg_linalg_verified(linalg_checked) -> None:  # type: ignore[no-untyped-def]
    report = linalg_checked
    names = {r.name for r in report.results if r.name.startswith("alg.linalg.")}
    assert len(names) == 24
    for expected in (
        "alg.linalg.smul_zero_scalar",
        "alg.linalg.linear_map_comp",
        "alg.linalg.linear_map_lin_comb",
        "alg.linalg.ker_is_subspace",
        "alg.linalg.im_is_subspace",
        "alg.linalg.linear_map_inj_iff_ker_trivial",
        "alg.linalg.steinitz_exchange",
        "alg.linalg.lin_indep_le_spanning",
        "alg.linalg.basis_card_unique",
        "alg.linalg.indep_extend_to_basis",
        "alg.linalg.rank_nullity",
    ):
        assert expected in names
        assert next(r for r in report.results if r.name == expected).status.name == "VERIFIED"


def test_alg_matrix_verified(matrix_checked) -> None:  # type: ignore[no-untyped-def]
    report = matrix_checked
    names = {r.name for r in report.results if r.name.startswith("alg.matrix.")}
    assert len(names) == 27
    for expected in (
        "alg.matrix.vec_is_module",
        "alg.matrix.mat_mul_assoc",
        "alg.matrix.mat_mul_id_left",
        "alg.matrix.mat_mul_id_right",
        "alg.matrix.mat_vec_mul_is_linear",
        "alg.matrix.mat_vec_mul_comp",
        "alg.matrix.det_congr",
        "alg.matrix.det_id",
        "alg.matrix.det_row_linear",
        "alg.matrix.det_alt_adj",
        "alg.matrix.alt_multilin_unique",
        "alg.matrix.det_mul",
        "alg.matrix.det_laplace_row",
        "alg.matrix.mat_mul_adjugate",
        "alg.matrix.det_ne_zero_iff_invertible",
    ):
        assert expected in names
        assert next(r for r in report.results if r.name == expected).status.name == "VERIFIED"


def test_v2_serialization_round_trip(matrix_checked, tmp_path: Path) -> None:  # type: ignore[no-untyped-def]
    path = tmp_path / "matrix.axwp.gz"
    MAT.matrix.export(path, format_version=2, compress=True)
    data = path.read_bytes()
    assert load_bundle(data)["theory"] == "alg.matrix"
    res = check_bundle(data, allowed_axioms=EXTENSIONAL_AXIOMS)
    assert res.ok, str(res)


def test_example_linear_system_verified() -> None:
    mod = _load_example("examples/algebra/linear_system.py", "examples_linear_system")
    report = mod.thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    for expected in (
        "examples.linear_system.q_vec_is_vector_space",
        "examples.linear_system.q_mat_det_one",
        "examples.linear_system.q_mat_invertible",
        "examples.linear_system.q_linear_system_solution",
        "examples.linear_system.q_linear_system_unique",
    ):
        assert next(r for r in report.results if r.name == expected).status.name == "VERIFIED"


def test_policy_rejects_without_extensional_axioms() -> None:
    report = LA.linalg.check(allowed_axioms=STANDARD_AXIOMS)
    assert not report.ok


def test_mutated_det_mul_certificate_rejected(matrix_checked, tmp_path: Path) -> None:  # type: ignore[no-untyped-def]
    path = tmp_path / "matrix.axwp"
    MAT.matrix.export(path, format_version=1, compress=False)
    bundle = copy.deepcopy(json.loads(path.read_text(encoding="utf-8")))
    decls = {d["name"]: d for d in bundle["declarations"]}
    dm = decls["alg.matrix.det_mul"]
    dm["proof"] = copy.deepcopy(decls["alg.matrix.det_zero"]["proof"])
    dm["hash"] = declaration_hash(dm)
    bundle["bundle_hash"] = bundle_hash(bundle)
    res = check_bundle(json.dumps(bundle).encode("utf-8"), allowed_axioms=EXTENSIONAL_AXIOMS)
    assert res.bundle_ok
    assert not res.ok
    assert next(r for r in res.results if r.name == "alg.matrix.det_mul").status == "REJECTED"


def test_singular_matrix_invertible_claim_rejected() -> None:
    """Claiming the zero 2x2 matrix over Q is invertible or has det = 1 must be rejected."""
    bad = Theory("test.bad_singular_mat", imports=[MAT.matrix, I.instances])
    rf = I.RAT.field
    two_n = N.succ(N.succ(N.zero))
    zmat = MAT.mat_zero(rf.zero)

    @bad.theorem
    def false_zero_mat_invertible() -> Prop:
        return MAT.is_invertible(rf.add, rf.mul, rf.zero, rf.one, two_n, zmat)

    @bad.proof(false_zero_mat_invertible)
    def _prove_false_zero_mat_invertible(ctx: ProofContext) -> None:
        ctx.rfl()

    @bad.theorem
    def false_zero_mat_det_one() -> Prop:
        return Eq(MAT.det(rf.add, rf.mul, rf.zero, rf.one, rf.neg, two_n, zmat), rf.one)

    @bad.proof(false_zero_mat_det_one)
    def _prove_false_zero_mat_det_one(ctx: ProofContext) -> None:
        ctx.rfl()

    report = bad.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert not report.ok
    assert any(
        r.name == "test.bad_singular_mat.false_zero_mat_invertible" and r.status.name == "REJECTED"
        for r in report.results
    )
    assert any(
        r.name == "test.bad_singular_mat.false_zero_mat_det_one" and r.status.name == "REJECTED"
        for r in report.results
    )
