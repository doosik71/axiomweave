"""Tests for M20 univariate polynomials (`alg.poly`, `alg.poly_field`, and concrete Q example)."""

from __future__ import annotations

import copy
import importlib.util
import json
from pathlib import Path
from types import ModuleType

import pytest

from axiomweave import EXTENSIONAL_AXIOMS, STANDARD_AXIOMS, ProofContext, Prop, Theory
from axiomweave.kernel import check_bundle, load_bundle
from axiomweave.kernel.certificate import bundle_hash, declaration_hash
from axiomweave.lib.algebra import instances as I
from axiomweave.lib.algebra import poly as P
from axiomweave.lib.algebra import poly_field as PF
from axiomweave.lib.arithmetic import order as NO
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.data.list import cons, length, nil
from axiomweave.lib.numbers.rational import Rat


def _load_example(rel_path: str, module_name: str) -> ModuleType:
    root = Path(__file__).resolve().parents[2]
    path = root / rel_path
    spec = importlib.util.spec_from_file_location(module_name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_alg_poly_verified() -> None:
    report = P.poly.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    names = {r.name for r in report.results if r.name.startswith("alg.poly.")}
    for expected in (
        "alg.poly.poly_is_comm_ring",
        "alg.poly.is_poly_subring",
        "alg.poly.is_poly_nat_deg_exists_unique",
        "alg.poly.eval_upto_stable",
        "alg.poly.eval_upto_mul",
        "alg.poly.poly_eval_exists",
        "alg.poly.poly_comp_eval",
        "alg.poly.poly_deriv_mul",
    ):
        assert expected in names
        assert next(r for r in report.results if r.name == expected).status.name == "VERIFIED"


@pytest.fixture(scope="module")
def poly_field_checked():  # type: ignore[no-untyped-def]
    report = PF.poly_field.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    return report


def test_alg_poly_field_verified(poly_field_checked) -> None:  # type: ignore[no-untyped-def]
    report = poly_field_checked
    names = {r.name for r in report.results if r.name.startswith("alg.poly_field.")}
    for expected in (
        "alg.poly_field.has_deg_mul",
        "alg.poly_field.poly_mul_eq_zero",
        "alg.poly_field.poly_div_mod_exists",
        "alg.poly_field.poly_div_mod_unique",
        "alg.poly_field.remainder_theorem",
        "alg.poly_field.factor_theorem",
        "alg.poly_field.poly_gcd_bezout",
        "alg.poly_field.roots_card_le_deg",
    ):
        assert expected in names
        assert next(r for r in report.results if r.name == expected).status.name == "VERIFIED"


def test_v2_serialization_round_trip(poly_field_checked, tmp_path: Path) -> None:  # type: ignore[no-untyped-def]
    path = tmp_path / "poly_field.axwp.gz"
    PF.poly_field.export(path, format_version=2, compress=True)
    data = path.read_bytes()
    assert load_bundle(data)["theory"] == "alg.poly_field"
    res = check_bundle(data, allowed_axioms=EXTENSIONAL_AXIOMS)
    assert res.ok, str(res)


def test_example_poly_rat_verified() -> None:
    mod = _load_example("examples/algebra/poly_rat.py", "examples_poly_rat")
    report = mod.thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    for expected in (
        "examples.poly_rat.q_poly_comm_ring",
        "examples.poly_rat.q_poly_x2_sub_1_deg",
        "examples.poly_rat.q_poly_x2_sub_1_roots",
        "examples.poly_rat.q_poly_x2_sub_1_root_bound",
        "examples.poly_rat.q_poly_bezout_gcd",
    ):
        assert next(r for r in report.results if r.name == expected).status.name == "VERIFIED"


def test_policy_rejects_without_extensional_axioms() -> None:
    report = P.poly.check(allowed_axioms=STANDARD_AXIOMS)
    assert not report.ok


def test_mutated_factor_theorem_certificate_rejected(poly_field_checked, tmp_path: Path) -> None:  # type: ignore[no-untyped-def]
    path = tmp_path / "poly_field.axwp"
    PF.poly_field.export(path, format_version=1, compress=False)
    bundle = copy.deepcopy(json.loads(path.read_text(encoding="utf-8")))
    decls = {d["name"]: d for d in bundle["declarations"]}
    fac = decls["alg.poly_field.factor_theorem"]
    fac["proof"] = copy.deepcopy(decls["alg.poly_field.has_deg_X_sub_C"]["proof"])
    fac["hash"] = declaration_hash(fac)
    bundle["bundle_hash"] = bundle_hash(bundle)
    res = check_bundle(json.dumps(bundle).encode("utf-8"), allowed_axioms=EXTENSIONAL_AXIOMS)
    assert res.bundle_ok
    assert not res.ok
    assert (
        next(r for r in res.results if r.name == "alg.poly_field.factor_theorem").status
        == "REJECTED"
    )


def test_false_degree_claim_rejected() -> None:
    """Claiming a degree-2 quadratic over Q has degree 1 or 3 roots <= 2 must be rejected."""
    bad = Theory("test.bad_poly_deg", imports=[PF.poly_field, I.instances])
    rf = I.RAT.field
    one_n = N.succ(N.zero)
    two_n = N.succ(one_n)
    lin1 = PF.poly_lin(rf.add, rf.neg, rf.zero, rf.one, rf.one)
    lin2 = PF.poly_lin(rf.add, rf.neg, rf.zero, rf.one, rf.neg(rf.one))
    quad = P.poly_mul(rf.add, rf.mul, rf.zero, lin1, lin2)
    three_list = cons[Rat](rf.zero, cons[Rat](rf.one, cons[Rat](rf.neg(rf.one), nil[Rat]())))

    @bad.theorem
    def false_deg_one() -> Prop:
        return P.has_deg(rf.zero, quad, one_n)

    @bad.proof(false_deg_one)
    def _prove_false_deg_one(ctx: ProofContext) -> None:
        ctx.rfl()

    @bad.theorem
    def false_three_le_two() -> Prop:
        return NO.le(length[Rat](three_list), two_n)

    @bad.proof(false_three_le_two)
    def _prove_false_three_le_two(ctx: ProofContext) -> None:
        ctx.rfl()

    report = bad.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert not report.ok
    assert any(
        r.name == "test.bad_poly_deg.false_deg_one" and r.status.name == "REJECTED"
        for r in report.results
    )
    assert any(
        r.name == "test.bad_poly_deg.false_three_le_two" and r.status.name == "REJECTED"
        for r in report.results
    )


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-v"]))
