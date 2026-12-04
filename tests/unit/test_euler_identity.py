"""Unconditional proof of Euler's identity `exp(i·π) + 1 = 0` (`num.exp_laws`, `num.pi`)."""

from pathlib import Path

import pytest

from axiomweave import EXTENSIONAL_AXIOMS, STANDARD_AXIOMS, Eq
from axiomweave.kernel import check_bundle, load_bundle
from axiomweave.lib.numbers import complex as C
from axiomweave.lib.numbers import elementary as E
from axiomweave.lib.numbers import pi as PI

PREFIXES = ("num.exp_laws.", "num.pi.")


@pytest.fixture(scope="module")
def checked():  # type: ignore[no-untyped-def]
    report = PI.pi_thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    return report


@pytest.fixture(scope="module")
def certificate(checked, tmp_path_factory):  # type: ignore[no-untyped-def]
    target = tmp_path_factory.mktemp("euler_identity") / "pi.axwp"
    return PI.pi_thy.export(target).read_bytes()


def test_all_euler_identity_proofs_and_axioms(checked) -> None:  # type: ignore[no-untyped-def]
    own = {r.name: r for r in checked.results if r.name.startswith(PREFIXES)}
    for name in (
        "num.exp_laws.exp_zero",
        "num.exp_laws.cos_zero",
        "num.exp_laws.sin_zero",
        "num.exp_laws.cos_neg",
        "num.exp_laws.sin_neg",
        "num.exp_laws.exp_add",
        "num.exp_laws.cos_add",
        "num.exp_laws.sin_add",
        "num.exp_laws.cos_sq_add_sin_sq",
        "num.exp_laws.cos_two_mul",
        "num.exp_laws.sin_two_mul",
        "num.pi.cos_continuous",
        "num.pi.cos_two_lt_zero",
        "num.pi.sin_pos_on_two",
        "num.pi.half_pi_exists",
        "num.pi.pi_exists",
        "num.pi.pi_pos",
        "num.pi.pi_le_four",
        "num.pi.cos_pi",
        "num.pi.sin_pi",
        "num.pi.euler_identity",
    ):
        assert own[name].status.name == "VERIFIED", name
    assert all(r.status.name == "VERIFIED" for r in own.values())
    assert set().union(*(r.axioms or set() for r in own.values())) <= set(EXTENSIONAL_AXIOMS)
    assert "hol.choice.unique_choice" in own["num.pi.euler_identity"].axioms


def test_euler_identity_statement_is_unconditional() -> None:
    expected = Eq(C.add(E.exp(C.mul(C.i, C.of_real(PI.pi))), C.one), C.zero)
    assert PI.euler_identity.statement == expected


def test_v2_serialization_round_trip(certificate, tmp_path: Path) -> None:  # type: ignore[no-untyped-def]
    original = load_bundle(certificate)
    for zipped in (False, True):
        path = PI.pi_thy.export(
            tmp_path / f"pi_v2_{int(zipped)}.axwp", format_version=2, compress=zipped
        )
        data = path.read_bytes()
        assert load_bundle(data) == original
        assert check_bundle(data, EXTENSIONAL_AXIOMS).ok


def test_euler_identity_requires_extensional_policy(certificate) -> None:  # type: ignore[no-untyped-def]
    report = check_bundle(certificate, STANDARD_AXIOMS)
    assert not report.ok
    assert not report.bundle_ok
    assert report.bundle_error is not None
    assert report.bundle_error.code == "E_AXIOM_NOT_ALLOWED"
