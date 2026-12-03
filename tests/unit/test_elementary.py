"""M16: constructive series definitions, Euler's proof and rejection boundaries."""

import copy
import json
from pathlib import Path

import pytest

from axiomweave import EXTENSIONAL_AXIOMS, Eq, ForAll, Prop, Theory, Var
from axiomweave.errors import AxwTypeError
from axiomweave.kernel import check_bundle, load_bundle
from axiomweave.kernel.certificate import bundle_hash, declaration_hash
from axiomweave.language.proof import ProofContext
from axiomweave.lib.arithmetic import peano as N
from axiomweave.lib.numbers import complex as C
from axiomweave.lib.numbers import complex_analysis as CA
from axiomweave.lib.numbers import elementary as E
from axiomweave.lib.numbers import real as R
from axiomweave.lib.numbers import series as S

PREFIXES = tuple(
    f"num.{name}."
    for name in (
        "series",
        "power",
        "geometric",
        "estimates",
        "complex",
        "complex_analysis",
        "complex_power",
        "subseries",
        "taylor",
        "elementary",
    )
)


@pytest.fixture(scope="module")
def checked():  # type: ignore[no-untyped-def]
    report = E.elementary.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    return report


@pytest.fixture(scope="module")
def certificate(checked, tmp_path_factory):  # type: ignore[no-untyped-def]
    target = tmp_path_factory.mktemp("m16") / "elementary.axwp"
    return E.elementary.export(target).read_bytes()


def test_all_m16_proofs_and_axioms(checked) -> None:  # type: ignore[no-untyped-def]
    own = {r.name: r for r in checked.results if r.name.startswith(PREFIXES)}
    for name in (
        "num.series.summable_of_absolute",
        "num.geometric.geometric_has_sum",
        "num.complex.complex_field",
        "num.complex.norm_add_le",
        "num.complex_analysis.cauchy_tends",
        "num.complex_analysis.has_sum_scale",
        "num.taylor.exponential_majorant_summable",
        "num.elementary.exp_summable",
        "num.elementary.cos_summable",
        "num.elementary.sin_summable",
        "num.elementary.exp_exists",
        "num.elementary.cos_exists",
        "num.elementary.sin_exists",
        "num.elementary.euler_partial_sum",
        "num.elementary.euler",
    ):
        assert own[name].status.name == "VERIFIED", name
    assert all(r.status.name == "VERIFIED" for r in own.values())
    assert set().union(*(r.axioms or set() for r in own.values())) <= set(EXTENSIONAL_AXIOMS)
    assert "hol.choice.unique_choice" in own["num.elementary.euler"].axioms


def test_serialization_round_trip(certificate, tmp_path: Path) -> None:  # type: ignore[no-untyped-def]
    original = load_bundle(certificate)
    for version, zipped in ((1, False), (2, True)):
        path = E.elementary.export(
            tmp_path / f"v{version}.axwp", format_version=version, compress=zipped
        )
        data = path.read_bytes()
        assert load_bundle(data) == original
        assert check_bundle(data, EXTENSIONAL_AXIOMS).ok


def test_euler_requires_the_declared_choice_policy(certificate) -> None:  # type: ignore[no-untyped-def]
    policy = {n: h for n, h in EXTENSIONAL_AXIOMS.items() if n != "hol.choice.unique_choice"}
    report = check_bundle(certificate, policy)
    assert not report.ok
    assert not report.bundle_ok
    assert report.bundle_error.code == "E_AXIOM_NOT_ALLOWED"


def test_finite_identity_cannot_replace_the_limit_proof(certificate) -> None:  # type: ignore[no-untyped-def]
    bundle = copy.deepcopy(load_bundle(certificate))
    declarations = {d["name"]: d for d in bundle["declarations"]}
    euler = declarations["num.elementary.euler"]
    euler["proof"] = copy.deepcopy(declarations["num.elementary.euler_partial_sum"]["proof"])
    euler["hash"] = declaration_hash(euler)
    bundle["bundle_hash"] = bundle_hash(bundle)
    report = check_bundle(json.dumps(bundle).encode(), EXTENSIONAL_AXIOMS)
    assert report.bundle_ok
    assert not report.ok
    assert next(r for r in report.results if r.name == "num.elementary.euler").status == "REJECTED"


def test_sort_checks_and_capture_avoidance() -> None:
    seq = Var("n", S.Seq)
    assert S.partials(seq).sort == S.Seq
    assert S.summable(seq).tag == "exists"
    with pytest.raises(AxwTypeError):
        S.summable(R.one)
    with pytest.raises(AxwTypeError):
        CA.tends(seq, C.one)
    with pytest.raises(AxwTypeError):
        C.mk(C.one, R.zero)
    assert E.exp_terms(Var("n", C.Complex)).sort == CA.Seq
    assert E.cos_terms(Var("n", R.Real)).sort == S.Seq


def test_complex_generic_ring_and_wrong_euler_sign() -> None:
    theory = Theory("test.m16.consumer", imports=[E.elementary])
    z, w = Var("z", C.Complex), Var("w", C.Complex)

    @theory.theorem
    def square_expansion() -> Prop:
        return ForAll(
            [z, w],
            Eq(
                C.mul(C.add(z, w), C.add(z, w)),
                C.add(C.add(C.mul(z, z), C.mul(z, w)), C.add(C.mul(w, z), C.mul(w, w))),
            ),
        )

    @theory.proof(square_expansion)
    def prove(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.intro()
        ctx.ring(using=ctx.thm(C.complex_comm_ring))

    x, n = Var("x", R.Real), Var("n", N.Nat)

    @theory.theorem
    def wrong_euler_sign() -> Prop:
        return ForAll(
            [x, n],
            Eq(
                CA.partial_sum(E.exp_terms(E.imaginary(x)), N.add(n, n)),
                C.mk(S.partial_sum(E.cos_terms(x), n), R.neg(S.partial_sum(E.sin_terms(x), n))),
            ),
        )

    @theory.proof(wrong_euler_sign)
    def wrong(ctx: ProofContext) -> None:
        x0, n0 = ctx.intro(), ctx.intro()
        ctx.exact(ctx.spec(ctx.thm(E.euler_partial_sum), x0, n0))

    report = theory.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert not report.ok
    own = {
        r.name.rsplit(".", 1)[-1]: r for r in report.results if r.name.startswith(theory.name + ".")
    }
    assert own["square_expansion"].status.name == "VERIFIED"
    assert own["wrong_euler_sign"].status.name == "REJECTED"
