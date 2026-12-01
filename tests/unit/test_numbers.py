"""The integers and rational numbers `num.int` and `num.rat` (M12c, language-spec §20,
logic-spec §19.8)."""

import shutil
import subprocess
from pathlib import Path

import pytest

from axiomweave import EXTENSIONAL_AXIOMS, Eq, ForAll, Lam, Prop, Theory, Var
from axiomweave.backends.lean import check_axioms, export_lean
from axiomweave.errors import AxwTypeError, DeclarationError, TacticError
from axiomweave.language.proof import ProofContext
from axiomweave.lib.arithmetic.peano import Nat, arith, numeral
from axiomweave.lib.hol.hol import hol
from axiomweave.lib.numbers import integer as I
from axiomweave.lib.numbers import rational as R
from axiomweave.lib.numbers.integer import Int
from axiomweave.lib.numbers.rational import Rat

# What the number theories may depend on: Peano arithmetic and extensionality.
ALLOWED = {
    "arith.add_succ",
    "arith.add_zero",
    "arith.induction",
    "arith.mul_succ",
    "arith.mul_zero",
    "arith.succ_inj",
    "arith.succ_ne_zero",
    "hol.funext",
    "hol.propext",
}


@pytest.fixture(scope="module")
def rational_report():  # type: ignore[no-untyped-def]
    return R.rational.check(allowed_axioms=EXTENSIONAL_AXIOMS)


def _own(report, prefix):  # type: ignore[no-untyped-def]
    return {r.name.removeprefix(prefix): r for r in report.results if r.name.startswith(prefix)}


def test_the_integers_are_verified_without_new_axioms() -> None:
    report = I.integer.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    assert I.integer._fragment == "L4T"
    first = I.integer._export["bundle_hash"]
    I.integer.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert I.integer._export["bundle_hash"] == first  # the proofs are reproducible
    results = _own(report, "num.int.")
    for name in (
        "mk_eq",
        "mk_surj",
        "add_assoc",
        "mul_add",
        "add_neg",
        "le_total",
        "le_antisymm",
        "add_le_add_left",
        "mul_nonneg",
        "zero_lt_one",
        "eq_dec",
        "le_dec",
        "lt_dec",
        "of_nat_inj",
        "of_nat_le",
        "mul_eq_zero",
    ):
        assert results[name].status.name == "VERIFIED", name
    used = set().union(*(r.axioms or set() for r in results.values()))
    assert used <= ALLOWED, used - ALLOWED
    assert results["eq_dec"].axioms is not None
    assert "classical.em" not in used


def test_the_rationals_are_verified_without_new_axioms(rational_report) -> None:  # type: ignore[no-untyped-def]
    assert rational_report.ok, str(rational_report)
    results = _own(rational_report, "num.rat.")
    for name in (
        "mk_eq",
        "add_assoc",
        "mul_add",
        "mul_inv",
        "inv_zero",
        "zero_ne_one",
        "le_total",
        "le_antisymm",
        "mul_nonneg",
        "eq_dec",
        "le_dec",
        "lt_dec",
        "of_int_inj",
        "of_int_le",
        "of_nat_le",
    ):
        assert results[name].status.name == "VERIFIED", name
    used = set().union(*(r.axioms or set() for r in results.values()))
    assert used <= ALLOWED, used - ALLOWED
    kinds = [d["kind"] for d in R.rational._export["declarations"]]
    assert kinds.count("typedef") == 2  # Int and Rat
    assert {d["name"] for d in R.rational._export["declarations"] if d["kind"] == "spec"} >= {
        "num.int.mk",
        "num.int.add",
        "num.int.neg",
        "num.int.mul",
        "num.rat.mk",
        "num.rat.add",
        "num.rat.neg",
        "num.rat.mul",
        "num.rat.inv",
    }


def test_integer_literals() -> None:
    assert Int(3) == I.of_nat(numeral(3))
    assert Int(0) == I.zero
    assert Int(-2) == I.neg(I.of_nat(numeral(2)))
    for bad in (1.5, "3", True):
        with pytest.raises(AxwTypeError):
            Int(bad)


def test_rational_literals() -> None:
    assert Rat(1, 2) == R.mk(Int(1), numeral(1))
    assert Rat(1, -2) == R.mk(Int(-1), numeral(1))  # the sign moves to the numerator
    assert Rat(3) == R.of_int(Int(3))
    assert Rat(0, 7) == R.mk(I.zero, numeral(6))
    with pytest.raises(AxwTypeError, match="denominator"):
        Rat(1, 0)
    with pytest.raises(AxwTypeError):
        Rat(1, 2.0)


def test_a_type_without_literals() -> None:
    thy = Theory("t_no_literals", imports=[arith, hol])
    T = thy.typedef("T", Nat, Lam(Var("n", Nat), Eq(Var("n", Nat), Var("n", Nat))))
    with pytest.raises(DeclarationError, match="no literals"):
        T(1)


def test_order_abbreviations_check_sorts() -> None:
    n = Var("n", Nat)
    i = Var("i", Int)
    with pytest.raises(AxwTypeError):
        I.le(n, n)
    with pytest.raises(AxwTypeError):
        I.lt(i, n)
    with pytest.raises(AxwTypeError):
        R.le(i, i)
    x = Var("x", Rat)
    assert R.lt(x, x).tag == "exists"


def test_ring_eq_proves_identities_and_rejects_others() -> None:
    thy = Theory("t_number_rings", imports=[R.rational])
    i, j = Var("i", Int), Var("j", Int)
    x, y = Var("x", Rat), Var("y", Rat)

    @thy.theorem
    def int_identity() -> Prop:
        return ForAll([i, j], Eq(I.mul(I.sub(i, j), I.add(i, j)), I.sub(I.mul(i, i), I.mul(j, j))))

    @thy.proof(int_identity)
    def _prove_int(ctx: ProofContext) -> None:
        i0, j0 = ctx.intro(), ctx.intro()
        with pytest.raises(TacticError, match="not a ring identity"):
            I.ring_eq(ctx, I.add(i0, j0), i0)
        lhs = I.mul(I.sub(i0, j0), I.add(i0, j0))
        ctx.exact(I.ring_eq(ctx, lhs, I.sub(I.mul(i0, i0), I.mul(j0, j0))))

    @thy.theorem
    def rat_identity() -> Prop:
        return ForAll(
            [x, y],
            Eq(
                R.mul(R.add(x, y), R.add(x, y)),
                R.add(R.mul(x, x), R.add(R.mul(R.add(x, x), y), R.mul(y, y))),
            ),
        )

    @thy.proof(rat_identity)
    def _prove_rat(ctx: ProofContext) -> None:
        x0, y0 = ctx.intro(), ctx.intro()
        lhs = R.mul(R.add(x0, y0), R.add(x0, y0))
        rhs = R.add(R.mul(x0, x0), R.add(R.mul(R.add(x0, x0), y0), R.mul(y0, y0)))
        with pytest.raises(TacticError):
            R.ring_eq(ctx, lhs, R.mul(x0, x0))
        ctx.exact(R.ring_eq(ctx, lhs, rhs))

    report = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)


def test_the_inverse_of_zero_is_zero(rational_report) -> None:  # type: ignore[no-untyped-def]
    """The convention of M12c: inv(0) = 0, so x / 0 = 0 (language-spec §20)."""
    assert R.inv_zero.statement == Eq(R.inv(R.zero), R.zero)
    assert R.div(Rat(1, 2), R.zero) == R.mul(Rat(1, 2), R.inv(R.zero))
    assert _own(rational_report, "num.rat.")["inv_zero"].status.name == "VERIFIED"


def test_lean_cross_check_of_the_integers(tmp_path: Path) -> None:
    """Lean 4 checks `num.int` without Classical.choice (the whole of `num.rat` takes about
    a minute and is recorded in language-spec §20.5)."""
    report = I.integer.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok
    data = I.integer.export(tmp_path / "int.axwp").read_bytes()
    assert data.count(b"\n") == 1 and b'": ' not in data  # compact JSON (language-spec §8)
    export = export_lean(data, EXTENSIONAL_AXIOMS)
    assert "Classical" not in export.text
    lean = shutil.which("lean")
    if lean is None:
        pytest.skip("`lean` not found; the generated text is not compiled")
    target = tmp_path / "int.lean"
    target.write_text(export.text, encoding="utf-8")
    checked = subprocess.run(
        [lean, str(target)], capture_output=True, text=True, encoding="utf-8", check=False
    )
    assert checked.returncode == 0, (checked.stdout + checked.stderr)[:2000]
    assert check_axioms(export, checked.stdout) == []
    assert "Classical.choice" not in checked.stdout
