"""The Dedekind real numbers `num.real` (M12d, language-spec §21, logic-spec §19.8)."""

import shutil
import subprocess
from pathlib import Path

import pytest

from axiomweave import EXTENSIONAL_AXIOMS, Var
from axiomweave.backends.lean import check_axioms, export_lean
from axiomweave.errors import AxwTypeError
from axiomweave.lib.numbers import real as RE
from axiomweave.lib.numbers.rational import Rat
from axiomweave.lib.numbers.real import Real

# Only these theorems may use classical.em: the order is total, x + (−x) = 0 needs a
# rational close to the edge of a cut (`approx`), and everything built on x + (−x) = 0
# inherits it (the group and field laws, x = x⁺ − x⁻, the inverse and square roots).
# The product of non-negative parts (`pmul`), completeness and the cut lemmas do not.
CLASSICAL = {
    "le_total", "lt_iff_le_ne", "approx", "add_neg",
    "neg_unique", "neg_neg", "neg_zero", "neg_add", "add_right_cancel",
    "dec_atom", "dec_add", "dec_neg", "dec_eq", "dec_mul",
    "neg_nonpos", "neg_nonneg", "decompose", "pmul_plus_part",
    "mul_sub", "mul_rep", "mul_comm", "mul_assoc", "mul_add", "mul_one",
    "mul_zero", "zero_mul", "one_mul", "add_mul", "mul_right_comm",
    "mul_neg", "neg_mul", "neg_mul_neg", "mul_of_nonneg", "mul_nonneg", "mul_pos",
    "of_rat_neg", "of_rat_mul",
    "pinv_exists", "mem_pinv", "pinv_nonneg", "pinv_zero", "pmul_pinv", "inv_zero", "mul_inv",
    "sqrt_mul_self", "sqrt_unique",
}  # fmt: skip


@pytest.fixture(scope="module")
def report():  # type: ignore[no-untyped-def]
    return RE.real.check(allowed_axioms=EXTENSIONAL_AXIOMS)


def test_the_reals_are_verified(report) -> None:  # type: ignore[no-untyped-def]
    assert report.ok, str(report)
    own = {
        r.name.removeprefix("num.real."): r
        for r in report.results
        if r.name.startswith("num.real.")
    }
    for name in (
        "ext",
        "le_antisymm",
        "le_total",
        "add_comm",
        "add_assoc",
        "add_zero",
        "add_neg",
        "add_le_add_left",
        "of_rat_lt",
        "of_rat_inj",
        "of_rat_add",
        "rat_dense",
        "archimedean",
        "lub_exists",
        "zero_lt_one",
        "pmul_assoc",
        "pmul_add",
        "mul_comm",
        "mul_assoc",
        "mul_add",
        "mul_one",
        "mul_pos",
        "mul_inv",
        "inv_zero",
        "of_rat_mul",
        "sqrt_mul_self",
        "sqrt_unique",
    ):
        assert own[name].status.name == "VERIFIED", name
    classical = {name for name, r in own.items() if r.axioms and "classical.em" in r.axioms}
    assert classical == CLASSICAL
    used = set().union(*(r.axioms or set() for r in own.values()))
    assert {a for a in used if not a.startswith("arith.")} == {
        "hol.funext",
        "hol.propext",
        "classical.em",
    }


def test_order_abbreviations_check_sorts() -> None:
    x = Var("x", Real)
    with pytest.raises(AxwTypeError):
        RE.le(x, Var("q", Rat))
    assert RE.lt(x, x).tag == "exists"
    assert RE.le(x, x).tag == "forall"


def test_lean_cross_check_of_the_reals(report, tmp_path: Path) -> None:  # type: ignore[no-untyped-def]
    """Classical.choice appears in Lean exactly where classical.em is used, because Lean
    proves Classical.em from Classical.choice (interop-spec §3.6)."""
    export = export_lean(RE.real.export(tmp_path / "real.axwp").read_bytes(), EXTENSIONAL_AXIOMS)
    lean = shutil.which("lean")
    if lean is None:
        pytest.skip("`lean` not found; the generated text is not compiled")
    target = tmp_path / "real.lean"
    target.write_text(export.text, encoding="utf-8")
    checked = subprocess.run(
        [lean, str(target)], capture_output=True, text=True, encoding="utf-8", check=False
    )
    assert checked.returncode == 0, (checked.stdout + checked.stderr)[:2000]
    assert check_axioms(export, checked.stdout) == []
    with_choice = {
        line.split("'")[1].replace("«", "").replace("»", "")
        for line in checked.stdout.splitlines()
        if "Classical.choice" in line
    }
    # A spec constant is a Lean parameter with its law (logic-spec §19.6), so theorems that
    # use only the law of `pinv` do not inherit the em of its existence proof in Lean.
    spec_only = {"mem_pinv", "pinv_nonneg", "pinv_zero"}
    assert with_choice == {f"num.real.{n}" for n in CLASSICAL - spec_only} | {
        "classical.dne",
        "classical.peirce",
    }
