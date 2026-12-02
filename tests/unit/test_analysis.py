"""Basic real analysis `num.analysis` (M12e, language-spec §22, logic-spec §19.8)."""

import shutil
import subprocess
from pathlib import Path

import pytest

from axiomweave import EXTENSIONAL_AXIOMS, Lam, Var
from axiomweave.backends.lean import check_axioms, export_lean
from axiomweave.errors import AxwTypeError
from axiomweave.lib.arithmetic.peano import Nat
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers.analysis import Seq
from axiomweave.lib.numbers.real import Real

# Only these theorems avoid classical.em: the order lemmas proved directly on cuts, the
# existence of |x|, the index lemma and the continuity laws that only pass ε and δ along
# (identity, composition, sequences). Everything else uses le_total or the field laws.
NO_EM = {
    "abs_exists", "eventually_and", "lt_trans", "lt_of_lt_of_le", "lt_of_le_of_lt",
    "continuous_id", "continuous_comp", "continuous_on_of_at", "tends_comp",
    # identities of linarith's normalizer that only use the additive group laws (M12f)
    "lin_add_zero", "lin_assoc", "lin_comm", "lin_swap", "lin_zero_add",
}  # fmt: skip


@pytest.fixture(scope="module")
def report():  # type: ignore[no-untyped-def]
    return AN.analysis.check(allowed_axioms=EXTENSIONAL_AXIOMS)


def _own(report):  # type: ignore[no-untyped-def]
    return {
        r.name.removeprefix("num.analysis."): r
        for r in report.results
        if r.name.startswith("num.analysis.")
    }


def test_the_limit_laws_are_verified(report) -> None:  # type: ignore[no-untyped-def]
    assert report.ok, str(report)
    own = _own(report)
    for name in (
        "abs_add",
        "abs_mul",
        "tends_unique",
        "tends_const",
        "tends_add",
        "tends_neg",
        "tends_sub",
        "tends_mul",
        "tends_inv",
        "tends_div",
        "tends_cauchy",
        "cauchy_tends",
        "cauchy_iff_tends",
        "continuous_const",
        "continuous_abs",
        "continuous_add",
        "continuous_sub",
        "continuous_mul",
        "continuous_inv",
        "continuous_div",
        "continuous_comp",
        "tends_comp",
        "intermediate_value",
    ):
        assert own[name].status.name == "VERIFIED", name
    without_em = {n for n, r in own.items() if not (r.axioms and "classical.em" in r.axioms)}
    assert without_em == NO_EM
    used = set().union(*(r.axioms or set() for r in own.values()))
    assert {a for a in used if not a.startswith("arith.")} == {
        "hol.funext",
        "hol.propext",
        "classical.em",
    }


def test_abbreviations_check_sorts() -> None:
    s, n = Var("s", Seq), Var("n", Nat)
    with pytest.raises(AxwTypeError):
        AN.tends(Var("x", Real), Var("y", Real))
    with pytest.raises(AxwTypeError):
        AN.tends(s, n)
    with pytest.raises(AxwTypeError):
        AN.eventually(s)
    with pytest.raises(AxwTypeError):
        AN.cauchy(Var("x", Real))
    assert AN.cauchy(s).tag == "forall"
    with pytest.raises(AxwTypeError):
        AN.continuous_at(s, Var("x", Real))
    with pytest.raises(AxwTypeError):
        AN.near(Var("x", Real), s)
    y = Var("y", Real)
    identity = Lam(y, y)
    assert AN.continuous_on(identity, y, Var("z", Real)).tag == "forall"
    assert AN.tends(Lam(n, Var("x", Real)), Var("x", Real)).tag == "forall"


def test_lean_cross_check_of_analysis(report, tmp_path: Path) -> None:  # type: ignore[no-untyped-def]
    """Classical.choice appears in Lean exactly where classical.em is used."""
    export = export_lean(
        AN.analysis.export(tmp_path / "analysis.axwp").read_bytes(), EXTENSIONAL_AXIOMS
    )
    lean = shutil.which("lean")
    if lean is None:
        pytest.skip("`lean` not found; the generated text is not compiled")
    target = tmp_path / "analysis.lean"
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
    own = {f"num.analysis.{n}" for n in _own(report)}
    assert own - with_choice == {f"num.analysis.{n}" for n in NO_EM}
