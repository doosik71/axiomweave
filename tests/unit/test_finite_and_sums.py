"""Tests for M14d: general finite sums/products (`data.bigop`), finite sets and cardinality
(`data.finset`), Lagrange's theorem (`alg.finite`), and Real partial sums
(`examples/data/partial_sum.py`), including Lean 4.36.0 cross-validation."""

import importlib.util
import shutil
import subprocess
from pathlib import Path

import pytest

from axiomweave import EXTENSIONAL_AXIOMS, Theory
from axiomweave.backends.lean import check_axioms, export_lean
from axiomweave.kernel.certificate import canonical_json
from axiomweave.lib.algebra.finite import finite_group
from axiomweave.lib.data.bigop import bigop_thy
from axiomweave.lib.data.finset import finset_thy

EM = "classical.em"
UC = "hol.choice.unique_choice"


def _load_partial_sum_theory() -> Theory:
    path = Path(__file__).resolve().parents[2] / "examples" / "data" / "partial_sum.py"
    spec = importlib.util.spec_from_file_location("demo_partial_sum", path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    thy = mod.thy
    assert isinstance(thy, Theory)
    return thy


@pytest.mark.parametrize(
    ("thy", "own_count", "em_theorems"),
    [
        (bigop_thy, 10, frozenset()),
        (finset_thy, 16, frozenset({"list_filter_exists", "subset_finite"})),
        (
            finite_group,
            10,
            frozenset({"coset_reps_exist", "lagrange", "subgroup_has_card", "lagrange_index"}),
        ),
    ],
)
def test_m14d_libraries_verify(thy: Theory, own_count: int, em_theorems: frozenset[str]) -> None:
    report = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    assert thy._fragment == "L5"
    own = [r for r in report.results if r.name.startswith(thy.name + ".")]
    assert len(own) == own_count
    for r in own:
        short = r.name.rsplit(".", 1)[1]
        axioms = r.axioms or frozenset()
        if short in {"mem_lcoset_self", "lcoset_eq_of_mem"}:
            assert axioms == frozenset(), f"{r.name} should need no axioms, got {axioms}"
        else:
            assert UC in axioms, f"{r.name} should depend on {UC}"
        if short in em_theorems:
            assert EM in axioms, f"{r.name} should depend on {EM}"
        else:
            assert EM not in axioms, f"{r.name} should be intuitionistic, got {axioms}"


def test_real_partial_sum_example_verifies() -> None:
    thy = _load_partial_sum_theory()
    report = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    assert thy._fragment == "L5"
    own = [r for r in report.results if r.name.startswith("demo.partial_sum.")]
    assert len(own) == 5
    for r in own:
        assert r.axioms is not None and UC in r.axioms


@pytest.mark.parametrize("thy", [bigop_thy, finset_thy, finite_group])
def test_m14d_libraries_lean_cross_check(thy: Theory, tmp_path: Path) -> None:
    report = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    assert thy._export is not None
    exported = export_lean(canonical_json(thy._export), EXTENSIONAL_AXIOMS)
    assert exported.report.ok
    assert not exported.skipped
    lean = shutil.which("lean")
    if lean is None:
        pytest.skip("lean is not installed")
    out = tmp_path / f"{thy.name.replace('.', '_')}.lean"
    out.write_text(exported.text, encoding="utf-8")
    proc = subprocess.run([lean, str(out)], capture_output=True, text=True, check=False)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert check_axioms(exported, proc.stdout) == []


def test_real_partial_sum_lean_cross_check(tmp_path: Path) -> None:
    thy = _load_partial_sum_theory()
    report = thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    assert thy._export is not None
    exported = export_lean(canonical_json(thy._export), EXTENSIONAL_AXIOMS)
    assert exported.report.ok
    assert not exported.skipped
    lean = shutil.which("lean")
    if lean is None:
        pytest.skip("lean is not installed")
    out = tmp_path / "demo_partial_sum.lean"
    out.write_text(exported.text, encoding="utf-8")
    proc = subprocess.run([lean, str(out)], capture_output=True, text=True, check=False)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert check_axioms(exported, proc.stdout) == []
