"""The M12a experiments stay valid (logic-spec §19.9)."""

import importlib.util
import shutil
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
EXPERIMENTS = ROOT / "experiments" / "m12a"


def test_class_predicates_need_no_choice_or_extensionality() -> None:
    pytest.importorskip("sympy")  # ring on Nat needs SymPy
    spec = importlib.util.spec_from_file_location("m12a_classes", EXPERIMENTS / "classes.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    report = module.thy.check()
    assert report.ok, report
    axioms = {r.name: r.axioms for r in report.results}
    for name in ("sum_rep", "sum_is_int", "pair_inj"):
        used = axioms[f"experiments.m12a.{name}"]
        assert used is not None
        assert all(a.startswith("arith.") for a in used), (name, used)
    assert axioms["experiments.m12a.pair_inj"] == frozenset()


def test_lean_translation_adds_no_choice() -> None:
    lean = shutil.which("lean")
    if lean is None:
        pytest.skip("`lean` not found")
    result = subprocess.run(
        [lean, str(EXPERIMENTS / "IntClasses.lean")],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    lines = {line.split("'")[1]: line for line in result.stdout.splitlines() if "axioms" in line}
    assert "Classical.choice" in lines["M12a.IntT.addByChoice"]
    assert "Classical.choice" in lines["M12a.ofT"]  # the inverse function needs choice
    correspondence = ("M12a.toT", "M12a.toT_inj", "M12a.toT_surj", "M12a.toT_add")
    for name in (
        "M12a.IntT.add",
        "M12a.IntT.rep_inj",
        "M12a.zero_add_rep",
        "M12a.IntQ.add",
        *correspondence,
    ):
        assert "Classical.choice" not in lines[name], lines[name]
    assert "does not depend on any axioms" in lines["M12a.IntT.rep_inj"]
