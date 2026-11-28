"""The example notebook stays valid and runnable (tooling-spec §3.3)."""

import json
from pathlib import Path

import pytest

NOTEBOOK = Path(__file__).resolve().parents[2] / "examples" / "notebooks" / "tour.ipynb"


def load() -> dict[str, object]:
    data: dict[str, object] = json.loads(NOTEBOOK.read_text(encoding="utf-8"))
    return data


def test_notebook_format() -> None:
    notebook = load()
    assert notebook["nbformat"] == 4 and notebook["nbformat_minor"] == 5
    cells = notebook["cells"]
    assert isinstance(cells, list) and cells
    ids = [cell["id"] for cell in cells]
    assert len(set(ids)) == len(ids)
    for cell in cells:
        if cell["cell_type"] == "code":
            assert cell["outputs"] == [] and cell["execution_count"] is None  # no stale outputs


def test_notebook_runs() -> None:
    pytest.importorskip("sympy")
    pytest.importorskip("z3")
    namespace: dict[str, object] = {}
    cells = load()["cells"]
    assert isinstance(cells, list)
    for cell in cells:
        if cell["cell_type"] == "code":
            exec(compile("".join(cell["source"]), str(NOTEBOOK), "exec"), namespace)  # noqa: S102
    for name in ("report", "found", "model", "graph"):
        value = namespace[name]
        shown = value[0] if name == "found" else value  # type: ignore[index]
        assert "<table" in shown._repr_html_()  # type: ignore[attr-defined]
    assert namespace["report"].ok  # type: ignore[attr-defined]
