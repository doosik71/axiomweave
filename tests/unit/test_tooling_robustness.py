"""Robustness of the language server, the command line and the Lean export (evaluation
§5.3, step 5: P0-7, the security and CLI items of P2, Lean identifiers)."""

import io
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

from axiomweave import Eq, ForAll, ProofContext, Prop, Theory, Var
from axiomweave.interfaces import lsp
from axiomweave.interfaces.lsp import (
    INVALID_REQUEST,
    PARSE_ERROR,
    Server,
    diagnostics_for,
    read_message,
    uri_to_path,
)
from axiomweave.kernel import STANDARD_AXIOMS


def frame(message: dict[str, Any] | bytes) -> bytes:
    body = message if isinstance(message, bytes) else json.dumps(message).encode("utf-8")
    return f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body


def replies(data: bytes) -> list[dict[str, Any]]:
    stream = io.BytesIO(data)
    out = []
    while (message := read_message(stream)) is not None:
        out.append(message)
    return out


# --- language server -------------------------------------------------------------------


def test_uri_to_path_handles_vs_code_uris(tmp_path: Path) -> None:
    file = tmp_path / "proof file.py"
    file.write_text("", encoding="utf-8")
    assert uri_to_path(file.as_uri()) == file
    assert uri_to_path("untitled:Untitled-1") is None
    assert uri_to_path("git:/x.py?ref=HEAD") is None
    if os.name == "nt":
        drive, rest = str(file)[0].lower(), file.as_posix()[2:]
        encoded = f"file:///{drive}%3A{rest.replace(' ', '%20')}"  # as VS Code sends it
        found = uri_to_path(encoded)
        assert found is not None and found.is_file()
        assert (
            str(uri_to_path("file://server/share/x.py")).replace("\\", "/") == "//server/share/x.py"
        )


def test_server_survives_bad_messages_and_refuses_requests_after_shutdown() -> None:
    data = (
        b"Content-Length: -5\r\n\r\n"  # a negative length: answered, then skipped
        + frame(b"{not json")
        + frame({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}})
        + frame({"jsonrpc": "2.0", "id": 2, "method": "shutdown"})
        + frame({"jsonrpc": "2.0", "id": 3, "method": "textDocument/hover", "params": {}})
        + frame({"jsonrpc": "2.0", "method": "exit"})
    )
    out = io.BytesIO()
    code = Server(io.BytesIO(data), out, lambda path: {}).serve()
    assert code == 0
    answers = replies(out.getvalue())
    assert [a.get("error", {}).get("code") for a in answers[:2]] == [PARSE_ERROR, PARSE_ERROR]
    assert answers[2]["id"] == 1 and "capabilities" in answers[2]["result"]
    assert answers[3] == {"jsonrpc": "2.0", "id": 2, "result": None}
    assert answers[4]["id"] == 3 and answers[4]["error"]["code"] == INVALID_REQUEST


def test_a_failing_handler_is_answered_with_an_error() -> None:
    data = (
        frame({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}})
        + frame({"jsonrpc": "2.0", "id": 2, "method": "textDocument/hover", "params": {}})
        + frame({"jsonrpc": "2.0", "method": "exit"})
    )
    out = io.BytesIO()
    Server(io.BytesIO(data), out, lambda path: {}).serve()  # hover without textDocument
    answers = replies(out.getvalue())
    assert answers[1]["id"] == 2 and answers[1]["error"]["code"] == lsp.INTERNAL_ERROR


def test_diagnostics_of_another_file_go_to_line_one(tmp_path: Path) -> None:
    path = tmp_path / "proofs.py"
    result = {
        "theories": [
            {
                "theory": "demo",
                "ok": False,
                "rejected": [
                    {
                        "name": "demo.c",
                        "kind": "const",
                        "stage": "kernel",
                        "message": "m",
                        "code": None,
                    }
                ],
                "theorems": [
                    {
                        "name": "lib.t",
                        "status": "REJECTED",
                        "axioms": [],
                        "file": str(tmp_path / "library.py"),
                        "line": 40,  # a line of library.py, not of proofs.py
                        "diagnostics": [
                            {
                                "stage": "kernel",
                                "message": "bad",
                                "code": None,
                                "file": None,
                                "line": None,
                                "goals": None,
                            }
                        ],
                    }
                ],
            }
        ]
    }
    diagnostics, _ = diagnostics_for(result, path)
    assert {d["range"]["start"]["line"] for d in diagnostics} == {0}


def test_language_server_passes_the_policy(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    seen: list[list[str]] = []

    def fake_run(args: list[str], **_: Any) -> Any:
        seen.append(args)
        return SimpleNamespace(stdout='{"theories": []}', stderr="", returncode=0)

    monkeypatch.setattr(lsp.subprocess, "run", fake_run)
    lsp.run_check(tmp_path / "x.py", "extensional")
    assert seen[0][-3:-1] == ["--policy", "extensional"]


# --- command line ----------------------------------------------------------------------

PRINTING = """
from axiomweave import ProofContext, Prop, Theory
P = Prop.symbol("P")
print("loading")
thy = Theory("demo.printing")
same = thy  # one theory under two names
@thy.theorem
def identity() -> Prop:
    return P >> P
@thy.proof(identity)
def _(ctx: ProofContext) -> None:
    print(ctx)
    ctx.exact(ctx.intro())
"""


def test_check_json_keeps_user_output_out_of_the_json(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    from axiomweave.cli import main

    path = tmp_path / "printing.py"
    path.write_text(PRINTING, encoding="utf-8")
    before = list(sys.path)
    assert main(["check", "--json", str(path)]) == 0
    captured = capsys.readouterr()
    result = json.loads(captured.out)  # was: user output before the JSON
    assert [t["theory"] for t in result["theories"]] == ["demo.printing"]  # once, not twice
    assert "loading" in captured.err
    assert sys.path == before  # the user's folder is not left on sys.path


def test_imports_closure_visits_a_shared_import_once() -> None:
    from axiomweave.cli import _imports_closure

    layer = [Theory("demo.diamond.base")]
    for depth in range(20):  # each level imports both theories of the level below
        left = Theory(f"demo.diamond.l{depth}", imports=layer)
        right = Theory(f"demo.diamond.r{depth}", imports=layer)
        layer = [left, right]
    top = Theory("demo.diamond.top", imports=layer)
    assert len(_imports_closure(top)) == 41  # was: millions of entries


def test_axw_prove_leaves_imported_theorems_as_they_were(tmp_path: Path) -> None:
    from axiomweave.cli import main

    (tmp_path / "lemmas_open.py").write_text(
        "from axiomweave import Prop, Theory\n"
        "P = Prop.symbol('P')\n"
        "lib = Theory('demo.lemmas_open')\n"
        "@lib.theorem\n"
        "def identity() -> Prop:\n"
        "    return P >> P\n",
        encoding="utf-8",
    )
    (tmp_path / "uses_lemmas.py").write_text(
        "from axiomweave import Theory\n"
        "from lemmas_open import lib\n"
        "thy = Theory('demo.uses_lemmas', imports=[lib])\n",
        encoding="utf-8",
    )
    main(["prove", str(tmp_path / "uses_lemmas.py")])
    library = sys.modules["lemmas_open"]
    assert library.identity._proof is None  # was: left set to the automatic proof
    del sys.modules["lemmas_open"]


# --- Jupyter -----------------------------------------------------------------------------


def test_a_report_with_only_open_proofs_is_not_shown_as_rejected() -> None:
    thy = Theory("demo.open_only")

    @thy.theorem
    def todo() -> Prop:
        return Prop.symbol("P") >> Prop.symbol("P")

    html = thy.check()._repr_html_()
    assert "UNPROVEN" in html.split("</b>")[0] and "REJECTED" not in html


# --- Lean export ---------------------------------------------------------------------------


def lean_compiles(thy: Theory, tmp_path: Path) -> str:
    from axiomweave.backends.lean import check_axioms, export_lean
    from axiomweave.kernel import EXTENSIONAL_AXIOMS

    assert thy.check().ok
    data = thy.export(tmp_path / "bundle.axwp").read_bytes()
    policy = {k: v for k, v in EXTENSIONAL_AXIOMS.items() if k in STANDARD_AXIOMS}
    export = export_lean(data, policy)
    lean = shutil.which("lean")
    if lean is None:
        pytest.skip("`lean` not found; the generated text is not compiled")
    target = tmp_path / "out.lean"
    target.write_text(export.text, encoding="utf-8")
    run = subprocess.run(
        [lean, str(target)], capture_output=True, text=True, encoding="utf-8", check=False
    )
    assert run.returncode == 0, run.stdout + run.stderr
    assert check_axioms(export, run.stdout) == []
    return export.text


def test_lean_binders_cannot_capture_a_parameter_named_like_them(tmp_path: Path) -> None:
    thy = Theory("demo.capture")
    U = thy.sort("U")
    y = Var("y", U)
    x0 = Prop.symbol("x0", U)  # the old name of the first generated binder

    @thy.theorem
    def keep() -> Prop:
        return ForAll(y, x0(y) >> x0(y))

    @thy.proof(keep)
    def _(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.exact(ctx.intro())

    assert "«var:0»" in lean_compiles(thy, tmp_path)  # was: "Function expected" in Lean


def test_lean_core_names_are_not_taken_by_a_declaration_of_the_same_name(tmp_path: Path) -> None:
    thy = Theory("demo.shadow")
    U = thy.sort("U")
    thy.const("rfl", [], U)  # demo.shadow.rfl: Lean opens demo.shadow inside its theorems
    y = Var("y", U)

    @thy.theorem
    def refl() -> Prop:
        return ForAll(y, Eq(y, y))

    @thy.proof(refl)
    def _(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.rfl()

    assert "@_root_.rfl" in lean_compiles(thy, tmp_path)  # was: resolved to demo.shadow.rfl
