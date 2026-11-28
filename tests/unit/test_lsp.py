"""The minimal language server: framing, diagnostics and hover (tooling-spec §4)."""

import io
from pathlib import Path
from typing import Any

from axiomweave.interfaces.lsp import (
    ERROR,
    METHOD_NOT_FOUND,
    SERVER_NOT_INITIALIZED,
    WARNING,
    Server,
    diagnostics_for,
    read_message,
    uri_to_path,
    write_message,
)


def frame(*messages: dict[str, Any]) -> io.BytesIO:
    stream = io.BytesIO()
    for message in messages:
        write_message(stream, message)
    stream.seek(0)
    return stream


def replies(stream: io.BytesIO) -> list[dict[str, Any]]:
    stream.seek(0)
    found = []
    while (message := read_message(stream)) is not None:
        found.append(message)
    return found


def test_framing_round_trip() -> None:
    message = {"jsonrpc": "2.0", "id": 1, "method": "x", "params": {"text": "⊢ P → Q"}}
    stream = frame(message)
    raw = stream.getvalue()
    assert raw.startswith(b"Content-Length: ")
    assert read_message(stream) == message
    assert read_message(stream) is None


def check_result(path: Path) -> dict[str, Any]:
    other = str(path.with_name("library.py"))
    return {
        "file": str(path),
        "error": None,
        "theories": [
            {
                "theory": "demo",
                "ok": False,
                "theorems": [
                    {
                        "name": "lib.t",
                        "status": "VERIFIED",
                        "axioms": [],
                        "file": other,
                        "line": 3,
                        "diagnostics": [],
                    },
                    {
                        "name": "demo.good",
                        "status": "VERIFIED",
                        "axioms": ["classical.em"],
                        "file": str(path),
                        "line": 4,
                        "diagnostics": [],
                    },
                    {
                        "name": "demo.bad",
                        "status": "REJECTED",
                        "axioms": [],
                        "file": str(path),
                        "line": 10,
                        "diagnostics": [
                            {
                                "stage": "elaboration",
                                "message": "TacticError: exact: mismatch",
                                "code": None,
                                "file": str(path),
                                "line": 14,
                                "goals": "goal 1/1\n  ⊢ Q",
                            }
                        ],
                    },
                    {
                        "name": "demo.kernel",
                        "status": "REJECTED",
                        "axioms": [],
                        "file": str(path),
                        "line": 20,
                        "diagnostics": [
                            {
                                "stage": "kernel",
                                "message": "bad",
                                "code": "E_RULE_MISMATCH",
                                "file": None,
                                "line": None,
                                "goals": None,
                            }
                        ],
                    },
                    {
                        "name": "demo.todo",
                        "status": "UNPROVEN",
                        "axioms": [],
                        "file": str(path),
                        "line": 30,
                        "diagnostics": [],
                    },
                ],
            }
        ],
    }


def test_diagnostics_and_hovers(tmp_path: Path) -> None:
    path = tmp_path / "proofs.py"
    diagnostics, hovers = diagnostics_for(check_result(path), path)
    by_line = {d["range"]["start"]["line"] + 1: d for d in diagnostics}
    assert sorted(by_line) == [14, 20, 30]  # elaboration line, kernel → declaration, unproven
    assert by_line[14]["severity"] == ERROR
    assert (
        by_line[14]["message"]
        == "demo.bad: [elaboration] TacticError: exact: mismatch\ngoal 1/1\n  ⊢ Q"
    )
    assert by_line[20]["message"] == "demo.kernel: [kernel] E_RULE_MISMATCH bad"
    assert by_line[30]["severity"] == WARNING and "UNPROVEN (no proof)" in by_line[30]["message"]
    assert "```text\ngoal 1/1\n  ⊢ Q\n```" in hovers[14]
    assert hovers[4].startswith("**VERIFIED** `demo.good`") and "classical.em" in hovers[4]
    assert 3 not in hovers  # the library theorem belongs to another file


def test_load_error_diagnostic(tmp_path: Path) -> None:
    path = tmp_path / "boom.py"
    result = {"error": {"message": "boom.py: ValueError: boom", "line": 2}, "theories": []}
    diagnostics, hovers = diagnostics_for(result, path)
    assert diagnostics[0]["range"]["start"]["line"] == 1
    assert "load error" in hovers[2]


def test_server_session(tmp_path: Path) -> None:
    path = tmp_path / "proofs.py"
    path.write_text("# proofs\n", encoding="utf-8")
    uri = path.as_uri()
    calls: list[Path] = []

    def checker(p: Path) -> dict[str, Any]:
        calls.append(p)
        return check_result(path)

    incoming = frame(
        {"jsonrpc": "2.0", "id": 0, "method": "textDocument/hover", "params": {}},
        {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}},
        {"jsonrpc": "2.0", "method": "initialized", "params": {}},
        {
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {"uri": uri, "languageId": "python", "version": 1, "text": ""}
            },
        },
        {
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/hover",
            "params": {"textDocument": {"uri": uri}, "position": {"line": 13, "character": 4}},
        },
        {
            "jsonrpc": "2.0",
            "id": 3,
            "method": "textDocument/hover",
            "params": {"textDocument": {"uri": uri}, "position": {"line": 0, "character": 0}},
        },
        {"jsonrpc": "2.0", "id": 4, "method": "workspace/symbol", "params": {}},
        {
            "jsonrpc": "2.0",
            "method": "textDocument/didClose",
            "params": {"textDocument": {"uri": uri}},
        },
        {"jsonrpc": "2.0", "id": 5, "method": "shutdown"},
        {"jsonrpc": "2.0", "method": "exit"},
    )
    outgoing = io.BytesIO()
    assert Server(incoming, outgoing, checker).serve() == 0
    messages = replies(outgoing)
    assert messages[0]["error"]["code"] == SERVER_NOT_INITIALIZED
    assert messages[1]["result"]["capabilities"]["hoverProvider"] is True
    published = messages[2]
    assert published["method"] == "textDocument/publishDiagnostics"
    assert published["params"]["uri"] == uri and len(published["params"]["diagnostics"]) == 3
    assert "⊢ Q" in messages[3]["result"]["contents"]["value"]
    assert messages[4]["result"] is None
    assert messages[5]["error"]["code"] == METHOD_NOT_FOUND
    assert messages[6]["params"]["diagnostics"] == []  # cleared on close
    assert messages[7] == {"jsonrpc": "2.0", "id": 5, "result": None}
    assert calls == [path]


def test_exit_without_shutdown_and_eof() -> None:
    assert Server(frame({"jsonrpc": "2.0", "method": "exit"}), io.BytesIO()).serve() == 1
    assert Server(frame(), io.BytesIO()).serve() == 1


def test_uri_to_path(tmp_path: Path) -> None:
    path = tmp_path / "a b.py"
    assert uri_to_path(path.as_uri()) == path
