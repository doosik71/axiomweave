"""A minimal Language Server Protocol server for proof files (tooling-spec §4).

It speaks JSON-RPC over stdin/stdout with only the standard library. When a
Python proof file is opened or saved it runs `axw check --json` in a child
process (user code never runs inside the server) and publishes the results as
diagnostics; hovering over a reported line shows the goal state or the
theorem's status.
"""

import json
import os
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path
from typing import Any, BinaryIO
from urllib.parse import unquote, urlparse

CHECK_TIMEOUT = 120  # seconds for one `axw check --json`
ERROR, WARNING, INFORMATION = 1, 2, 3
PARSE_ERROR = -32700
INVALID_REQUEST = -32600
METHOD_NOT_FOUND = -32601
INTERNAL_ERROR = -32603
SERVER_NOT_INITIALIZED = -32002

Message = dict[str, Any]
Checker = Callable[[Path], dict[str, Any]]


class FramingError(ValueError):
    """A message whose header or body cannot be read; the server answers and goes on."""


# --- transport ------------------------------------------------------------------------


def read_message(stream: BinaryIO) -> Message | None:
    """Read one `Content-Length`-framed JSON-RPC message, or None at end of input.
    A bad header or body raises FramingError after the message has been consumed."""
    length: int | None = None
    bad: str | None = None
    while True:
        line = stream.readline()
        if not line:
            return None
        text = line.decode("ascii", errors="replace").strip()
        if not text:
            break
        name, _, value = text.partition(":")
        if name.strip().lower() == "content-length":
            value = value.strip()
            if value.isdigit():
                length = int(value)
            else:  # negative, empty or not a number: no body can be read safely
                bad = f"invalid Content-Length {value!r}"
    if bad is not None or length is None:
        raise FramingError(bad or "message without Content-Length")
    body = stream.read(length)
    if len(body) < length:
        return None  # the input ended inside the body
    try:
        message = json.loads(body.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise FramingError(f"invalid JSON: {exc}") from exc
    if not isinstance(message, dict):
        raise FramingError("a message must be a JSON object")
    return message


def write_message(stream: BinaryIO, message: Message) -> None:
    body = json.dumps(message, ensure_ascii=False).encode("utf-8")
    stream.write(f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body)
    stream.flush()


# --- checking ---------------------------------------------------------------------------


def uri_to_path(uri: str) -> Path | None:
    """The local file of a `file:` URI; None for other schemes (`untitled:`, `git:`).
    Handles percent-encoded drive letters (VS Code on Windows sends `file:///d%3A/x.py`)
    and UNC paths (`file://server/share/x.py`)."""
    parsed = urlparse(uri)
    if parsed.scheme != "file":
        return None
    text = unquote(parsed.path)
    if os.name == "nt":
        if len(text) >= 3 and text[0] == "/" and text[2] == ":" and text[1].isalpha():
            text = text[1:]  # /d:/dev/x.py -> d:/dev/x.py
        if parsed.netloc and parsed.netloc.lower() != "localhost":
            text = f"//{parsed.netloc}{text}"
    elif parsed.netloc and parsed.netloc.lower() != "localhost":
        return None  # a remote host is not a local file
    return Path(text)


def _same_file(a: str | None, b: Path) -> bool:
    if not a:
        return False
    return os.path.normcase(str(Path(a).resolve())) == os.path.normcase(str(b.resolve()))


def run_check(path: Path, policy: str = "standard") -> dict[str, Any]:
    """Run `axw check --json` in a child process."""
    try:
        completed = subprocess.run(
            [
                sys.executable,
                *("-m", "axiomweave.cli", "check", "--json", "--policy", policy),
                str(path),
            ],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=CHECK_TIMEOUT,
            check=False,
            env={**os.environ, "PYTHONIOENCODING": "utf-8"},
        )
    except subprocess.TimeoutExpired:
        return {"error": {"message": f"check timed out after {CHECK_TIMEOUT} s", "line": None}}
    try:
        result: dict[str, Any] = json.loads(completed.stdout)
    except json.JSONDecodeError:
        message = (completed.stderr or completed.stdout).strip() or "check failed"
        return {"error": {"message": message.splitlines()[-1], "line": None}}
    return result


def _range(line: int) -> dict[str, Any]:
    """The whole 1-based `line` (clients clamp the end character to the line length)."""
    row = max(line - 1, 0)
    return {"start": {"line": row, "character": 0}, "end": {"line": row, "character": 10_000}}


def diagnostics_for(result: dict[str, Any], path: Path) -> tuple[list[Message], dict[int, str]]:
    """LSP diagnostics for `path` and hover text by 1-based line (tooling-spec §4.4)."""
    diagnostics: list[Message] = []
    hovers: dict[int, list[str]] = {}

    def add(line: int, severity: int, message: str, hover: str) -> None:
        diagnostics.append(
            {
                "range": _range(line),
                "severity": severity,
                "source": "axiomweave",
                "message": message,
            }
        )
        hovers.setdefault(line, []).append(hover)

    error = result.get("error")
    if error:
        line = error.get("line") or 1
        add(line, ERROR, error["message"], f"**load error**\n\n{error['message']}")
    for theory in result.get("theories", ()):
        for issue in theory.get("rejected", ()):  # no source line: shown on line 1
            code = f"{issue['code']} " if issue.get("code") else ""
            message = (
                f"{issue['name']} ({issue['kind']}): [{issue['stage']}] {code}{issue['message']}"
            )
            add(1, ERROR, message, f"**REJECTED** `{issue['name']}` ({issue['kind']})")
        for t in theory["theorems"]:
            own = _same_file(t.get("file"), path)
            decl_line = (t.get("line") or 1) if own else 1  # another file's line means nothing here
            if not own and not t["diagnostics"]:
                continue
            status = t["status"]
            axioms = ", ".join(t["axioms"]) or "none"
            summary = f"**{status}** `{t['name']}`  \naxioms: {axioms}"
            if status == "VERIFIED":
                if own:
                    hovers.setdefault(decl_line, []).append(summary)
                continue
            if not t["diagnostics"]:
                add(decl_line, WARNING, f"{t['name']}: {status} (no proof)", summary)
                continue
            for d in t["diagnostics"]:
                line = d["line"] if _same_file(d.get("file"), path) and d.get("line") else decl_line
                code = f"{d['code']} " if d.get("code") else ""
                message = f"{t['name']}: [{d['stage']}] {code}{d['message']}"
                hover = summary
                if d.get("goals"):
                    message += "\n" + d["goals"]
                    hover += "\n\n```text\n" + d["goals"] + "\n```"
                severity = WARNING if status == "UNPROVEN" else ERROR
                add(line, severity, message, hover)
    return diagnostics, {line: "\n\n---\n\n".join(texts) for line, texts in hovers.items()}


# --- server -----------------------------------------------------------------------------


class Server:
    def __init__(self, reader: BinaryIO, writer: BinaryIO, checker: Checker = run_check) -> None:
        self.reader = reader
        self.writer = writer
        self.checker = checker
        self.initialized = False
        self.shutdown_requested = False
        self.hovers: dict[str, dict[int, str]] = {}

    def serve(self) -> int:
        """Handle messages until `exit`; the exit code follows the LSP rule. A message that
        cannot be read or handled is answered with an error; the server goes on."""
        while True:
            try:
                message = read_message(self.reader)
            except FramingError as exc:
                error = {"code": PARSE_ERROR, "message": str(exc)}
                write_message(self.writer, {"jsonrpc": "2.0", "id": None, "error": error})
                continue
            if message is None:
                return 1
            method = message.get("method")
            if method == "exit":
                return 0 if self.shutdown_requested else 1
            try:
                self.handle(message)
            except Exception as exc:  # noqa: BLE001 - one bad message must not stop the server
                self._reply(message, error={"code": INTERNAL_ERROR, "message": str(exc)})

    def _reply(self, message: Message, result: Any = None, error: Message | None = None) -> None:
        if "id" not in message:
            return
        response: Message = {"jsonrpc": "2.0", "id": message["id"]}
        if error is not None:
            response["error"] = error
        else:
            response["result"] = result
        write_message(self.writer, response)

    def _notify(self, method: str, params: Message) -> None:
        write_message(self.writer, {"jsonrpc": "2.0", "method": method, "params": params})

    def handle(self, message: Message) -> None:
        method = message.get("method")
        params = message.get("params") or {}
        if method == "initialize":
            self.initialized = True
            self._reply(message, self.capabilities())
        elif not self.initialized:
            if "id" in message:
                error = {"code": SERVER_NOT_INITIALIZED, "message": "server not initialized"}
                self._reply(message, error=error)
        elif self.shutdown_requested:  # only exit may follow shutdown
            if "id" in message:
                error = {"code": INVALID_REQUEST, "message": "the server is shutting down"}
                self._reply(message, error=error)
        elif method == "shutdown":
            self.shutdown_requested = True
            self._reply(message, None)
        elif method in ("textDocument/didOpen", "textDocument/didSave"):
            self.check(params["textDocument"]["uri"])
        elif method == "textDocument/didClose":
            uri = params["textDocument"]["uri"]
            self.hovers.pop(uri, None)
            self._notify("textDocument/publishDiagnostics", {"uri": uri, "diagnostics": []})
        elif method == "textDocument/hover":
            uri = params["textDocument"]["uri"]
            line = params["position"]["line"] + 1
            text = self.hovers.get(uri, {}).get(line)
            result = None if text is None else {"contents": {"kind": "markdown", "value": text}}
            self._reply(message, result)
        elif "id" in message:
            error = {"code": METHOD_NOT_FOUND, "message": f"method not found: {method}"}
            self._reply(message, error=error)

    @staticmethod
    def capabilities() -> Message:
        from axiomweave.language.theory import _package_version

        return {
            "capabilities": {
                "textDocumentSync": {
                    "openClose": True,
                    "change": 0,
                    "save": {"includeText": False},
                },
                "hoverProvider": True,
            },
            "serverInfo": {"name": "axiomweave", "version": _package_version()},
        }

    def check(self, uri: str) -> None:
        path = uri_to_path(uri)
        if path is None or path.suffix != ".py" or not path.is_file():
            return
        diagnostics, hovers = diagnostics_for(self.checker(path), path)
        self.hovers[uri] = hovers
        self._notify("textDocument/publishDiagnostics", {"uri": uri, "diagnostics": diagnostics})


def main(policy: str = "standard") -> int:
    """`axw lsp`: the checks it runs use `policy` (as `axw check --policy`)."""

    def checker(path: Path) -> dict[str, Any]:
        return run_check(path, policy)

    return Server(sys.stdin.buffer, sys.stdout.buffer, checker).serve()
