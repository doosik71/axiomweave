"""Process-isolated kernel verification (M15a, README §7).

`check_bundle_isolated` sends raw certificate bytes to a fresh Python subprocess that
imports only `axiomweave.kernel` and never loads user proof code. Mutations to in-process
kernel objects by untrusted proof scripts cannot affect its verdict.
"""

import json
import subprocess
import sys
from collections.abc import Mapping
from dataclasses import asdict
from typing import Any

from axiomweave.kernel.certificate import DEFAULT_LIMITS, Limits
from axiomweave.kernel.checker import DeclarationResult, KernelReport, check_bundle
from axiomweave.kernel.errors import E_INTERNAL, Diagnostic


def _encode_limits(limits: Limits) -> dict[str, int]:
    return asdict(limits)


def _decode_limits(raw: dict[str, Any]) -> Limits:
    return Limits(
        max_bytes=int(raw["max_bytes"]),
        max_depth=int(raw["max_depth"]),
        max_nodes=int(raw["max_nodes"]),
        max_declarations=int(raw["max_declarations"]),
        max_beta=int(raw["max_beta"]),
        max_nesting=int(raw["max_nesting"]),
    )


def _encode_diagnostic(diag: Diagnostic | None) -> dict[str, str] | None:
    if diag is None:
        return None
    return {"code": diag.code, "path": diag.path, "message": diag.message}


def _decode_diagnostic(raw: dict[str, Any] | None) -> Diagnostic | None:
    if raw is None:
        return None
    return Diagnostic(str(raw["code"]), str(raw["path"]), str(raw["message"]))


def _encode_report(report: KernelReport) -> dict[str, Any]:
    return {
        "bundle_ok": report.bundle_ok,
        "bundle_error": _encode_diagnostic(report.bundle_error),
        "results": [
            {
                "name": r.name,
                "kind": r.kind,
                "status": r.status,
                "error": _encode_diagnostic(r.error),
                "axioms": list(r.axioms) if r.axioms is not None else None,
            }
            for r in report.results
        ],
    }


def _decode_report(raw: dict[str, Any]) -> KernelReport:
    results = tuple(
        DeclarationResult(
            name=str(item["name"]),
            kind=str(item["kind"]),
            status=str(item["status"]),
            error=_decode_diagnostic(item["error"]),
            axioms=tuple(item["axioms"]) if item["axioms"] is not None else None,
        )
        for item in raw["results"]
    )
    return KernelReport(
        bundle_ok=bool(raw["bundle_ok"]),
        bundle_error=_decode_diagnostic(raw["bundle_error"]),
        results=results,
    )


def check_bundle_isolated(
    data: bytes,
    allowed_axioms: Mapping[str, str],
    limits: Limits = DEFAULT_LIMITS,
) -> KernelReport:
    """Verify a certificate bundle in a fresh subprocess. Never raises."""
    header = json.dumps(
        {"allowed_axioms": dict(allowed_axioms), "limits": _encode_limits(limits)},
        separators=(",", ":"),
    ).encode("utf-8")
    payload = header + b"\n" + data
    try:
        proc = subprocess.run(
            [sys.executable, "-m", "axiomweave.kernel.isolated"],
            input=payload,
            capture_output=True,
            check=False,
        )
    except Exception as exc:  # noqa: BLE001 - subprocess failure becomes rejection
        return KernelReport(
            False, Diagnostic(E_INTERNAL, "$", f"isolated verifier failed to start: {exc!r}"), ()
        )
    if proc.returncode != 0:
        detail = proc.stderr.decode("utf-8", errors="replace").strip() or f"exit {proc.returncode}"
        return KernelReport(
            False, Diagnostic(E_INTERNAL, "$", f"isolated verifier exited abnormally: {detail}"), ()
        )
    try:
        raw = json.loads(proc.stdout.decode("utf-8"))
        return _decode_report(raw)
    except Exception as exc:  # noqa: BLE001
        return KernelReport(
            False,
            Diagnostic(E_INTERNAL, "$", f"isolated verifier returned invalid output: {exc!r}"),
            (),
        )


def _main() -> int:
    raw = sys.stdin.buffer.read()
    sep = raw.find(b"\n")
    if sep < 0:
        sys.stderr.write("missing header newline\n")
        return 2
    header = json.loads(raw[:sep].decode("utf-8"))
    bundle_bytes = raw[sep + 1 :]
    allowed = {str(k): str(v) for k, v in header["allowed_axioms"].items()}
    limits = _decode_limits(header["limits"])
    report = check_bundle(bundle_bytes, allowed, limits)
    sys.stdout.write(json.dumps(_encode_report(report), separators=(",", ":")))
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
