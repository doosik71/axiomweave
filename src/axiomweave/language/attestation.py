"""External verification attestations (`EXTERNAL_VERIFIED`, M15a, README §7).

An attestation file (`.axwa`) records that a theorem was checked in an external verifier
(such as Lean 4) without modifying any `.axwp` certificate or declaration hash.
"""

import hashlib
import json
import re
import shutil
import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING, Any

from axiomweave.kernel.certificate import canonical_json

if TYPE_CHECKING:
    from axiomweave.language.theory import Theorem

ATTESTATION_FORMAT = "axiomweave-attestation"
ATTESTATION_VERSION = 1

_SHA256_RE = re.compile(r"^sha256:[0-9a-f]{64}$")
_AXIOMS_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")


def statement_hash(theorem: "Theorem") -> str:
    """Cryptographic hash binding an attestation to a theorem's name and statement."""
    payload: dict[str, Any] = {
        "name": theorem.name,
        "sort_params": [p.name for p in theorem.sort_params],
        "statement": theorem.statement.to_json(),
    }
    digest = hashlib.sha256(canonical_json(payload)).hexdigest()
    return f"sha256:{digest}"


@dataclass(frozen=True)
class Attestation:
    """Out-of-band record of an external verification (never stored in `.axwp`)."""

    theorem: str
    statement_hash: str
    verifier: str
    verifier_version: str
    source_file: str
    source_sha256: str
    axioms: tuple[str, ...] = ()

    def to_json(self) -> dict[str, Any]:
        return {
            "format": ATTESTATION_FORMAT,
            "format_version": ATTESTATION_VERSION,
            "theorem": self.theorem,
            "statement_hash": self.statement_hash,
            "verifier": self.verifier,
            "verifier_version": self.verifier_version,
            "source_file": self.source_file,
            "source_sha256": self.source_sha256,
            "axioms": list(self.axioms),
        }

    @classmethod
    def from_json(cls, raw: dict[str, Any]) -> "Attestation":
        if not isinstance(raw, dict):
            raise TypeError("attestation must be a JSON object")
        if raw.get("format") != ATTESTATION_FORMAT:
            raise ValueError(f"unsupported attestation format: {raw.get('format')!r}")
        if raw.get("format_version") != ATTESTATION_VERSION:
            raise ValueError(
                f"unsupported attestation format_version: {raw.get('format_version')!r}"
            )
        for field in (
            "theorem",
            "statement_hash",
            "verifier",
            "verifier_version",
            "source_file",
            "source_sha256",
        ):
            val = raw.get(field)
            if not isinstance(val, str) or not val:
                raise ValueError(f"attestation field {field!r} must be a non-empty string")
        if not _SHA256_RE.match(raw["statement_hash"]):
            raise ValueError(f"invalid statement_hash: {raw['statement_hash']!r}")
        if not _SHA256_RE.match(raw["source_sha256"]):
            raise ValueError(f"invalid source_sha256: {raw['source_sha256']!r}")
        axioms_raw = raw.get("axioms", [])
        if not isinstance(axioms_raw, list) or not all(isinstance(a, str) for a in axioms_raw):
            raise ValueError("attestation field 'axioms' must be a list of strings")
        return cls(
            theorem=raw["theorem"],
            statement_hash=raw["statement_hash"],
            verifier=raw["verifier"],
            verifier_version=raw["verifier_version"],
            source_file=raw["source_file"],
            source_sha256=raw["source_sha256"],
            axioms=tuple(sorted(set(axioms_raw))),
        )


def save_attestation(attestation: Attestation, path: Path) -> None:
    """Write an attestation to a `.axwa` JSON file."""
    path.write_text(json.dumps(attestation.to_json(), indent=2) + "\n", encoding="utf-8")


def load_attestation(path: Path) -> Attestation:
    """Read and validate an attestation from a `.axwa` JSON file."""
    raw = json.loads(path.read_text(encoding="utf-8"))
    return Attestation.from_json(raw)


def _parse_lean_axioms(stdout: str) -> tuple[str, ...]:
    found: set[str] = set()
    for match in _AXIOMS_RE.finditer(stdout):
        for item in match.group(1).split(","):
            name = item.strip()
            if name:
                found.add(name)
    return tuple(sorted(found))


def attest_lean(
    theorem: "Theorem",
    lean_file: Path,
    *,
    lean_bin: str | None = None,
) -> Attestation:
    """Run Lean on `lean_file` and build an `Attestation` bound to `theorem`."""
    exe = lean_bin or shutil.which("lean")
    if exe is None:
        raise RuntimeError("lean executable not found on PATH")
    ver_proc = subprocess.run([exe, "--version"], capture_output=True, text=True, check=False)
    if ver_proc.returncode != 0:
        raise RuntimeError(f"lean --version failed: {ver_proc.stderr.strip()}")
    version = ver_proc.stdout.strip().splitlines()[0] if ver_proc.stdout.strip() else "unknown"
    check_proc = subprocess.run([exe, str(lean_file)], capture_output=True, text=True, check=False)
    if check_proc.returncode != 0:
        raise RuntimeError(
            f"lean rejected {lean_file}: {(check_proc.stdout + check_proc.stderr).strip()}"
        )
    digest = hashlib.sha256(lean_file.read_bytes()).hexdigest()
    axioms = _parse_lean_axioms(check_proc.stdout)
    return Attestation(
        theorem=theorem.name,
        statement_hash=statement_hash(theorem),
        verifier="lean",
        verifier_version=version,
        source_file=lean_file.name,
        source_sha256=f"sha256:{digest}",
        axioms=axioms,
    )
