"""Build and audit the M15d Lean metatheory, including rejection probes.

Run with: uv run python tools/check_metatheory.py
Only the standard library and the pinned Lean toolchain are needed.
"""

from __future__ import annotations

import argparse
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT / "formal/axiomcore"
FORBIDDEN = {
    "sorry",
    "sorryAx",
    "admit",
    "axiom",
    "unsafe",
    "partial",
    "native_decide",
    "ofReduceBool",
    "implemented_by",
    "extern",
    "skipKernelTC",
}


def source_tokens(text: str) -> set[str]:
    """Ignore Lean strings and nested comments before checking source keywords."""
    out = []
    i = 0
    depth = 0
    quoted = False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
        elif quoted:
            if text[i] == "\\":
                i += 2
            else:
                if text[i] == '"':
                    quoted = False
                i += 1
        elif text.startswith("--", i):
            i = text.find("\n", i)
            if i < 0:
                break
        elif text.startswith("/-", i):
            depth = 1
            i += 2
            out.append(" ")
        elif text[i] == '"':
            quoted = True
            i += 1
            out.append(" ")
        else:
            out.append(text[i])
            i += 1
    return {
        token.rsplit(".", 1)[-1] for token in re.findall(r"[A-Za-z_][A-Za-z0-9_.]*", "".join(out))
    }


def invoke(args: list[str], *, expected_error: str | None = None) -> None:
    p = subprocess.run(
        args,
        cwd=PROJECT,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=180,
        check=False,
    )
    output = p.stdout + p.stderr
    if expected_error is None:
        print(output, end="", flush=True)
        if p.returncode:
            raise SystemExit(p.returncode)
    elif p.returncode == 0 or expected_error not in output:
        raise AssertionError(f"Rejection probe failed: {args}\n{output}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake", help="Lake executable")
    args = parser.parse_args()
    sources = sorted((PROJECT / "AxiomCore").glob("*.lean")) + [
        PROJECT / "AxiomCore.lean",
        PROJECT / "Audit.lean",
    ]
    for path in sources:
        bad = source_tokens(path.read_text(encoding="utf-8")) & FORBIDDEN
        if bad:
            raise AssertionError(f"Forbidden metatheory source tokens in {path}: {sorted(bad)}")
    print(f"Checked {len(sources)} source files for proof and termination bypasses.", flush=True)
    invoke([args.lake, "build"])
    invoke([args.lake, "env", "lean", "-DwarningAsError=true", "Audit.lean"])

    output = ROOT / "build/m15d"
    output.mkdir(parents=True, exist_ok=True)
    audit = (PROJECT / "Audit.lean").read_text(encoding="utf-8")
    probes = [
        (
            "unfinished",
            "import AxiomCore\nexample : False := by sorry\n",
            "declaration uses `sorry`",
        ),
        (
            "incorrect",
            "import AxiomCore\nexample : False := by exact True.intro\n",
            "Type mismatch",
        ),
        (
            "extra_axiom",
            audit.replace(
                "open Lean Elab Command in",
                "namespace AxiomCore.Probe\naxiom forged : False\nend AxiomCore.Probe\n\nopen Lean Elab Command in",
            ),
            "user axiom in metatheory",
        ),
    ]
    for name, source, error in probes:
        path = output / f"{name}.lean"
        path.write_text(source, encoding="utf-8")
        invoke([args.lake, "env", "lean", "-DwarningAsError=true", str(path)], expected_error=error)
    print(
        f"Passed {len(probes)} rejection probes: unfinished proof, incorrect proof, extra axiom.",
        flush=True,
    )


if __name__ == "__main__":
    main()
