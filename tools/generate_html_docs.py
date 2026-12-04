"""Export docs notebooks without executing cells.

Run ``uv run python tools/generate_html_docs.py`` from the repository root.
Each notebook is exported to its parent's __html directory; an HTML file whose
modification time is at least as recent as the notebook is skipped.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from nbconvert import HTMLExporter

DOCS_DIR = Path(__file__).resolve().parents[1] / "docs"


def generate_html_docs(docs_dir: Path) -> int:
    """Export missing or outdated HTML files, returning a process exit code."""
    if not docs_dir.is_dir():
        print(f"ERROR: Documentation directory does not exist: {docs_dir}", file=sys.stderr)
        return 1

    exporter = HTMLExporter()
    generated = skipped = failed = 0
    for notebook in sorted(docs_dir.rglob("*.ipynb")):
        if {"__html", ".ipynb_checkpoints"}.intersection(notebook.relative_to(docs_dir).parts):
            continue
        output = notebook.parent / "__html" / f"{notebook.stem}.html"
        try:
            if output.is_file() and output.stat().st_mtime_ns >= notebook.stat().st_mtime_ns:
                print(f"SKIP: {notebook}")
                skipped += 1
                continue

            html, _ = exporter.from_filename(str(notebook))
            output.parent.mkdir(exist_ok=True)
            output.write_text(html, encoding="utf-8")
            print(f"HTML: {output}")
            generated += 1
        except Exception as exc:  # noqa: BLE001 -- one failed notebook must not stop the rest
            print(f"ERROR: {notebook}: {exc}", file=sys.stderr)
            failed += 1

    print(f"Generated: {generated}, skipped: {skipped}, failed: {failed}")
    return 1 if failed else 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "docs_dir", nargs="?", type=Path, default=DOCS_DIR, help="Notebook root (default: docs)"
    )
    args = parser.parse_args()
    return generate_html_docs(args.docs_dir.resolve())


if __name__ == "__main__":
    raise SystemExit(main())
