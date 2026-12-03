"""Repository-wide test options."""

from pathlib import Path

import pytest


def pytest_addoption(parser: pytest.Parser) -> None:
    parser.addoption("--rust-verifier", type=Path, help="Replay default-limit inputs in axw-check")
