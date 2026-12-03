"""Opt-in cross-language replay of existing soundness certificate inputs."""

import functools
from pathlib import Path

import pytest

from axiomweave.kernel import DEFAULT_LIMITS


@pytest.fixture(autouse=True)
def replay_in_rust(request: pytest.FixtureRequest, monkeypatch: pytest.MonkeyPatch) -> None:
    binary = request.config.getoption("--rust-verifier")
    if binary is None or request.module.__name__.endswith("test_trust_base"):
        return
    from tools.rust_differential import compare

    original = getattr(request.module, "check_bundle", None)
    if original is None:
        return
    counter = 0

    @functools.wraps(original)
    def checked(data, policy, limits=DEFAULT_LIMITS):
        nonlocal counter
        if not isinstance(data, bytes) or limits != DEFAULT_LIMITS:
            return original(data, policy, limits)
        counter += 1
        return compare(
            binary.resolve(),
            data,
            dict(policy),
            Path("build/m15c/soundness"),
            f"{request.node.name}-{counter}",
        )

    monkeypatch.setattr(request.module, "check_bundle", checked)
