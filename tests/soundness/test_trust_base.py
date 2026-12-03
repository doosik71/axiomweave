"""Soundness and trust-base tests for M15a (README §7, docs/trust-base.md):
- Process-isolated verification (`Theory.check(isolated=True)`, `axw check --isolated`)
- Immunity of isolated verification to in-process kernel monkey-patching
- `EXTERNAL_VERIFIED` attestation files (`.axwa`), propagation, and `.axwp` isolation
- Kernel size ceiling and zero third-party import check
"""

import ast
import json
import shutil
import sys
from pathlib import Path

import pytest

from axiomweave import (
    EXTENSIONAL_AXIOMS,
    STANDARD_AXIOMS,
    Attestation,
    DeclarationError,
    Implies,
    Prop,
    Status,
    Theory,
    attest_lean,
    load_attestation,
    save_attestation,
    statement_hash,
)
from axiomweave.cli import main as cli_main
from axiomweave.kernel import (
    VERIFIED,
    DeclarationResult,
    KernelReport,
    canonical_json,
    check_bundle,
    check_bundle_isolated,
)
from axiomweave.kernel import checker as kernel_checker
from axiomweave.language import theory as theory_mod
from axiomweave.language.proof import ProofContext
from axiomweave.lib.data.option import option


def test_isolated_check_matches_in_process_on_l0_and_l5() -> None:
    thy = Theory("demo.iso")
    P = Prop.symbol("P")

    @thy.theorem
    def id_p() -> Prop:
        return P >> P

    @thy.proof(id_p)
    def _(ctx: ProofContext) -> None:
        ctx.exact(ctx.intro())

    r_direct = thy.check()
    r_iso = thy.check(isolated=True)
    assert r_direct.ok and r_iso.ok
    assert r_direct.results == r_iso.results

    # Also works on L5 with extensional policy
    r_opt = option.check(allowed_axioms=EXTENSIONAL_AXIOMS, isolated=True)
    assert r_opt.ok
    assert option._fragment == "L5"


def test_isolated_verification_resists_in_process_kernel_monkeypatch(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Mutating in-process kernel objects cannot forge a VERIFIED verdict under isolated=True."""
    thy = Theory("demo.tamper")
    P, Q = Prop.symbol("P"), Prop.symbol("Q")

    @thy.theorem
    def bogus() -> Prop:
        return P >> Q

    @thy.proof(bogus)
    def _(ctx: ProofContext) -> None:
        # Attempt to forge VERIFIED by monkey-patching in-process check_bundle
        fake_report = KernelReport(
            True, None, (DeclarationResult("demo.tamper.bogus", "theorem", VERIFIED, None, ()),)
        )
        monkeypatch.setattr(kernel_checker, "check_bundle", lambda *a, **k: fake_report)
        monkeypatch.setattr(theory_mod, "check_bundle", lambda *a, **k: fake_report)
        ctx.exact(ctx.intro())  # wrong proof: P does not prove Q

    # Even with an invalid certificate sent directly to check_bundle_isolated after monkeypatch:
    bad_bundle = canonical_json(
        {
            "format": "axiomweave-certificate",
            "format_version": 1,
            "fragment": "L0",
            "declarations": [],
            "bundle_hash": "sha256:" + "0" * 64,
        }
    )
    fake_ok = KernelReport(True, None, ())
    monkeypatch.setattr(kernel_checker, "check_bundle", lambda *a, **k: fake_ok)
    # In-process check_bundle is compromised, but isolated subprocess still rejects!
    assert kernel_checker.check_bundle(bad_bundle, STANDARD_AXIOMS).ok is True
    assert check_bundle_isolated(bad_bundle, STANDARD_AXIOMS).ok is False

    # And Theory.check(isolated=True) rejects the bogus proof even though proof code monkey-patched
    report = thy.check(isolated=True)
    assert not report.ok
    assert report.results[0].status is Status.REJECTED


def test_cli_check_isolated(capsys: pytest.CaptureFixture[str]) -> None:
    example = Path(__file__).resolve().parents[2] / "examples" / "logic" / "implication.py"
    code = cli_main(["check", "--isolated", str(example)])
    assert code == 0
    out = capsys.readouterr().out
    assert "VERIFIED" in out

    code_json = cli_main(["check", "--isolated", "--json", str(example)])
    assert code_json == 0
    data = json.loads(capsys.readouterr().out)
    assert data["error"] is None
    assert data["theories"]
    assert all(t["status"] == "VERIFIED" for t in data["theories"][0]["theorems"])


def test_external_verified_attestation_and_propagation(tmp_path: Path) -> None:
    P, Q, R = Prop.symbol("P"), Prop.symbol("Q"), Prop.symbol("R")

    t1 = Theory("ext.base")

    @t1.theorem
    def ext_lemma() -> Prop:
        return P >> Q

    @t1.theorem
    def pure_lemma() -> Prop:
        return P >> P

    @t1.proof(pure_lemma)
    def _(ctx: ProofContext) -> None:
        ctx.exact(ctx.intro())

    att = Attestation(
        theorem="ext.base.ext_lemma",
        statement_hash=statement_hash(ext_lemma),
        verifier="lean",
        verifier_version="Lean (version 4.36.0)",
        source_file="ext_lemma.lean",
        source_sha256="sha256:" + "a" * 64,
        axioms=("propext",),
    )
    att_path = tmp_path / "ext_lemma.axwa"
    save_attestation(att, att_path)
    loaded = load_attestation(att_path)
    assert loaded == att

    # Mismatched statement hash or theorem name is rejected
    bad_att = Attestation(
        theorem="ext.base.ext_lemma",
        statement_hash="sha256:" + "0" * 64,
        verifier="lean",
        verifier_version="Lean 4.36.0",
        source_file="ext_lemma.lean",
        source_sha256="sha256:" + "a" * 64,
    )
    with pytest.raises(DeclarationError, match="statement_hash mismatch"):
        t1.attest(ext_lemma, bad_att)

    t1.attest(ext_lemma, att_path)

    # Downstream theory referencing ext_lemma directly and transitively
    t2 = Theory("ext.user", imports=[t1])

    @t2.theorem
    def direct_dep() -> Prop:
        return Implies(Q >> R, P >> R)

    @t2.proof(direct_dep)
    def _(ctx: ProofContext) -> None:
        hqr = ctx.intro()
        hp = ctx.intro()
        hq = ctx.mp(ctx.thm(ext_lemma), hp)
        ctx.exact(ctx.mp(hqr, hq))

    @t2.theorem
    def transitive_dep() -> Prop:
        return Implies(Q >> R, P >> R)

    @t2.proof(transitive_dep)
    def _(ctx: ProofContext) -> None:
        ctx.exact(ctx.thm(direct_dep))

    @t2.theorem
    def independent_thm() -> Prop:
        return R >> R

    @t2.proof(independent_thm)
    def _(ctx: ProofContext) -> None:
        ctx.exact(ctx.intro())

    @t2.theorem
    def broken_dep() -> Prop:
        return P >> R

    @t2.proof(broken_dep)
    def _(ctx: ProofContext) -> None:
        hp = ctx.intro()
        ctx.exact(ctx.mp(ctx.thm(ext_lemma), hp))  # Q != R

    for iso in (False, True):
        report = t2.check(isolated=iso)
        assert not report.ok  # EXTERNAL_VERIFIED and REJECTED are never ok
        by_name = {r.name: r for r in report.results}

        assert by_name["ext.base.pure_lemma"].status is Status.VERIFIED
        assert by_name["ext.base.pure_lemma"].external == frozenset()

        assert by_name["ext.user.independent_thm"].status is Status.VERIFIED
        assert by_name["ext.user.independent_thm"].external == frozenset()

        assert by_name["ext.base.ext_lemma"].status is Status.EXTERNAL_VERIFIED
        assert by_name["ext.base.ext_lemma"].external == frozenset({"ext.base.ext_lemma"})

        assert by_name["ext.user.direct_dep"].status is Status.EXTERNAL_VERIFIED
        assert by_name["ext.user.direct_dep"].external == frozenset({"ext.base.ext_lemma"})

        assert by_name["ext.user.transitive_dep"].status is Status.EXTERNAL_VERIFIED
        assert by_name["ext.user.transitive_dep"].external == frozenset({"ext.base.ext_lemma"})

        assert by_name["ext.user.broken_dep"].status is Status.REJECTED

    # Exported .axwp certificate contains ONLY kernel-VERIFIED theorems
    cert_path = t2.export(tmp_path / "ext_user.axwp")
    exported_bytes = cert_path.read_bytes()
    exported_json = json.loads(exported_bytes.decode("utf-8"))
    exported_names = {d["name"] for d in exported_json["declarations"]}
    assert "ext.base.pure_lemma" in exported_names
    assert "ext.user.independent_thm" in exported_names
    assert "ext.base.ext_lemma" not in exported_names
    assert "ext.user.direct_dep" not in exported_names
    assert "ext.user.transitive_dep" not in exported_names
    assert check_bundle(exported_bytes, STANDARD_AXIOMS).ok


def test_attest_lean_real_file(tmp_path: Path) -> None:
    if shutil.which("lean") is None:
        pytest.skip("lean is not installed")
    thy = Theory("demo.lean_att")
    P = Prop.symbol("P")

    @thy.theorem
    def id_p() -> Prop:
        return P >> P

    lean_file = tmp_path / "id_p.lean"
    lean_file.write_text(
        "theorem id_p (P : Prop) : P → P := fun h => h\n#print axioms id_p\n",
        encoding="utf-8",
    )
    att = attest_lean(id_p, lean_file)
    assert att.verifier == "lean"
    assert "4." in att.verifier_version
    assert att.statement_hash == statement_hash(id_p)
    thy.attest(id_p, att)
    report = thy.check()
    assert not report.ok
    assert report.results[0].status is Status.EXTERNAL_VERIFIED
    assert report.results[0].external == frozenset({"demo.lean_att.id_p"})


def test_kernel_size_ceiling_and_stdlib_only_imports() -> None:
    """Enforce docs/trust-base.md §2: kernel size ceilings and zero third-party imports."""
    kernel_dir = Path(__file__).resolve().parents[2] / "src" / "axiomweave" / "kernel"
    core_files = {"errors.py", "axioms.py", "certificate.py", "rules.py", "checker.py"}
    core_lines = 0
    total_lines = 0
    stdlib = sys.stdlib_module_names

    for py_file in sorted(kernel_dir.glob("*.py")):
        text = py_file.read_text(encoding="utf-8")
        lines = len(text.splitlines())
        total_lines += lines
        if py_file.name in core_files:
            core_lines += lines
        tree = ast.parse(text, filename=str(py_file))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    top = alias.name.split(".")[0]
                    assert top in stdlib or alias.name.startswith("axiomweave.kernel"), (
                        f"{py_file.name} imports non-stdlib module {alias.name!r}"
                    )
            elif isinstance(node, ast.ImportFrom) and node.module is not None:
                top = node.module.split(".")[0]
                assert top in stdlib or node.module.startswith("axiomweave.kernel"), (
                    f"{py_file.name} imports from non-stdlib module {node.module!r}"
                )

    assert core_lines <= 3500, f"core kernel lines {core_lines} exceeded 3500 ceiling"
    assert total_lines <= 4000, f"total kernel lines {total_lines} exceeded 4000 ceiling"
