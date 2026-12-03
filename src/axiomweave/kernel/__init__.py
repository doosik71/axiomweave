"""AxiomCore: the trusted L0–L4 proof-checking kernel (docs/kernel-spec.md).

This package may import only the Python standard library and its own modules.
"""

from axiomweave.kernel.axioms import EXTENSIONAL_AXIOMS, STANDARD_AXIOMS
from axiomweave.kernel.certificate import (
    DEFAULT_LIMITS,
    Limits,
    bundle_hash,
    canonical_json,
    declaration_hash,
    load_bundle,
)
from axiomweave.kernel.checker import (
    ACCEPTED,
    REJECTED,
    VERIFIED,
    DeclarationResult,
    KernelReport,
    check_bundle,
)
from axiomweave.kernel.errors import Diagnostic
from axiomweave.kernel.isolated import check_bundle_isolated

__all__ = [
    "ACCEPTED",
    "DEFAULT_LIMITS",
    "EXTENSIONAL_AXIOMS",
    "REJECTED",
    "STANDARD_AXIOMS",
    "VERIFIED",
    "DeclarationResult",
    "Diagnostic",
    "KernelReport",
    "Limits",
    "bundle_hash",
    "canonical_json",
    "check_bundle",
    "check_bundle_isolated",
    "declaration_hash",
    "load_bundle",
]
