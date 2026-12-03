"""The Lean source guard must not hide tokens after nested comments or strings."""

from tools.check_metatheory import FORBIDDEN, source_tokens


def test_comments_and_strings_do_not_count_as_proof_bypasses() -> None:
    source = r"""
/- Explain sorry and axiom. /- Nested unsafe example. -/ Still a comment. -/
-- admit
def label := "sorry \" partial axiom"
theorem valid : True := True.intro
"""
    assert not (source_tokens(source) & FORBIDDEN)


def test_real_tokens_after_comments_and_strings_are_checked() -> None:
    source = r"""
/- outer /- inner -/ outer -/ axiom forged : False
def label := "escaped \" string" -- a comment
theorem unfinished : False := by sorry
partial def loop : Nat := loop
def bypass := Lean.ofReduceBool
"""
    assert {"axiom", "sorry", "partial", "ofReduceBool"} <= source_tokens(source) & FORBIDDEN
