"""The polymorphic standard theory `predicate` (language-spec §10.3)."""

import json
import tempfile
from pathlib import Path

from axiomweave import Eq, ForAll, ProofContext, Prop, Status, Theorem, Theory, Var
from axiomweave.kernel import STANDARD_AXIOMS, check_bundle
from axiomweave.lib.logic.predicate import (
    A,
    B,
    all_comm,
    eq_subst,
    eq_symm,
    eq_trans,
    predicate,
)

EXPECTED = [
    "eq_refl",
    "eq_symm",
    "eq_trans",
    "eq_subst",
    "all_and",
    "ex_or",
    "all_imp",
    "ex_imp",
    "all_comm",
    "ex_comm",
    "ex_all_comm",
    "not_ex",
    "ex_not",
]


def test_library_verifies_without_axioms() -> None:
    report = predicate.check()
    assert report.ok, str(report)
    assert [r.name for r in report.results] == [f"predicate.{n}" for n in EXPECTED]
    assert all(r.axioms == set() for r in report.results)
    theorems = [d for d in predicate.environment() if isinstance(d, Theorem)]
    assert all(t.statement.sort_params() for t in theorems)  # every law is a sort schema
    assert all_comm.statement.sort_params() == (A, B)
    with tempfile.TemporaryDirectory() as tmp:
        data = predicate.export(Path(tmp) / "predicate.axwp").read_bytes()
    assert json.loads(data)["fragment"] == "L2S"
    assert check_bundle(data, STANDARD_AXIOMS).ok


def test_laws_used_at_concrete_sorts() -> None:
    thy = Theory("demo.pred", imports=[predicate])
    U, V = thy.sort("U"), thy.sort("V")
    f = thy.const("f", [U], V)
    a, b, c = Var("a", U), Var("b", U), Var("c", U)

    @thy.theorem
    def trans_u() -> Prop:
        return ForAll([a, b, c], (Eq(a, b) & Eq(b, c)) >> Eq(a, c))

    @thy.proof(trans_u)
    def _(ctx: ProofContext) -> None:
        a1, b1, c1 = ctx.intro(), ctx.intro(), ctx.intro()
        h = ctx.intro()
        law = ctx.spec(ctx.thm(eq_trans), a1, b1, c1)  # sorts inferred from the terms
        ctx.exact(ctx.mp(ctx.mp(law, ctx.and_left(h)), ctx.and_right(h)))

    @thy.theorem
    def congr_f() -> Prop:
        return ForAll([a, b], Eq(a, b) >> Eq(f(a), f(b)))

    @thy.proof(congr_f)
    def _(ctx: ProofContext) -> None:
        a1, b1 = ctx.intro(), ctx.intro()
        h = ctx.intro()
        P = Prop.symbol("P", U)
        t = Var("t", U)  # the predicate's parameter, distinct from a1 and b1
        leibniz = ctx.thm(eq_subst, {P: ((t,), Eq(f(a1), f(t)))})  # A = U from the key
        ctx.exact(ctx.mp(ctx.mp(ctx.spec(leibniz, a1, b1), h), ctx.refl(f(a1))))

    v = Var("v", V)
    R = Prop.symbol("R", U, V)
    Rel = thy.const("Rel", [U, V], Prop)

    @thy.theorem
    def swap() -> Prop:
        return ForAll(a, ForAll(v, Rel(a, v))) >> ForAll(v, ForAll(a, Rel(a, v)))

    @thy.proof(swap)
    def _(ctx: ProofContext) -> None:
        ctx.exact(ctx.thm(all_comm, {R: ((a, v), Rel(a, v))}))  # A = U, B = V from the key

    report = thy.check()
    assert report.ok, str(report)


def test_search_finds_library_laws() -> None:
    thy = Theory("demo.pred.search", imports=[predicate])
    U = thy.sort("U")
    a, b = Var("a", U), Var("b", U)
    found: list[str] = []

    @thy.theorem
    def t() -> Prop:
        return ForAll([a, b], Eq(a, b) >> Eq(b, a))

    @thy.proof(t)
    def _(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.intro()
        h = ctx.intro()
        results = ctx.search()
        found.extend(r.code for r in results)
        ctx.apply(results[0].fact)
        ctx.exact(h)

    report = thy.check()
    assert report.ok, str(report)
    assert found[0].startswith("ctx.spec(ctx.thm(eq_symm, sorts={A: U})")
    assert report.results[-1].status is Status.VERIFIED
    assert eq_symm.name == "predicate.eq_symm"
