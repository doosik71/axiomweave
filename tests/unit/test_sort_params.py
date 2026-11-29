"""Sort parameters in the DSL (fragment L2S, language-spec §15)."""

import json
import tempfile
from collections.abc import Callable
from pathlib import Path

import pytest

from axiomweave import (
    AxwTypeError,
    Eq,
    ForAll,
    ProofContext,
    Prop,
    SortParam,
    Status,
    Theory,
    Var,
)
from axiomweave.kernel import STANDARD_AXIOMS, check_bundle
from axiomweave.lib.logic.classical import classical, em

A, B = SortParam("A"), SortParam("B")
x, y = Var("x", A), Var("y", A)


def symm(s: object) -> Prop:
    a, b = Var("a", s), Var("b", s)  # type: ignore[arg-type]
    return ForAll([a, b], Eq(a, b) >> Eq(b, a))


def theory_with_symm(name: str = "demo.poly") -> tuple[Theory, object]:
    thy = Theory(name, imports=[classical])

    @thy.theorem
    def eq_symm() -> Prop:
        return symm(A)

    @thy.proof(eq_symm)
    def _(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.intro()
        ctx.exact(ctx.symm(ctx.intro()))

    return thy, eq_symm


def add(thy: Theory, name: str, statement: Prop, body: Callable[[ProofContext], None]) -> None:
    def function() -> Prop:
        return statement

    function.__name__ = name
    thy.proof(thy.theorem(function))(body)


def certificate(thy: Theory) -> dict[str, object]:
    with tempfile.TemporaryDirectory() as tmp:
        data: dict[str, object] = json.loads(thy.export(Path(tmp) / "b.axwp").read_text("utf-8"))
    return data


def test_polymorphic_theorem_at_two_sorts() -> None:
    thy, eq_symm = theory_with_symm()
    U, V = thy.sort("U"), thy.sort("V")
    add(thy, "u_symm", symm(U), lambda ctx: ctx.exact(ctx.thm(eq_symm, sorts={A: U})))
    add(thy, "v_symm", symm(V), lambda ctx: ctx.exact(ctx.thm(eq_symm, sorts={"A": V})))
    report = thy.check()
    assert report.ok, str(report)
    bundle = certificate(thy)
    assert bundle["fragment"] == "L2S"
    decls = {d["name"]: d for d in bundle["declarations"]}  # type: ignore[union-attr]
    assert decls["demo.poly.eq_symm"]["sort_params"] == ["A"]
    assert "sort_params" not in decls["demo.poly.u_symm"]
    assert decls["demo.poly.u_symm"]["proof"]["sorts"] == {"A": "demo.poly.U"}
    assert decls["classical.em"]["hash"] == STANDARD_AXIOMS["classical.em"]  # unchanged
    with tempfile.TemporaryDirectory() as tmp:
        data = thy.export(Path(tmp) / "b.axwp").read_bytes()
    assert check_bundle(data, STANDARD_AXIOMS).ok


def test_parameters_pass_through_and_schemas() -> None:
    thy, eq_symm = theory_with_symm()
    U = thy.sort("U")
    add(thy, "again", symm(B), lambda ctx: ctx.exact(ctx.thm(eq_symm, sorts={A: B})))
    P = Prop.symbol("P", A)

    @thy.theorem
    def lem() -> Prop:
        return ForAll(x, P(x) | ~P(x))

    @thy.proof(lem)
    def _(ctx: ProofContext) -> None:
        v = ctx.intro()
        ctx.exact(ctx.thm(em, {Prop.symbol("P"): P(v)}))

    u = Var("u", U)
    add(
        thy,
        "lem_u",
        ForAll(u, Eq(u, u) | ~Eq(u, u)),
        lambda ctx: ctx.exact(ctx.thm(lem, {Prop.symbol("P", U): ((u,), Eq(u, u))}, sorts={A: U})),
    )
    report = thy.check()
    assert report.ok, str(report)
    assert report.results[-1].axioms == {"classical.em"}


def test_sort_arguments_are_checked() -> None:
    thy, eq_symm = theory_with_symm()
    U = thy.sort("U")
    errors: list[str] = []

    def body(ctx: ProofContext) -> None:
        for sorts in (None, {A: U, B: U}, {A: B}, {A: "U"}):
            try:
                ctx.thm(eq_symm, sorts=sorts)  # type: ignore[arg-type]
            except Exception as exc:  # noqa: BLE001 - recorded and asserted below
                errors.append(str(exc))
        ctx.exact(ctx.thm(eq_symm, sorts={A: U}))

    add(thy, "u_symm", symm(U), body)
    assert thy.check().ok
    assert "takes sort parameters: A; got []" in errors[0]
    assert "got ['A', 'B']" in errors[1]
    assert "B is not a parameter of this theorem" in errors[2]
    assert "sorts maps sort parameters to sorts" in errors[3]


def test_parameter_sorts_are_not_declared_sorts() -> None:
    thy = Theory("demo.poly")
    U = thy.sort("U")
    even = thy.const("Even", [U], Prop)
    with pytest.raises(AxwTypeError):
        even(x)  # x : A, but Even expects U
    with pytest.raises(AxwTypeError):
        SortParam("not.a.name")
    assert SortParam("A") == A and SortParam("A").name == "A"


def test_wrong_instance_is_rejected() -> None:
    thy, eq_symm = theory_with_symm()
    U, V = thy.sort("U"), thy.sort("V")
    add(thy, "wrong", symm(V), lambda ctx: ctx.exact(ctx.thm(eq_symm, sorts={A: U})))
    result = thy.check().results[-1]
    assert result.status is Status.REJECTED
    assert "exact" in str(result.diagnostics[0])


def test_search_and_prove_skip_schemas() -> None:
    thy, _ = theory_with_symm()
    U = thy.sort("U")
    seen: list[object] = []

    def body(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.intro()
        seen.append([r.name for r in ctx.search()])
        ctx.exact(ctx.symm(ctx.intro()))

    add(thy, "u_symm", symm(U), body)
    assert thy.check().ok
    assert "demo.poly.eq_symm" not in seen[0]
