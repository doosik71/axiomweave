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
        for sorts in ({A: U, B: U}, {A: B}, {A: "U"}):
            try:
                ctx.thm(eq_symm, sorts=sorts)
            except Exception as exc:  # noqa: BLE001 - recorded and asserted below
                errors.append(str(exc))
        ctx.exact(ctx.thm(eq_symm, sorts={A: U}))

    add(thy, "u_symm", symm(U), body)
    assert thy.check().ok
    assert "takes sort parameters: A; got ['A', 'B']" in errors[0]
    assert "B is not a parameter of this theorem" in errors[1]
    assert "sorts maps sort parameters to sorts" in errors[2]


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


# --- inference of sort arguments (language-spec §15.7) -----------------------------------


def refl_all(s: object) -> Prop:
    v = Var("v", s)  # type: ignore[arg-type]
    return ForAll(v, Eq(v, v))


def test_exact_apply_spec_and_mp_infer_sorts() -> None:
    thy, eq_symm = theory_with_symm()
    U = thy.sort("U")

    @thy.theorem
    def imp_id() -> Prop:  # (∀v:A. v = v) → (∀v:A. v = v)
        return refl_all(A) >> refl_all(A)

    @thy.proof(imp_id)
    def _(ctx: ProofContext) -> None:
        ctx.auto()

    add(thy, "by_exact", symm(U), lambda ctx: ctx.exact(ctx.thm(eq_symm)))

    def by_spec(ctx: ProofContext) -> None:
        x1, x2 = ctx.intro(), ctx.intro()
        ctx.exact(ctx.spec(ctx.thm(eq_symm), x1, x2))

    add(thy, "by_spec", symm(U), by_spec)

    def by_mp(ctx: ProofContext) -> None:
        refl = ctx.have(refl_all(U))
        with ctx.focus():
            ctx.intro()
            ctx.rfl()
        ctx.exact(ctx.mp(ctx.thm(imp_id), refl))

    add(thy, "by_mp", refl_all(U), by_mp)

    def by_apply(ctx: ProofContext) -> None:
        ctx.apply(ctx.thm(imp_id))  # leaves ∀v:U. v = v
        ctx.intro()
        ctx.rfl()

    add(thy, "by_apply", refl_all(U), by_apply)
    report = thy.check()
    assert report.ok, str(report)


def test_sorts_inferred_from_substitution_keys() -> None:
    thy = Theory("demo.poly.subst")
    U = thy.sort("U")
    P = Prop.symbol("P", A)

    @thy.theorem
    def keep() -> Prop:  # (∀x:A. P(x)) → (∀x:A. P(x))
        return ForAll(x, P(x)) >> ForAll(x, P(x))

    @thy.proof(keep)
    def _(ctx: ProofContext) -> None:
        ctx.auto()

    u = Var("u", U)
    add(
        thy,
        "keep_u",
        refl_all(U) >> refl_all(U),
        lambda ctx: ctx.exact(ctx.thm(keep, {Prop.symbol("P", U): ((u,), Eq(u, u))})),
    )
    report = thy.check()
    assert report.ok, str(report)


def test_undetermined_sorts_are_reported() -> None:
    thy, eq_symm = theory_with_symm()
    U = thy.sort("U")
    errors: list[str] = []

    def body(ctx: ProofContext) -> None:
        schema = ctx.thm(eq_symm)
        assert "undetermined" in str(schema)
        for attempt in (lambda: ctx.auto(using=[schema]), lambda: ctx.symm(schema)):
            try:
                attempt()
            except Exception as exc:  # noqa: BLE001 - recorded and asserted below
                errors.append(str(exc))
        ctx.exact(schema)

    add(thy, "u_symm", symm(U), body)
    assert thy.check().ok
    assert all("cannot be determined here; give sorts=" in e for e in errors) and len(errors) == 2


def test_search_finds_schema_instances() -> None:
    thy, _ = theory_with_symm()
    U = thy.sort("U")
    seen: list[object] = []

    def body(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.intro()
        h = ctx.intro()
        results = ctx.search()
        seen.append(results)
        top = results[0]
        assert top.premises == (h.prop,)
        ctx.apply(top.fact)
        ctx.exact(h)

    add(thy, "u_symm", symm(U), body)
    assert thy.check().ok
    top = seen[0][0]  # type: ignore[index]
    assert top.name == "demo.poly.eq_symm"
    assert "sorts={A: U}" in top.code


def test_prove_instantiates_schemas_at_goal_sorts() -> None:
    thy = Theory("demo.poly.prove")
    U = thy.sort("U")

    @thy.axiom
    def subsingleton() -> Prop:  # every sort has at most one element (a user axiom)
        return ForAll([x, y], Eq(x, y))

    u1, u2 = Var("u1", U), Var("u2", U)
    plans: list[object] = []

    @thy.theorem
    def same() -> Prop:
        return ForAll([u1, u2], Eq(u1, u2))

    @thy.proof(same)
    def _(ctx: ProofContext) -> None:
        plans.append(ctx.prove())

    report = thy.check(allowed_axioms=["demo.poly.prove.subsingleton"])
    assert report.ok, str(report)
    assert "subsingleton[A=U]" in str(plans[0])
