"""Algebraic structures, their theories and `ctx.ring(using=h)` (M13, language-spec §24)."""

import pytest

from axiomweave import (
    AxwTypeError,
    Eq,
    ForAll,
    Fun,
    ProofContext,
    Prop,
    SortParam,
    Status,
    TacticError,
    Theory,
    Var,
)
from axiomweave.lib.algebra.field import field
from axiomweave.lib.algebra.group import group
from axiomweave.lib.algebra.ring import ring
from axiomweave.lib.algebra.structures import (
    CommMonoid,
    CommRing,
    CommSemiring,
    Field,
    Group,
    Monoid,
    is_group_hom,
    is_monoid,
    sub,
)
from axiomweave.lib.arithmetic.peano import Nat
from axiomweave.lib.arithmetic.peano import add as nat_add

A, B = SortParam("A"), SortParam("B")
x, y = Var("x", A), Var("y", A)


def own(thy: Theory) -> dict[str, tuple[Status, frozenset[str]]]:
    report = thy.check()
    return {
        r.name: (r.status, frozenset(r.axioms))
        for r in report.results
        if r.name.startswith(thy.name + ".")
    }


# --- structures and bundles ------------------------------------------------------------


def test_a_structure_contains_its_parent_as_left_conjunct() -> None:
    g = Group.over(A)
    assert g.holds.left.left == is_monoid(g.mul, g.one)
    assert g.monoid.holds == Monoid(A, g.mul, g.one).holds
    r = CommRing.over(A)
    assert r.additive.holds == r.holds.left.left
    assert r.multiplicative.holds == CommMonoid(A, r.mul, r.one).holds
    assert Field.over(A).ring.holds == r.holds


def test_bundle_checks_the_operations() -> None:
    g = Group.over(A)
    with pytest.raises(AxwTypeError, match="takes the carrier and 3 operations"):
        Group(A, g.mul, g.one)
    with pytest.raises(AxwTypeError, match="binary operation"):
        Group(A, g.inv, g.one, g.inv)
    with pytest.raises(AxwTypeError, match="constant"):
        Group(A, g.mul, nat_add, g.inv)
    with pytest.raises(AxwTypeError, match="variables"):
        CommSemiring(Nat, nat_add, nat_add, Var("z", Nat), Var("o", Nat)).forall(Eq(x, x))
    # a constant is wrapped in λ, so the predicate is about the constant's applications
    s = CommSemiring(Nat, nat_add, nat_add, Var("z", Nat), Var("o", Nat))
    assert s.add.sort == Fun(Nat, Nat, Nat)
    assert "add(add(" in str(s.holds)


def test_forall_renames_binders_used_with_another_sort() -> None:
    g1 = Group.over(A, ("mul1", "one1", "inv1"))
    g2 = Group.over(B, ("mul2", "one2", "inv2"))
    f = Var("f", Fun(A, B))
    body = ForAll(x, Eq(f(g1.mul(x, x)), g2.mul(f(x), f(x))))  # x : A, while is_group binds x : B
    statement = g1.forall(g2.forall(body))
    assert {name for name, _ in statement.free_vars()} == {"f"}
    assert "x1:B" in str(statement)  # the structure's binder, renamed
    assert "x_f" in str(is_group_hom(g1.mul, g2.mul, f))


def test_sub_builds_add_of_neg() -> None:
    r = CommRing.over(A)
    assert sub(r.add, r.neg, x, y) == r.add(x, r.neg(y))


# --- the theories ----------------------------------------------------------------------


def test_group_ring_and_field_theories_verify_without_extensionality() -> None:
    results = own(field)
    results.update(own(ring))
    results.update(own(group))
    assert len(results) == 28 + 40 + 29
    assert all(status == Status.VERIFIED for status, _ in results.values())
    for name, (_, axioms) in results.items():
        assert not any(a.startswith("hol.") for a in axioms), name
        if name != "alg.field.mul_eq_zero":
            assert "classical.em" not in axioms, name
    assert "classical.em" in results["alg.field.mul_eq_zero"][1]
    assert results["alg.group.inv_inv"][1] == frozenset()  # no axiom at all


# --- ring(using=h) ---------------------------------------------------------------------


def _ring_theory(statement: Prop, structure: type = CommRing) -> Status:
    thy = Theory("demo.alg.ring", imports=[ring])
    bundle = structure.over(A)

    @thy.theorem
    def goal() -> Prop:
        return bundle.forall(statement(bundle) if callable(statement) else statement)

    @thy.proof(goal)
    def _(ctx: ProofContext) -> None:
        for _ in bundle.ops:
            ctx.intro()
        h = ctx.intro()
        while ctx._current().target.tag == "forall":
            ctx.intro()
        ctx.ring(using=h)

    report = thy.check()
    return next(r.status for r in report.results if r.name == "demo.alg.ring.goal")


def test_ring_using_a_commutative_ring_hypothesis() -> None:
    def diff_squares(r: CommRing) -> Prop:
        add, mul, neg = r.add, r.mul, r.neg
        lhs = mul(sub(add, neg, x, y), add(x, y))
        return ForAll([x, y], Eq(lhs, sub(add, neg, mul(x, x), mul(y, y))))

    assert _ring_theory(diff_squares) == Status.VERIFIED


def test_ring_using_a_semiring_and_a_field_hypothesis() -> None:
    def distrib(s: CommSemiring) -> Prop:
        add, mul = s.add, s.mul
        return ForAll([x, y], Eq(mul(add(x, s.one), y), add(y, mul(y, x))))

    assert _ring_theory(distrib, CommSemiring) == Status.VERIFIED

    def neg_square(f: Field) -> Prop:
        return ForAll(x, Eq(f.mul(f.neg(x), f.neg(x)), f.mul(x, x)))

    assert _ring_theory(neg_square, Field) == Status.VERIFIED


def test_ring_using_rejects_a_non_identity_with_its_reason() -> None:
    thy = Theory("demo.alg.wrong", imports=[ring])
    r = CommRing.over(A)
    errors: list[str] = []

    @thy.theorem
    def wrong() -> Prop:
        return r.forall(ForAll([x, y], Eq(r.mul(x, y), r.add(x, y))))

    @thy.proof(wrong)
    def _(ctx: ProofContext) -> None:
        for _ in r.ops:
            ctx.intro()
        h = ctx.intro()
        ctx.intro()
        ctx.intro()
        for using in (h, ctx.refl(x)):
            try:
                ctx.ring(using=using)
            except TacticError as exc:
                errors.append(str(exc))
        ctx.ring(using=h)

    report = thy.check()
    assert [res.status for res in report.results if res.name == "demo.alg.wrong.wrong"] == [
        Status.REJECTED
    ]
    assert "not an identity of the commutative ring over A (the normal forms differ)" in errors[0]
    assert "SymPy" not in errors[0]
    assert "using= expects a fact is_comm_ring" in errors[1]


def test_ring_without_using_is_unchanged_for_nat() -> None:
    pytest.importorskip("sympy")  # ring on Nat needs SymPy
    thy = Theory("demo.alg.nat", imports=[ring])
    n = Var("n", Nat)

    @thy.theorem
    def comm() -> Prop:
        return ForAll(n, Eq(nat_add(n, n), nat_add(n, n)))

    @thy.proof(comm)
    def _(ctx: ProofContext) -> None:
        ctx.intro()
        ctx.ring()

    assert thy.check().ok
