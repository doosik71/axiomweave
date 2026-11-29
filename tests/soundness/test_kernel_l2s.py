"""Fragment L2S: sort parameters of axioms and theorems (kernel-spec §16, logic-spec §15)."""

import copy
from typing import Any

from axiomweave.kernel import STANDARD_AXIOMS, check_bundle
from axiomweave.kernel.axioms import CLASSICAL_EM
from axiomweave.kernel.errors import (
    E_CONCLUSION_MISMATCH,
    E_FORMAT,
    E_FRAGMENT,
    E_TYPE,
    E_UNKNOWN_DECL,
)
from tests.helpers import (
    all_i,
    bundle,
    const,
    encode,
    eq,
    eq_e,
    eq_refl,
    forall,
    hyp,
    imp,
    imp_i,
    lam,
    pred,
    pvar,
    ref,
    rehash,
    sort,
    theorem,
    var,
)

JSON = dict[str, Any]
U, V = "demo.poly.U", "demo.poly.V"
SORTS = (sort(U), sort(V))


def symm_statement(s: str) -> JSON:
    """∀x y:s. x = y → y = x."""
    return forall(s, forall(s, imp(eq(var(1), var(0)), eq(var(0), var(1)))))


def symm_proof(s: str) -> JSON:
    # Inside x (index 1) and y (index 0): from h : x = y and x = x conclude y = x.
    motive = eq(var(0), var(2))  # λz. z = x
    body = imp_i("h", eq(var(1), var(0)), eq_e(hyp("h"), motive, eq_refl(var(1))))
    return all_i(s, all_i(s, body))


def poly(decl: JSON, *params: str) -> JSON:
    """Give an axiom or theorem sort parameters and recompute its hash."""
    decl = copy.deepcopy(decl)
    axioms = decl.pop("axioms", None)
    decl["sort_params"] = list(params)
    decl.pop("hash")
    rehash(decl)
    if axioms is not None:
        decl["axioms"] = axioms
    return decl


def with_sorts(node: JSON, **sorts: str) -> JSON:
    return {**node, "sorts": sorts}


EQ_SYMM = poly(theorem("demo.poly.eq_symm", symm_statement("A"), symm_proof("A")), "A")


def l2s(*decls: JSON) -> bytes:
    return encode(bundle(*SORTS, *decls, theory="demo.poly", fragment="L2S"))


def results(*decls: JSON) -> list[tuple[str, str | None]]:
    report = check_bundle(l2s(*decls), STANDARD_AXIOMS)
    assert report.bundle_ok, report.bundle_error
    return [(r.status, r.error.code if r.error else None) for r in report.results[2:]]


def bundle_error(data: bytes) -> str | None:
    report = check_bundle(data, STANDARD_AXIOMS)
    return report.bundle_error.code if report.bundle_error else None


def instance(name: str, s: str, node: JSON) -> JSON:
    return theorem(name, symm_statement(s), node)


# --- accepted ------------------------------------------------------------------------


def test_polymorphic_theorem_used_at_two_sorts() -> None:
    at_u = instance("demo.poly.u_symm", U, with_sorts(ref("thm", EQ_SYMM), A=U))
    at_v = instance("demo.poly.v_symm", V, with_sorts(ref("thm", EQ_SYMM), A=V))
    assert results(EQ_SYMM, at_u, at_v) == [("VERIFIED", None)] * 3


def test_parameter_passed_through_and_merged() -> None:
    again = poly(instance("demo.poly.again", "B", with_sorts(ref("thm", EQ_SYMM), A="B")), "B")
    # Two parameters may be instantiated with the same sort.
    pair_statement = imp(symm_statement("A"), symm_statement("B"))
    pair = poly(
        theorem(
            "demo.poly.pair",
            pair_statement,
            imp_i("h", symm_statement("A"), with_sorts(ref("thm", EQ_SYMM), A="B")),
        ),
        "A",
        "B",
    )
    merged = theorem(
        "demo.poly.merged",
        imp(symm_statement(U), symm_statement(U)),
        with_sorts(ref("thm", pair), A=U, B=U),
    )
    assert results(EQ_SYMM, again, pair, merged) == [("VERIFIED", None)] * 4


def test_polymorphic_schema_with_predicate_variable() -> None:
    # ∀x:A. P(x) → P(x), instantiated at U with P ↦ λy:U. y = y.
    stmt = forall("A", imp(pvar("P", var(0)), pvar("P", var(0))))
    schema = poly(
        theorem("demo.poly.id", stmt, all_i("A", imp_i("h", pvar("P", var(0)), hyp("h")))), "A"
    )
    use = theorem(
        "demo.poly.use",
        forall(U, imp(eq(var(0), var(0)), eq(var(0), var(0)))),
        with_sorts(ref("thm", schema, {"P": lam([U], eq(var(0), var(0)))}), A=U),
    )
    assert results(schema, use) == [("VERIFIED", None)] * 2


def test_standard_axiom_hash_unchanged_in_l2s() -> None:
    em = {**CLASSICAL_EM, "hash": STANDARD_AXIOMS["classical.em"]}
    report = check_bundle(l2s(em), STANDARD_AXIOMS)
    assert report.ok


# --- rejected ------------------------------------------------------------------------


def test_sort_parameters_outside_l2s() -> None:
    assert (
        bundle_error(encode(bundle(*SORTS, EQ_SYMM, theory="demo.poly", fragment="L2")))
        == E_FRAGMENT
    )
    use = instance("demo.poly.u_symm", U, with_sorts(ref("thm", EQ_SYMM), A=U))
    assert (
        bundle_error(encode(bundle(*SORTS, use, theory="demo.poly", fragment="L2"))) == E_FRAGMENT
    )


def test_undeclared_sort_parameter() -> None:
    unlisted = theorem("demo.poly.t", symm_statement("A"), symm_proof("A"))
    other = poly(theorem("demo.poly.t2", symm_statement("B"), symm_proof("A")), "B")
    assert results(unlisted, other) == [("REJECTED", E_UNKNOWN_DECL)] * 2


def test_sort_arguments_must_match_the_parameters() -> None:
    missing = instance("demo.poly.missing", U, ref("thm", EQ_SYMM))
    extra = instance("demo.poly.extra", U, with_sorts(ref("thm", EQ_SYMM), A=U, B=U))
    unknown = instance("demo.poly.unknown", U, with_sorts(ref("thm", EQ_SYMM), A="demo.poly.W"))
    foreign = instance("demo.poly.foreign", U, with_sorts(ref("thm", EQ_SYMM), A="C"))
    assert results(EQ_SYMM, missing, extra, unknown, foreign) == [
        ("VERIFIED", None),
        ("REJECTED", E_TYPE),
        ("REJECTED", E_TYPE),
        ("REJECTED", E_UNKNOWN_DECL),
        ("REJECTED", E_UNKNOWN_DECL),
    ]


def test_instance_at_the_wrong_sort() -> None:
    wrong = instance("demo.poly.wrong", V, with_sorts(ref("thm", EQ_SYMM), A=U))
    assert results(EQ_SYMM, wrong) == [("VERIFIED", None), ("REJECTED", E_CONCLUSION_MISMATCH)]


def test_parameter_is_not_a_declared_sort() -> None:
    # A predicate on U cannot be applied to a variable of the parameter sort A.
    even = const("demo.poly.Even", [U], "prop")
    stmt = forall("A", imp(pred("demo.poly.Even", var(0)), pred("demo.poly.Even", var(0))))
    bad = poly(
        theorem(
            "demo.poly.bad", stmt, all_i("A", imp_i("h", pred("demo.poly.Even", var(0)), hyp("h")))
        ),
        "A",
    )
    assert results(even, bad) == [("ACCEPTED", None), ("REJECTED", E_TYPE)]


def test_substitution_must_fit_the_instantiated_signature() -> None:
    stmt = forall("A", imp(pvar("P", var(0)), pvar("P", var(0))))
    schema = poly(
        theorem("demo.poly.id", stmt, all_i("A", imp_i("h", pvar("P", var(0)), hyp("h")))), "A"
    )
    misfit = theorem(
        "demo.poly.misfit",
        forall(U, imp(eq(var(0), var(0)), eq(var(0), var(0)))),
        with_sorts(ref("thm", schema, {"P": lam([V], eq(var(0), var(0)))}), A=U),
    )
    assert results(schema, misfit) == [("VERIFIED", None), ("REJECTED", E_TYPE)]


def test_malformed_sort_parameters() -> None:
    empty = poly(theorem("demo.poly.t", symm_statement(U), symm_proof(U)))
    repeated = poly(theorem("demo.poly.t", symm_statement("A"), symm_proof("A")), "A", "A")
    assert bundle_error(l2s(empty)) == E_FORMAT
    assert bundle_error(l2s(repeated)) == E_FORMAT
    no_args = instance("demo.poly.u", U, {**ref("thm", EQ_SYMM), "sorts": {}})
    assert bundle_error(l2s(EQ_SYMM, no_args)) == E_FORMAT
