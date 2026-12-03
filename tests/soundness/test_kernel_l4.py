"""Fragment L4: higher-order logic (kernel-spec §19, logic-spec §18).

Each new check of §19 was confirmed by mutation (kernel-spec §19.11): disabling it
makes a test here fail. The term-depth limit is otherwise backed by Python's
recursion limit (also E_LIMIT), so its test also checks the message."""

import copy
from typing import Any

import pytest

from axiomweave.kernel import (
    EXTENSIONAL_AXIOMS,
    REJECTED,
    STANDARD_AXIOMS,
    VERIFIED,
    Limits,
    check_bundle,
)
from axiomweave.kernel.axioms import ARITH_STATEMENTS, HOL_STATEMENTS
from axiomweave.kernel.certificate import declaration_hash
from axiomweave.kernel.errors import (
    E_AXIOM_NOT_ALLOWED,
    E_CONCLUSION_MISMATCH,
    E_DEFINITION,
    E_FORMAT,
    E_FRAGMENT,
    E_LIMIT,
    E_NAME,
    E_TYPE,
    E_UNKNOWN_DECL,
)
from tests.helpers import (
    FALSE,
    all_e,
    all_i,
    and_,
    and_e1,
    and_e2,
    app,
    axiom,
    bundle,
    const,
    encode,
    eq,
    eq_refl,
    forall,
    hyp,
    imp,
    imp_e,
    imp_i,
    ref,
    sort,
    theorem,
    var,
)

JSON = Any
N = "arith.Nat"
U = "demo.hol.U"
V = "demo.hol.V"
Z: JSON = app("arith.zero")
PROP = "prop"


def fun(*types: JSON) -> JSON:
    result = types[-1]
    for t in reversed(types[:-1]):
        result = ["fun", t, result]
    return result


def call(index: int, *args: JSON) -> JSON:
    return ["call", index, list(args)]


def lam(ty: JSON, body: JSON) -> JSON:
    return ["lam", ty, body]


def S(t: JSON) -> JSON:
    return app("arith.succ", t)


def arith_decls() -> list[JSON]:
    decls = [
        sort(N),
        const("arith.zero", [], N),
        const("arith.succ", [N], N),
        const("arith.add", [N, N], N),
        const("arith.mul", [N, N], N),
    ]
    return decls + [axiom(n, s) for n, s in ARITH_STATEMENTS.items()]


def hol_axiom(name: str, fields: dict[str, Any] | None = None) -> JSON:
    decl = {"kind": "axiom", "name": name, **(fields or copy.deepcopy(HOL_STATEMENTS[name]))}
    decl["hash"] = declaration_hash(decl)
    return decl


def param_theorem(
    name: str, params: list[str], statement: JSON, proof: JSON, axioms: tuple[str, ...] = ()
) -> JSON:
    decl = {
        "kind": "theorem",
        "name": name,
        "sort_params": params,
        "statement": statement,
        "proof": proof,
    }
    decl["hash"] = declaration_hash(decl)
    decl["axioms"] = sorted(axioms)
    return decl


def check(
    *decls: JSON,
    fragment: str = "L4",
    policy: Any = STANDARD_AXIOMS,
    limits: Limits | None = None,
) -> Any:
    data = encode(bundle(*decls, theory="demo.hol", fragment=fragment))
    if policy is STANDARD_AXIOMS:  # the test's own axioms are allowed
        own = {d["name"]: d["hash"] for d in decls if d["kind"] == "axiom"}
        policy = {**{n: h for n, h in own.items() if n.startswith("demo.")}, **STANDARD_AXIOMS}
    if limits is None:
        return check_bundle(data, policy)
    return check_bundle(data, policy, limits)


def result_of(report: Any, name: str) -> Any:
    assert report.bundle_ok, report.bundle_error
    return next(r for r in report.results if r.name == name)


def code_of(report: Any, name: str | None = None) -> str:
    if name is None:
        assert not report.bundle_ok
        return str(report.bundle_error.code)
    result = result_of(report, name)
    assert result.status == REJECTED
    return str(result.error.code)


# --- the higher-order induction principle (logic-spec §18.8, kernel-spec §19.9) ----

NAT_PRED = fun(N, PROP)
INDUCTION_HO = forall(
    NAT_PRED,
    imp(
        call(0, Z),
        forall(N, imp(call(1, var(0)), call(1, S(var(0))))),
        forall(N, call(1, var(0))),
    ),
)


def induction_ho() -> JSON:
    arith_induction = axiom("arith.induction", ARITH_STATEMENTS["arith.induction"])
    proof = all_i(
        NAT_PRED,
        ref("ax", arith_induction, {"P": {"params": [N], "body": call(1, var(0))}}),
    )
    return theorem("demo.hol.induction", INDUCTION_HO, proof, ("arith.induction",))


def test_higher_order_induction_from_the_schema() -> None:
    report = check(*arith_decls(), induction_ho())
    result = result_of(report, "demo.hol.induction")
    assert result.status == VERIFIED, result.error
    assert result.axioms == ("arith.induction",)


def test_instantiating_a_higher_order_theorem_normalizes() -> None:
    """all_e with a lambda: P 0 becomes 0 + 0 = 0 (hereditary substitution)."""
    motive = lam(N, eq(app("arith.add", Z, var(0)), var(0)))
    body = INDUCTION_HO[2]

    def instance(p: JSON) -> JSON:  # the expected β-normal instance, written by hand
        if isinstance(p, list) and p[:1] == ["call"]:
            return eq(app("arith.add", Z, instance(p[2][0])), instance(p[2][0]))
        if isinstance(p, list):
            return [instance(x) for x in p]
        return p

    statement = imp(
        eq(app("arith.add", Z, Z), Z),
        forall(
            N,
            imp(
                eq(app("arith.add", Z, var(0)), var(0)),
                eq(app("arith.add", Z, S(var(0))), S(var(0))),
            ),
        ),
        forall(N, eq(app("arith.add", Z, var(0)), var(0))),
    )
    assert instance(body) == statement
    lemma = induction_ho()
    use = theorem("demo.hol.use", statement, all_e(ref("thm", lemma), motive), ("arith.induction",))
    assert result_of(check(*arith_decls(), lemma, use), "demo.hol.use").status == VERIFIED


def test_a_higher_order_variable_in_a_schematic_substitution_must_be_in_scope() -> None:
    arith_induction = axiom("arith.induction", ARITH_STATEMENTS["arith.induction"])
    proof = all_i(
        NAT_PRED,
        ref("ax", arith_induction, {"P": {"params": [N], "body": call(2, var(0))}}),
    )
    bad = theorem("demo.hol.induction", INDUCTION_HO, proof, ("arith.induction",))
    assert code_of(check(*arith_decls(), bad), "demo.hol.induction") == E_TYPE


# --- impredicativity, Prop equality, eta (logic-spec §18.12) --------------------------


def test_impredicative_quantification_over_prop() -> None:
    statement = imp(forall(PROP, var(0)), FALSE)
    proof = imp_i("h", forall(PROP, var(0)), all_e(hyp("h"), FALSE))
    report = check(theorem("demo.hol.no_all", statement, proof))
    assert result_of(report, "demo.hol.no_all").status == VERIFIED


def test_quantifying_over_a_proposition_instantiates_with_a_compound_proposition() -> None:
    p_and_q = and_(["atom", "P"], ["atom", "Q"])
    statement = imp(forall(PROP, imp(var(0), var(0))), imp(p_and_q, p_and_q))
    proof = imp_i("h", forall(PROP, imp(var(0), var(0))), all_e(hyp("h"), p_and_q))
    report = check(theorem("demo.hol.inst", statement, proof))
    assert result_of(report, "demo.hol.inst").status == VERIFIED


def test_equality_of_propositions_and_of_functions() -> None:
    s = sort(U)
    prop_eq = theorem(
        "demo.hol.prop_refl", forall(PROP, eq(var(0), var(0))), all_i(PROP, eq_refl(var(0)))
    )
    fun_eq = theorem(
        "demo.hol.fun_refl",
        forall(fun(U, U), eq(var(0), var(0))),
        all_i(fun(U, U), eq_refl(var(0))),
    )
    report = check(s, prop_eq, fun_eq)
    assert result_of(report, "demo.hol.prop_refl").status == VERIFIED
    assert result_of(report, "demo.hol.fun_refl").status == VERIFIED


def test_composition_is_associative_by_reflexivity() -> None:
    """Both sides of h ∘ (g ∘ f) = (h ∘ g) ∘ f are λx. h (g (f x))."""
    composed = lam("A", call(1, call(2, call(3, var(0)))))  # under f, g, h
    statement = forall(
        fun("A", "B"),
        forall(fun("B", "C"), forall(fun("C", "D"), eq(composed, composed))),
    )
    proof = all_i(fun("A", "B"), all_i(fun("B", "C"), all_i(fun("C", "D"), eq_refl(composed))))
    decl = param_theorem("demo.hol.comp_assoc", ["A", "B", "C", "D"], statement, proof)
    assert result_of(check(decl), "demo.hol.comp_assoc").status == VERIFIED


def test_eta_is_not_a_conversion() -> None:
    """λx. f x = f is not reflexivity: η is not definitional (logic-spec §18.4)."""
    s = sort(U)
    statement = forall(fun(U, U), eq(lam(U, call(1, var(0))), var(0)))
    proof = all_i(fun(U, U), eq_refl(var(0)))
    report = check(s, theorem("demo.hol.eta", statement, proof))
    assert code_of(report, "demo.hol.eta") == E_CONCLUSION_MISMATCH


def test_equality_rewrites_at_function_type() -> None:
    """f = g → f x = g x by eq_e with a motive over U → U."""
    s = sort(U)
    statement = forall(
        fun(U, U),
        forall(fun(U, U), forall(U, imp(eq(var(2), var(1)), eq(call(2, var(0)), call(1, var(0)))))),
    )
    # Inside: f = 2, g = 1, x = 0; the motive binds z : U → U at index 0.
    motive = eq(call(3, var(1)), call(0, var(1)))
    proof = all_i(
        fun(U, U),
        all_i(
            fun(U, U),
            all_i(
                U,
                imp_i(
                    "h",
                    eq(var(2), var(1)),
                    {
                        "rule": "eq_e",
                        "eq": hyp("h"),
                        "motive": motive,
                        "of": eq_refl(call(2, var(0))),
                    },
                ),
            ),
        ),
    )
    report = check(s, theorem("demo.hol.congr_fun", statement, proof))
    assert result_of(report, "demo.hol.congr_fun").status == VERIFIED


# --- extensionality and the extensional policy (logic-spec §18.6, kernel-spec §19.10) --


def set_ext() -> JSON:
    """∀A B : U → Prop. (∀x. (A x → B x) ∧ (B x → A x)) → A = B."""
    pred = fun(U, PROP)
    ax, bx = call(2, var(0)), call(1, var(0))
    iff = forall(U, and_(imp(ax, bx), imp(bx, ax)))
    statement = forall(pred, forall(pred, imp(iff, eq(var(1), var(0)))))
    funext = hol_axiom("hol.funext")
    propext = hol_axiom("hol.propext")
    pointwise = all_i(
        U,
        imp_e(
            imp_e(
                all_e(all_e(ref("ax", propext), ax), bx),
                and_e1(all_e(hyp("h"), var(0))),
            ),
            and_e2(all_e(hyp("h"), var(0))),
        ),
    )
    funext_ref = {**ref("ax", funext), "sorts": {"A": U, "B": PROP}}
    proof = all_i(
        pred,
        all_i(pred, imp_i("h", iff, imp_e(all_e(all_e(funext_ref, var(1)), var(0)), pointwise))),
    )
    return theorem("demo.hol.set_ext", statement, proof, ("hol.funext", "hol.propext"))


def test_set_extensionality_under_the_extensional_policy() -> None:
    decls = [sort(U), hol_axiom("hol.funext"), hol_axiom("hol.propext"), set_ext()]
    result = result_of(check(*decls, policy=EXTENSIONAL_AXIOMS), "demo.hol.set_ext")
    assert result.status == VERIFIED, result.error
    assert result.axioms == ("hol.funext", "hol.propext")


def test_extensionality_is_not_in_the_standard_policy() -> None:
    decls = [sort(U), hol_axiom("hol.funext"), hol_axiom("hol.propext"), set_ext()]
    assert code_of(check(*decls)) == E_AXIOM_NOT_ALLOWED


def test_extensional_policy_extends_the_standard_policy() -> None:
    assert {k: EXTENSIONAL_AXIOMS[k] for k in STANDARD_AXIOMS} == dict(STANDARD_AXIOMS)
    extra = {"hol.funext", "hol.propext", "hol.choice.unique_choice"}  # logic-spec §20.6
    assert set(EXTENSIONAL_AXIOMS) - set(STANDARD_AXIOMS) == extra


def test_a_different_funext_is_not_allowed() -> None:
    fields = copy.deepcopy(HOL_STATEMENTS["hol.funext"])
    fields["statement"][2][2][2] = eq(var(0), var(1))  # f = g replaced by g = f
    report = check(sort(U), hol_axiom("hol.funext", fields), policy=EXTENSIONAL_AXIOMS)
    assert code_of(report) == E_AXIOM_NOT_ALLOWED


# --- rejections (kernel-spec §19.8) -------------------------------------------------


@pytest.mark.parametrize("fragment", ["L1", "L2", "L2S", "L2D"])
def test_lambda_and_call_are_outside_earlier_fragments(fragment: str) -> None:
    s = sort(U)
    with_lam = axiom("demo.hol.a", forall(U, eq(lam(U, var(0)), lam(U, var(0)))))
    assert code_of(check(s, with_lam, fragment=fragment)) == E_FRAGMENT
    with_call = axiom("demo.hol.b", forall(U, call(0, var(0))))
    assert code_of(check(s, with_call, fragment=fragment)) == E_FRAGMENT


@pytest.mark.parametrize("fragment", ["L2S", "L2D"])
def test_function_types_are_outside_earlier_fragments(fragment: str) -> None:
    s = sort(U)
    decl = axiom("demo.hol.a", forall(fun(U, U), FALSE))
    assert code_of(check(s, decl, fragment=fragment)) == E_FRAGMENT


@pytest.mark.parametrize(
    "statement",
    [
        forall(fun(U, PROP), call(0)),  # call without arguments
        forall(["fun", U], FALSE),  # malformed function type
        forall(U, ["lam", U]),  # malformed lambda
        forall([U], FALSE),  # a type that is neither a name nor a function type
    ],
)
def test_malformed_l4_encodings(statement: JSON) -> None:
    assert code_of(check(sort(U), axiom("demo.hol.a", statement))) == E_FORMAT


def test_prop_is_not_a_sort_parameter_name_in_l4() -> None:
    decl = param_theorem(
        "demo.hol.t",
        ["prop"],
        forall("prop", imp(FALSE, FALSE)),
        all_i("prop", imp_i("h", FALSE, hyp("h"))),
    )
    assert code_of(check(decl)) == E_NAME


@pytest.mark.parametrize(
    ("label", "statement"),
    [
        ("call head out of scope", forall(fun(U, PROP), forall(U, call(2, var(0))))),
        ("call of a non-function", forall(U, forall(U, call(1, var(0))))),
        ("too many arguments", forall(fun(U, PROP), forall(U, call(1, var(0), var(0))))),
        ("argument type", forall(fun(U, PROP), forall(V, call(1, var(0))))),
        ("non-Prop in a Prop position", forall(U, var(0))),
        ("lambda as a proposition", lam(U, FALSE)),
        ("function as a proposition", forall(fun(U, PROP), var(0))),
        (
            "partial application is not a proposition",
            forall(fun(U, U, PROP), forall(U, call(1, var(0)))),
        ),
        ("equality of different types", forall(fun(U, U), forall(U, eq(var(1), var(0))))),
        ("self application", forall(fun(U, U), eq(call(0, var(0)), call(0, var(0))))),
        (
            "a proposition as a constant argument",
            forall(PROP, eq(app("demo.hol.f", var(0)), app("demo.hol.f", var(0)))),
        ),
        ("a predicate used as a function", forall(U, eq(app("demo.hol.p", var(0)), var(0)))),
    ],
)
def test_ill_typed_statements(label: str, statement: JSON) -> None:
    decls = [sort(U), sort(V), const("demo.hol.f", [U], U), const("demo.hol.p", [U], "prop")]
    assert code_of(check(*decls, axiom("demo.hol.a", statement)), "demo.hol.a") == E_TYPE, label


def test_undeclared_sorts_in_types() -> None:
    decl = axiom("demo.hol.a", forall(fun("demo.hol.W", PROP), FALSE))
    assert code_of(check(sort(U), decl), "demo.hol.a") == E_UNKNOWN_DECL
    decl = axiom("demo.hol.b", forall(fun(U, "A"), FALSE))  # parameter not declared
    assert code_of(check(sort(U), decl), "demo.hol.b") == E_UNKNOWN_DECL


def test_all_e_checks_the_type_of_a_lambda() -> None:
    s, v = sort(U), sort(V)
    lemma = theorem(
        "demo.hol.lemma",
        forall(fun(U, PROP), imp(forall(U, call(1, var(0))), forall(U, call(1, var(0))))),
        all_i(fun(U, PROP), imp_i("h", forall(U, call(1, var(0))), hyp("h"))),
    )
    use = theorem(
        "demo.hol.use",
        imp(forall(U, FALSE), forall(U, FALSE)),
        all_e(ref("thm", lemma), lam(V, FALSE)),
    )
    report = check(s, v, lemma, use)
    assert result_of(report, "demo.hol.lemma").status == VERIFIED
    assert code_of(report, "demo.hol.use") == E_TYPE


def test_substitution_parameter_types_must_match() -> None:
    s = sort(U)
    schema = axiom(
        "demo.hol.ax", imp(["pvar", "P", [lam(U, FALSE)]], ["pvar", "P", [lam(U, FALSE)]])
    )
    good = theorem(
        "demo.hol.good",
        imp(forall(U, FALSE), forall(U, FALSE)),
        ref("ax", schema, {"P": {"params": [fun(U, PROP)], "body": forall(U, call(1, var(0)))}}),
        ("demo.hol.ax",),
    )
    bad = copy.deepcopy(good)
    bad["proof"]["subst"]["P"]["params"] = [fun(U, U)]
    bad["name"] = "demo.hol.bad"
    bad["hash"] = declaration_hash({k: v for k, v in bad.items() if k not in ("hash", "axioms")})
    policy = {**STANDARD_AXIOMS, "demo.hol.ax": schema["hash"]}
    report = check(s, schema, good, bad, policy=policy)
    assert result_of(report, "demo.hol.good").status == VERIFIED
    assert code_of(report, "demo.hol.bad") == E_TYPE


def test_sort_parameters_instantiate_with_any_type() -> None:
    s = sort(U)
    refl = param_theorem(
        "demo.hol.refl", ["A"], forall("A", eq(var(0), var(0))), all_i("A", eq_refl(var(0)))
    )
    use = theorem(
        "demo.hol.use",
        forall(fun(U, PROP), eq(var(0), var(0))),
        all_i(fun(U, PROP), all_e({**ref("thm", refl), "sorts": {"A": fun(U, PROP)}}, var(0))),
    )
    report = check(s, refl, use)
    assert result_of(report, "demo.hol.use").status == VERIFIED


def test_definitions_stay_first_order() -> None:
    decl = {
        "kind": "definition",
        "name": "demo.hol.k",
        "args": [N],
        "result": N,
        "statement": forall(N, eq(app("demo.hol.k", var(0)), call(0, var(0)))),
    }
    decl["hash"] = declaration_hash(decl)
    assert code_of(check(*arith_decls(), decl), "demo.hol.k") == E_DEFINITION


# --- resource limits (kernel-spec §19.7) -------------------------------------------


def church_proof(limits: Limits) -> Any:
    """Instantiate ∀F:(U→U)→U→U. F (F f) x = F (F f) x with F := twice: two nested β."""
    s, f = sort(U), const("demo.hol.c", [U], U)
    uu = fun(U, U)
    stmt = forall(
        fun(uu, uu),
        forall(
            uu, forall(U, eq(call(2, call(2, var(1)), var(0)), call(2, call(2, var(1)), var(0))))
        ),
    )
    lemma = theorem(
        "demo.hol.lemma",
        stmt,
        all_i(fun(uu, uu), all_i(uu, all_i(U, eq_refl(call(2, call(2, var(1)), var(0)))))),
    )
    twice = lam(uu, lam(U, call(1, call(1, var(0)))))
    # twice (twice g) x = g (g (g (g x)))
    four = call(1, call(1, call(1, call(1, var(0)))))
    use = theorem(
        "demo.hol.use",
        forall(uu, forall(U, eq(four, four))),
        all_i(uu, all_i(U, all_e(all_e(all_e(ref("thm", lemma), twice), var(1)), var(0)))),
    )
    return check(s, f, lemma, use, limits=limits)


def test_nested_beta_reduction() -> None:
    assert result_of(church_proof(Limits()), "demo.hol.use").status == VERIFIED


@pytest.mark.parametrize("limits", [Limits(max_beta=3), Limits(max_nesting=1)])
def test_normalization_limits(limits: Limits) -> None:
    assert code_of(church_proof(limits), "demo.hol.use") == E_LIMIT


def test_a_normal_form_deeper_than_the_limit() -> None:
    """F (F (… (F g))) x with nine F and F := twice normalizes to g applied 512 times,
    deeper than the default limit of 512 although the input is shallow."""
    uu = fun(U, U)
    nested = var(1)
    for _ in range(9):
        nested = call(2, nested)
    applied = ["call", nested[1], [*nested[2], var(0)]]  # F (…) x
    stmt = forall(fun(uu, uu), forall(uu, forall(U, eq(applied, applied))))
    lemma = theorem(
        "demo.hol.lemma", stmt, all_i(fun(uu, uu), all_i(uu, all_i(U, eq_refl(applied))))
    )
    twice = lam(uu, lam(U, call(1, call(1, var(0)))))
    use = theorem(
        "demo.hol.use",
        forall(uu, forall(U, FALSE)),
        all_i(uu, all_i(U, all_e(all_e(all_e(ref("thm", lemma), twice), var(1)), var(0)))),
    )
    report = check(sort(U), lemma, use)
    assert result_of(report, "demo.hol.lemma").status == VERIFIED
    assert code_of(report, "demo.hol.use") == E_LIMIT
    # the depth limit, not Python's recursion limit, stops it
    assert "deeper than 512" in result_of(report, "demo.hol.use").error.message


def test_a_schematic_variable_has_one_list_of_argument_types() -> None:
    decl = axiom(
        "demo.hol.a",
        forall(U, imp(["pvar", "P", [var(0)]], ["pvar", "P", [lam(U, FALSE)]])),
    )
    assert code_of(check(sort(U), decl), "demo.hol.a") == E_TYPE


def test_all_i_checks_its_type() -> None:
    statement = forall(fun(U, PROP), imp(FALSE, FALSE))
    proof = all_i(fun("demo.hol.W", PROP), imp_i("h", FALSE, hyp("h")))
    report = check(sort(U), theorem("demo.hol.t", statement, proof))
    assert code_of(report, "demo.hol.t") == E_UNKNOWN_DECL


def test_sort_arguments_are_checked_types() -> None:
    refl = param_theorem(
        "demo.hol.refl", ["A"], forall("A", eq(var(0), var(0))), all_i("A", eq_refl(var(0)))
    )
    bad_type = fun("demo.hol.W", PROP)
    use = theorem(
        "demo.hol.use",
        forall(bad_type, eq(var(0), var(0))),
        {**ref("thm", refl), "sorts": {"A": bad_type}},
    )
    assert code_of(check(sort(U), refl, use), "demo.hol.use") == E_UNKNOWN_DECL


def test_hypotheses_and_goals_must_be_propositions() -> None:
    statement = forall(U, imp(FALSE, FALSE))
    proof = all_i(U, imp_i("h", var(0), {"rule": "false_e", "of": hyp("h"), "goal": FALSE}))
    report = check(sort(U), theorem("demo.hol.t", statement, proof))
    assert code_of(report, "demo.hol.t") == E_TYPE


def test_a_variable_of_parameter_type_is_not_a_function() -> None:
    """Only a function type can be applied, whatever the name of a sort parameter."""
    statement = forall("Aee", forall("e", eq(call(1, var(0)), var(0))))
    decl = {"kind": "axiom", "name": "demo.hol.a", "sort_params": ["Aee", "e"]}
    decl["statement"] = statement
    decl["hash"] = declaration_hash(decl)
    assert code_of(check(decl), "demo.hol.a") == E_TYPE


def test_lambda_types_are_checked() -> None:
    term = lam("demo.hol.W", FALSE)
    decl = axiom("demo.hol.a", eq(term, term))
    assert code_of(check(sort(U), decl), "demo.hol.a") == E_UNKNOWN_DECL


@pytest.mark.parametrize(
    ("label", "statement"),
    [
        ("function symbol as a proposition", forall(U, ["pred", "demo.hol.f", [var(0)]])),
        ("predicate symbol as a term", forall(U, imp(app("demo.hol.p", var(0)), FALSE))),
        ("constant arity", forall(U, eq(app("demo.hol.f", var(0), var(0)), var(0)))),
    ],
)
def test_constants_keep_their_first_order_signature(label: str, statement: JSON) -> None:
    decls = [sort(U), const("demo.hol.f", [U], U), const("demo.hol.p", [U], "prop")]
    assert code_of(check(*decls, axiom("demo.hol.a", statement)), "demo.hol.a") == E_TYPE, label
