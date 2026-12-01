"""Fragment L4T: type definitions and constant specifications (kernel-spec §20,
logic-spec §19).

The expected laws are written out by hand (de Bruijn indices) so that the kernel's
computation is checked against an independent encoding. Each new check of §20 was
confirmed by mutation: disabling it makes a test here fail (kernel-spec §20.4)."""

import copy
from typing import Any

from axiomweave.kernel import (
    ACCEPTED,
    EXTENSIONAL_AXIOMS,
    REJECTED,
    VERIFIED,
    check_bundle,
)
from axiomweave.kernel.axioms import ARITH_STATEMENTS, HOL_STATEMENTS
from axiomweave.kernel.certificate import declaration_hash
from axiomweave.kernel.errors import (
    E_CONCLUSION_MISMATCH,
    E_DEFINITION,
    E_DUPLICATE_DECL,
    E_FORMAT,
    E_FRAGMENT,
    E_HASH_MISMATCH,
    E_TYPE,
    E_UNKNOWN_DECL,
)
from tests.helpers import (
    FALSE,
    all_i,
    app,
    axiom,
    bundle,
    const,
    encode,
    eq,
    eq_refl,
    ex_i,
    exists,
    forall,
    imp,
    pred,
    ref,
    sort,
    theorem,
    var,
)

JSON = Any
PROP = "prop"
N = "arith.Nat"
U, W = "demo.t.U", "demo.t.W"
P = "demo.t.p"  # p : U → Prop
T, R = "demo.t.T", "demo.t.R"
REP_T, REP_R = T + ".rep", R + ".rep"
TRUE: JSON = imp(FALSE, FALSE)
HOL = ("hol.funext", "hol.propext")


def fun(*types: JSON) -> JSON:
    result = types[-1]
    for t in reversed(types[:-1]):
        result = ["fun", t, result]
    return result


def lam(ty: JSON, body: JSON) -> JSON:
    return ["lam", ty, body]


def call(index: int, *args: JSON) -> JSON:
    return ["call", index, list(args)]


def hol_axiom(name: str) -> JSON:
    decl = {"kind": "axiom", "name": name, **copy.deepcopy(HOL_STATEMENTS[name])}
    decl["hash"] = declaration_hash(decl)
    return decl


def typedef(name: str, over: JSON, predicate: JSON) -> JSON:
    decl = {"kind": "typedef", "name": name, "over": over, "pred": predicate}
    decl["hash"] = declaration_hash(decl)
    return decl


def spec(name: str, args: list[str], result: str, exists_theorem: JSON) -> JSON:
    decl = {
        "kind": "spec",
        "name": name,
        "args": args,
        "result": result,
        "exists": exists_theorem["name"],
        "exists_hash": exists_theorem["hash"],
    }
    decl["hash"] = declaration_hash(decl)
    return decl


def law(rule: str, decl: JSON, args: list[JSON] | None = None) -> JSON:
    node = {"rule": rule, "name": decl["name"], "hash": decl["hash"]}
    if args is not None:
        node["args"] = args
    return node


def definition(name: str, args: list[str], result: str, statement: JSON) -> JSON:
    decl = {"kind": "definition", "name": name, "args": args, "result": result}
    decl["statement"] = statement
    decl["hash"] = declaration_hash(decl)
    return decl


def param_theorem(name: str, params: list[str], statement: JSON, proof: JSON) -> JSON:
    decl = {"kind": "theorem", "name": name, "sort_params": params}
    decl |= {"statement": statement, "proof": proof}
    decl["hash"] = declaration_hash(decl)
    decl["axioms"] = sorted(HOL)
    return decl


FUNEXT, PROPEXT = hol_axiom("hol.funext"), hol_axiom("hol.propext")
TYPEDEF_T = typedef(T, U, lam(U, pred(P, var(0))))  # T = {x : U | p x}
# R = {C : U → Prop | ∀y. C y → p y}: an underlying function type (n = 1, ρ = Prop)
TYPEDEF_R = typedef(
    R, fun(U, PROP), lam(fun(U, PROP), forall(U, imp(call(1, var(0)), pred(P, var(0)))))
)


def base() -> list[JSON]:
    return [FUNEXT, PROPEXT, sort(U), const(P, [U], PROP)]


def arith() -> list[JSON]:
    decls = [
        sort(N),
        const("arith.zero", [], N),
        const("arith.succ", [N], N),
        const("arith.add", [N, N], N),
        const("arith.mul", [N, N], N),
    ]
    return decls + [axiom(n, s) for n, s in ARITH_STATEMENTS.items()]


def check(*decls: JSON, fragment: str = "L4T", allow: tuple[str, ...] = ()) -> Any:
    policy = dict(EXTENSIONAL_AXIOMS)
    for d in decls:
        if d["kind"] == "axiom" and (d["name"] in allow or d["name"].startswith("demo.")):
            policy[d["name"]] = d["hash"]
    return check_bundle(encode(bundle(*decls, theory="demo.t", fragment=fragment)), policy)


def result_of(report: Any, name: str) -> Any:
    assert report.bundle_ok, report.bundle_error
    return next(r for r in report.results if r.name == name)


def verified(report: Any, name: str, axioms: tuple[str, ...] = HOL) -> None:
    result = result_of(report, name)
    assert result.status == VERIFIED, result.error
    assert result.axioms == axioms


def code_of(report: Any, name: str | None = None) -> str:
    if name is None:
        assert not report.bundle_ok
        return str(report.bundle_error.code)
    result = result_of(report, name)
    assert result.status == REJECTED, f"{name} was {result.status}"
    return str(result.error.code)


def message_of(report: Any, name: str) -> str:
    return str(result_of(report, name).error.message)


# --- the laws, written by hand (logic-spec §19.3) --------------------------------------

T1_T = forall(T, pred(P, app(REP_T, var(0))))
T2_T = forall(T, forall(T, imp(eq(app(REP_T, var(1)), app(REP_T, var(0))), eq(var(1), var(0)))))
T4_T_0 = forall(U, imp(pred(P, var(0)), exists(T, eq(app(REP_T, var(0)), var(1)))))
T4_T_U = forall(
    fun(U, U),
    imp(
        forall(U, pred(P, call(1, var(0)))),
        exists(fun(U, T), forall(U, eq(app(REP_T, call(1, var(0))), call(2, var(0))))),
    ),
)
T1_R = forall(R, forall(U, imp(pred(REP_R, var(1), var(0)), pred(P, var(0)))))
T2_R = forall(
    R,
    forall(
        R,
        imp(
            eq(lam(U, pred(REP_R, var(2), var(0))), lam(U, pred(REP_R, var(1), var(0)))),
            eq(var(1), var(0)),
        ),
    ),
)


def t4_true(name: str, domain: list[str], rho: str, sigmas: list[JSON]) -> JSON:
    """T4 of a typedef whose predicate is λx. ⊤ (so P(t) is ⊤), for types σ̄."""
    k, n = len(sigmas), len(domain)
    tag = "pred" if rho == PROP else "app"

    def foralls(body: JSON) -> JSON:
        for sigma in reversed(sigmas):
            body = forall(sigma, body)
        return body

    def applied(head: int, offset: int) -> JSON:  # head s̄, below `offset` more binders
        if k == 0:
            return var(head + offset)
        return call(head + offset, *(var(i + offset) for i in reversed(range(k))))

    represented: JSON = [tag, name + ".rep", [applied(k, n), *(var(i) for i in reversed(range(n)))]]
    for s in reversed(domain):
        represented = lam(s, represented)
    over = fun(*domain, rho) if domain else rho
    conclusion = exists(
        fun(*sigmas, name) if k else name, foralls(eq(represented, applied(k + 1, 0)))
    )
    return forall(fun(*sigmas, over) if k else over, imp(foralls(TRUE), conclusion))


# --- accepted declarations and laws ------------------------------------------------------


def test_typedef_laws_over_a_sort() -> None:
    decls = [
        theorem("demo.t.t1", T1_T, law("typedef_pred", TYPEDEF_T), HOL),
        theorem("demo.t.t2", T2_T, law("typedef_inj", TYPEDEF_T), HOL),
        theorem("demo.t.t4_0", T4_T_0, law("typedef_lift", TYPEDEF_T, []), HOL),
        theorem("demo.t.t4_1", T4_T_U, law("typedef_lift", TYPEDEF_T, [U]), HOL),
    ]
    report = check(*base(), TYPEDEF_T, *decls)
    assert result_of(report, T).status == ACCEPTED
    for d in decls:
        verified(report, d["name"])


def test_typedef_laws_over_a_function_type() -> None:
    """rep : R → U → Prop; rep t is written λx. rep(t, x) with shifted indices."""
    decls = [
        theorem("demo.t.r1", T1_R, law("typedef_pred", TYPEDEF_R), HOL),
        theorem("demo.t.r2", T2_R, law("typedef_inj", TYPEDEF_R), HOL),
    ]
    report = check(*base(), TYPEDEF_R, *decls)
    for d in decls:
        verified(report, d["name"])


def test_a_wrong_law_is_a_conclusion_mismatch() -> None:
    flipped = forall(
        T, forall(T, imp(eq(var(1), var(0)), eq(app(REP_T, var(1)), app(REP_T, var(0)))))
    )
    report = check(
        *base(),
        TYPEDEF_T,
        theorem("demo.t.a", forall(T, TRUE), law("typedef_pred", TYPEDEF_T), HOL),
        theorem("demo.t.b", flipped, law("typedef_inj", TYPEDEF_T), HOL),
        theorem("demo.t.c", T4_T_0, law("typedef_lift", TYPEDEF_T, [U]), HOL),  # k = 1, not 0
    )
    for name in ("demo.t.a", "demo.t.b", "demo.t.c"):
        assert code_of(report, name) == E_CONCLUSION_MISMATCH, name


def test_an_empty_typedef_is_accepted() -> None:
    """No nonemptiness proof: the predicate λx. ⊥ gives an empty sort (logic-spec §19.3)."""
    empty = typedef("demo.t.E", U, lam(U, FALSE))
    statement = forall("demo.t.E", FALSE)
    report = check(*base(), empty, theorem("demo.t.e", statement, law("typedef_pred", empty), HOL))
    verified(report, "demo.t.e")


# --- the chained example and the embeddings (logic-spec §19.6) ---------------------------


def test_embeddings_into_later_typedefs_are_accepted() -> None:
    """Int → Rat → Real: the T4 of a later typedef at an earlier one (D11 allows it)."""
    pairs = fun(T, T, PROP)
    q = typedef("demo.t.Q", pairs, lam(pairs, TRUE))  # like Rat over Int → Int → Prop
    cuts = fun("demo.t.Q", PROP)
    real = typedef("demo.t.Real", cuts, lam(cuts, TRUE))  # like Real over Rat → Prop
    into_q = t4_true("demo.t.Q", [T, T], PROP, [T])
    into_real = t4_true("demo.t.Real", ["demo.t.Q"], PROP, ["demo.t.Q"])
    self_lift = t4_true("demo.t.Q", [T, T], PROP, ["demo.t.Q", fun(U, PROP)])
    report = check(
        *base(),
        TYPEDEF_T,
        q,
        real,
        theorem("demo.t.into_q", into_q, law("typedef_lift", q, [T]), HOL),
        theorem("demo.t.into_real", into_real, law("typedef_lift", real, ["demo.t.Q"]), HOL),
        theorem("demo.t.self", self_lift, law("typedef_lift", q, ["demo.t.Q", fun(U, PROP)]), HOL),
    )
    for name in ("demo.t.into_q", "demo.t.into_real", "demo.t.self"):
        verified(report, name)


def exists_q() -> JSON:
    """∃f:U → Prop. ∀x. f x = p x, witnessed by λx. p x (no axiom)."""
    body = forall(U, eq(call(1, var(0)), pred(P, var(0))))
    proof = ex_i(body, lam(U, pred(P, var(0))), all_i(U, eq_refl(pred(P, var(0)))))
    return theorem("demo.t.exists_q", exists(fun(U, PROP), body), proof)


def test_spec_law_and_reference() -> None:
    e = exists_q()
    q = spec("demo.t.q", [U], PROP, e)
    law_q = forall(U, eq(pred("demo.t.q", var(0)), pred(P, var(0))))
    report = check(*base(), e, q, theorem("demo.t.use", law_q, law("spec", q)))
    assert result_of(report, "demo.t.q").status == ACCEPTED
    verified(report, "demo.t.use", ())


def inhabited() -> tuple[JSON, JSON]:
    """A user axiom ∃y:U. p y (no sort parameter) and the theorem restating it."""
    ax = axiom("demo.t.inhabited", exists(U, pred(P, var(0))))
    return ax, theorem("demo.t.e0", ax["statement"], ref("ax", ax), ("demo.t.inhabited",))


def test_spec_of_a_constant_inherits_the_theorem_axioms() -> None:
    ax, e0 = inhabited()
    c = spec("demo.t.c", [], U, e0)
    report = check(
        *base(),
        ax,
        e0,
        c,
        theorem("demo.t.pc", pred(P, app("demo.t.c")), law("spec", c), ("demo.t.inhabited",)),
    )
    verified(report, "demo.t.pc", ("demo.t.inhabited",))


def test_typedef_spec_typedef_chain() -> None:
    """T, a constant of T by spec from T4, then a typedef over T using it."""
    ax, _ = inhabited()
    # ∃t:T. p (rep t): from T4 (k = 0) at the witness of the axiom
    goal = exists(T, pred(P, app(REP_T, var(0))))
    lift = {"rule": "all_e", "of": law("typedef_lift", TYPEDEF_T, []), "term": var(0)}
    step = {"rule": "imp_e", "fn": lift, "arg": {"rule": "hyp", "name": "h"}}
    # from ∃t. rep t = y and p y conclude ∃t. p (rep t)
    inner = {
        "rule": "ex_e",
        "of": step,
        "name": "k",
        "body": ex_i(
            pred(P, app(REP_T, var(0))),
            var(0),
            {
                "rule": "eq_e",
                "eq": {
                    "rule": "eq_e",
                    "eq": {"rule": "hyp", "name": "k"},
                    "motive": eq(var(0), app(REP_T, var(1))),
                    "of": eq_refl(app(REP_T, var(0))),
                },
                "motive": pred(P, var(0)),
                "of": {"rule": "hyp", "name": "h"},
            },
        ),
    }
    proof = {"rule": "ex_e", "of": ref("ax", ax), "name": "h", "body": inner}
    e1 = theorem("demo.t.e1", goal, proof, ("demo.t.inhabited", *HOL))
    c = spec("demo.t.c", [], T, e1)
    later = typedef("demo.t.S", T, lam(T, eq(var(0), app("demo.t.c"))))
    use = theorem(
        "demo.t.s1",
        forall("demo.t.S", eq(app("demo.t.S.rep", var(0)), app("demo.t.c"))),
        law("typedef_pred", later),
        HOL,
    )
    report = check(*base(), TYPEDEF_T, ax, e1, c, later, use)
    verified(report, "demo.t.e1", ("demo.t.inhabited", *HOL))
    assert result_of(report, "demo.t.c").status == ACCEPTED
    assert result_of(report, "demo.t.S").status == ACCEPTED
    verified(report, "demo.t.s1")


# --- fragment and structure ----------------------------------------------------------------


def test_l4t_constructs_outside_l4t() -> None:
    assert code_of(check(*base(), TYPEDEF_T, fragment="L4")) == E_FRAGMENT
    e = exists_q()
    assert code_of(check(*base(), e, spec("demo.t.q", [U], PROP, e), fragment="L4")) == E_FRAGMENT
    use = theorem("demo.t.u", T1_T, law("typedef_pred", TYPEDEF_T), HOL)
    assert code_of(check(*base(), use, fragment="L4")) == E_FRAGMENT


def test_lift_args_must_be_an_array_of_types() -> None:
    bad = theorem("demo.t.u", T4_T_U, law("typedef_lift", TYPEDEF_T, U), HOL)  # type: ignore[arg-type]
    assert code_of(check(*base(), TYPEDEF_T, bad)) == E_FORMAT
    bad = theorem("demo.t.u", T4_T_U, law("typedef_lift", TYPEDEF_T, [["fun", U]]), HOL)
    assert code_of(check(*base(), TYPEDEF_T, bad)) == E_FORMAT


def test_names_of_the_sort_and_rep_must_be_new() -> None:
    assert code_of(check(*base(), sort(T), TYPEDEF_T)) == E_DUPLICATE_DECL
    assert code_of(check(*base(), TYPEDEF_T, const(REP_T, [U], U))) == E_DUPLICATE_DECL


# --- typedef declarations (kernel-spec §20.2) ---------------------------------------------


def test_the_underlying_type_has_the_allowed_shape() -> None:
    for over, code in [
        (fun(fun(U, U), PROP), E_DEFINITION),  # a function-typed argument
        (fun(PROP, U), E_DEFINITION),  # Prop as an argument
        ("A", E_DEFINITION),  # a sort parameter
        (fun(U, "A"), E_DEFINITION),
        (W, E_UNKNOWN_DECL),  # not declared
    ]:
        decl = typedef("demo.t.X", over, lam(over, TRUE))
        report = check(*base(), decl)
        assert code_of(report, "demo.t.X") == code, over
        if over == fun(fun(U, U), PROP):
            assert "S1 →" in message_of(report, "demo.t.X")
    ok = typedef("demo.t.X", fun(U, U, U), lam(fun(U, U, U), TRUE))  # ρ a sort, n = 2
    assert result_of(check(*base(), ok), "demo.t.X").status == ACCEPTED


def test_the_predicate_is_closed_and_well_typed() -> None:
    cases = [
        (lam(U, ["atom", "Q"]), E_DEFINITION),  # a schematic variable
        (lam(U, pred(P, var(1))), E_DEFINITION),  # a free index
        (lam(U, var(0)), E_TYPE),  # U → U, not U → Prop
        (lam(W, TRUE), E_UNKNOWN_DECL),  # an undeclared sort
        (lam(U, exists(T, TRUE)), E_UNKNOWN_DECL),  # the sort being defined
        (lam(U, pred(REP_T, var(0))), E_UNKNOWN_DECL),  # its rep
    ]
    for predicate, code in cases:
        decl = typedef(T, U, predicate)
        assert code_of(check(*base(), decl), T) == code, predicate


def test_a_typedef_needs_the_standard_extensionality_axioms() -> None:
    for missing in (FUNEXT, PROPEXT):
        decls = [d for d in base() if d is not missing]
        report = check(*decls, TYPEDEF_T)
        assert code_of(report, T) == E_DEFINITION
        assert missing["name"] in message_of(report, T)
    other = axiom("hol.propext", forall(PROP, imp(var(0), var(0))))  # another statement
    report = check(FUNEXT, other, sort(U), const(P, [U], PROP), TYPEDEF_T, allow=("hol.propext",))
    assert code_of(report, T) == E_DEFINITION


# --- D8: axioms with sort parameters ---------------------------------------------------------


def polymorphic_axiom() -> JSON:
    """∃x:A. x = x, which with an empty typedef proves ⊥ (logic-spec §19.6)."""
    decl = {"kind": "axiom", "name": "demo.t.nonempty", "sort_params": ["A"]}
    decl["statement"] = exists("A", eq(var(0), var(0)))
    decl["hash"] = declaration_hash(decl)
    return decl


def test_d8_rejects_polymorphic_user_axioms_with_a_typedef() -> None:
    report = check(*base(), polymorphic_axiom(), TYPEDEF_T)  # allowed by the policy
    assert code_of(report) == E_DEFINITION
    assert "demo.t.nonempty" in report.bundle_error.message
    assert check(*base(), polymorphic_axiom()).bundle_ok  # without a typedef: no D8


def test_d8_identifies_funext_by_hash() -> None:
    renamed = copy.deepcopy(FUNEXT)
    renamed["name"] = "demo.t.funext"
    renamed["hash"] = declaration_hash({k: v for k, v in renamed.items() if k != "hash"})
    assert code_of(check(*base(), renamed, TYPEDEF_T)) == E_DEFINITION


# --- D9: constants over a typedef -----------------------------------------------------------


def test_d9_rejects_constants_over_a_typedef() -> None:
    for args, result in (([], T), ([T], PROP), ([U], T)):
        report = check(*base(), TYPEDEF_T, const("demo.t.c", args, result))
        assert code_of(report, "demo.t.c") == E_DEFINITION, (args, result)
    report = check(*base(), TYPEDEF_T, const("demo.t.c", [U], U))
    assert result_of(report, "demo.t.c").status == ACCEPTED


# --- D10: recursive definitions -----------------------------------------------------------


def S(t: JSON) -> JSON:
    return app("arith.succ", t)


Z: JSON = app("arith.zero")


def recursion(name: str, base_value: JSON) -> JSON:
    """name(0) = base_value, name(S n) = name(n)."""
    statement = [
        "and",
        eq(app(name, Z), base_value),
        forall(N, eq(app(name, S(var(0))), app(name, var(0)))),
    ]
    return definition(name, [N], U, statement)


def test_d10_rejects_recursion_over_extension_symbols() -> None:
    ax, e0 = inhabited()
    c = spec("demo.t.c", [], U, e0)
    h = definition("demo.t.h", [], U, eq(app("demo.t.h"), app("demo.t.c")))  # explicit: allowed
    over_t = [
        "and",
        forall(T, eq(app("demo.t.f", var(0), Z), app(REP_T, var(0)))),
        forall(
            T, forall(N, eq(app("demo.t.f", var(1), S(var(0))), app("demo.t.f", var(1), var(0))))
        ),
    ]
    ident = [
        "and",
        forall(T, eq(app("demo.t.ident", var(0), Z), var(0))),
        forall(
            T,
            forall(
                N, eq(app("demo.t.ident", var(1), S(var(0))), app("demo.t.ident", var(1), var(0)))
            ),
        ),
    ]
    report = check(
        *base(),
        *arith(),
        TYPEDEF_T,
        ax,
        e0,
        c,
        h,
        const("demo.t.u0", [], U),
        recursion("demo.t.direct", app("demo.t.c")),  # the body uses a spec constant
        recursion("demo.t.indirect", app("demo.t.h")),  # through an explicit definition
        definition("demo.t.f", [T, N], U, over_t),  # the signature has a typedef sort
        definition("demo.t.ident", [T, N], T, ident),  # no constant: only the sort T
        recursion("demo.t.plain", app("demo.t.u0")),
        definition("demo.t.d", [T], U, forall(T, eq(app("demo.t.d", var(0)), app(REP_T, var(0))))),
    )
    assert result_of(report, "demo.t.h").status == ACCEPTED
    for name in ("demo.t.direct", "demo.t.indirect", "demo.t.f", "demo.t.ident"):
        assert code_of(report, name) == E_DEFINITION, name
    for name in ("demo.t.plain", "demo.t.d"):
        assert result_of(report, name).status == ACCEPTED, name


# --- D11: the types of a T4 instance --------------------------------------------------------


def test_d11_rejects_later_sorts_and_sort_parameters() -> None:
    later = typedef("demo.t.T2", T, lam(T, TRUE))
    statement = T4_T_U  # the instance does not matter: the reference is rejected first
    cases = {
        "demo.t.w": theorem("demo.t.w", statement, law("typedef_lift", TYPEDEF_T, [W]), HOL),
        "demo.t.t2": theorem(
            "demo.t.t2", statement, law("typedef_lift", TYPEDEF_T, ["demo.t.T2"]), HOL
        ),
        "demo.t.dom": theorem(
            "demo.t.dom", statement, law("typedef_lift", TYPEDEF_T, [fun(W, U)]), HOL
        ),
        "demo.t.inner": theorem(
            "demo.t.inner", statement, law("typedef_lift", TYPEDEF_T, [fun(U, fun(PROP, W))]), HOL
        ),
        "demo.t.param": param_theorem(
            "demo.t.param", ["A"], statement, law("typedef_lift", TYPEDEF_T, ["A"])
        ),
        "demo.t.hidden": param_theorem(
            "demo.t.hidden", ["A"], statement, law("typedef_lift", TYPEDEF_T, [fun(U, "A")])
        ),
    }
    report = check(*base(), TYPEDEF_T, sort(W), later, *cases.values())
    for name in cases:
        assert code_of(report, name) == E_DEFINITION, name
    undeclared = theorem("demo.t.z", statement, law("typedef_lift", TYPEDEF_T, ["demo.t.Z"]), HOL)
    assert code_of(check(*base(), TYPEDEF_T, undeclared), "demo.t.z") == E_UNKNOWN_DECL


# --- reference nodes and spec declarations ---------------------------------------------------


def test_reference_nodes_check_name_and_hash() -> None:
    wrong_hash = law("typedef_pred", TYPEDEF_T)
    wrong_hash["hash"] = "sha256:" + "0" * 64
    e = exists_q()
    q = spec("demo.t.q", [U], PROP, e)
    spec_hash = law("spec", q)
    spec_hash["hash"] = "sha256:" + "0" * 64
    report = check(
        *base(),
        TYPEDEF_T,
        e,
        q,
        theorem("demo.t.h", T1_T, wrong_hash, HOL),
        theorem("demo.t.s", T1_T, law("typedef_pred", sort(U)), HOL),  # a sort, not a typedef
        theorem("demo.t.x", T1_T, law("spec", TYPEDEF_T)),  # a typedef, not a spec
        theorem("demo.t.y", T1_T, law("typedef_inj", q), HOL),  # a spec, not a typedef
        theorem("demo.t.k", T1_T, spec_hash),
    )
    assert code_of(report, "demo.t.h") == E_HASH_MISMATCH
    assert code_of(report, "demo.t.k") == E_HASH_MISMATCH
    for name in ("demo.t.s", "demo.t.x", "demo.t.y"):
        assert code_of(report, name) == E_UNKNOWN_DECL, name


def test_spec_declaration_checks() -> None:
    e = exists_q()
    ax, e0 = inhabited()
    not_exists = theorem(
        "demo.t.nx",
        TRUE,
        {"rule": "imp_i", "name": "h", "hyp": FALSE, "body": {"rule": "hyp", "name": "h"}},
    )
    with_atom_body = exists(U, imp(["atom", "Q"], ["atom", "Q"]))
    with_atom = theorem(
        "demo.t.atom",
        with_atom_body,
        {
            "rule": "ex_e",
            "of": ref("ax", ax),
            "name": "h",
            "body": ex_i(
                imp(["atom", "Q"], ["atom", "Q"]),
                var(0),
                {
                    "rule": "imp_i",
                    "name": "g",
                    "hyp": ["atom", "Q"],
                    "body": {"rule": "hyp", "name": "g"},
                },
            ),
        },
        ("demo.t.inhabited",),
    )
    polymorphic = param_theorem(
        "demo.t.poly",
        ["A"],
        exists(fun("A", PROP), TRUE),
        ex_i(
            TRUE,
            lam("A", TRUE),
            {"rule": "imp_i", "name": "h", "hyp": FALSE, "body": {"rule": "hyp", "name": "h"}},
        ),
    )
    polymorphic["axioms"] = []
    # a sort parameter that does not occur in the type of the ∃ (kernel-spec §20.2)
    hidden_param = param_theorem(
        "demo.t.hidden",
        ["A"],
        exists(fun(U, PROP), forall("A", eq(var(0), var(0)))),
        ex_i(forall("A", eq(var(0), var(0))), lam(U, TRUE), all_i("A", eq_refl(var(0)))),
    )
    hidden_param["axioms"] = []
    # ∀ instead of ∃, with the right type
    universal = theorem(
        "demo.t.universal",
        forall(fun(U, PROP), eq(var(0), var(0))),
        all_i(fun(U, PROP), eq_refl(var(0))),
    )
    stale = spec("demo.t.stale", [U], PROP, e)
    stale["exists_hash"] = "sha256:" + "0" * 64
    stale["hash"] = declaration_hash({k: v for k, v in stale.items() if k != "hash"})
    later_theorem = exists_q()
    later_theorem["name"] = "demo.t.later"
    later_theorem["hash"] = declaration_hash(
        {k: v for k, v in later_theorem.items() if k not in ("hash", "axioms")}
    )
    cases = {
        "demo.t.s1": (spec("demo.t.s1", [U], PROP, not_exists), E_DEFINITION),
        "demo.t.s2": (spec("demo.t.s2", [U], U, e), E_DEFINITION),  # type is U → Prop
        "demo.t.s3": (spec("demo.t.s3", [], PROP, e), E_DEFINITION),
        "demo.t.s4": (spec("demo.t.s4", [U], PROP, polymorphic), E_DEFINITION),
        "demo.t.s5": (spec("demo.t.s5", [], U, with_atom), E_DEFINITION),
        "demo.t.s10": (spec("demo.t.s10", [U], PROP, hidden_param), E_DEFINITION),
        "demo.t.s11": (spec("demo.t.s11", [U], PROP, universal), E_DEFINITION),
        "demo.t.s6": (spec("demo.t.s6", [W], PROP, e), E_UNKNOWN_DECL),
        "demo.t.s7": (spec("demo.t.s7", [U], PROP, later_theorem), E_UNKNOWN_DECL),
        "demo.t.s8": (spec("demo.t.s8", [U], W, e), E_UNKNOWN_DECL),
        "demo.t.stale": (stale, E_HASH_MISMATCH),
        "demo.t.s9": (
            spec("demo.t.s9", [U], PROP, axiom("demo.t.inhabited", ax["statement"])),
            E_UNKNOWN_DECL,
        ),
    }
    report = check(
        *base(),
        ax,
        e,
        e0,
        not_exists,
        with_atom,
        polymorphic,
        hidden_param,
        universal,
        *(d for d, _ in cases.values()),
        later_theorem,
    )
    for name, (_, code) in cases.items():
        assert code_of(report, name) == code, name
    del e0


def test_a_rejected_existence_theorem_rejects_the_spec() -> None:
    e = exists_q()
    e["axioms"] = ["hol.funext"]  # recorded axioms do not match
    report = check(*base(), e, spec("demo.t.q", [U], PROP, e))
    assert code_of(report, e["name"]) != ""
    assert code_of(report, "demo.t.q") == E_UNKNOWN_DECL
