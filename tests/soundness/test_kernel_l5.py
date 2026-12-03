"""Fragment L5: inductive datatypes and polymorphic constants (kernel-spec §21,
logic-spec §20).

The expected laws are written out by hand (de Bruijn indices) so that the kernel's
computation is checked against an independent encoding. Each new check of §21 is
confirmed by mutation: disabling it makes a test here fail (kernel-spec §21.9)."""

import copy
import shutil
import subprocess
from pathlib import Path
from typing import Any

import pytest

from axiomweave.backends.lean import check_axioms, export_lean
from axiomweave.kernel import ACCEPTED, EXTENSIONAL_AXIOMS, REJECTED, VERIFIED, check_bundle
from axiomweave.kernel.axioms import ARITH_STATEMENTS, CHOICE_STATEMENTS, HOL_STATEMENTS
from axiomweave.kernel.certificate import declaration_hash
from axiomweave.kernel.errors import (
    E_CONCLUSION_MISMATCH,
    E_DEFINITION,
    E_DUPLICATE_DECL,
    E_FORMAT,
    E_FRAGMENT,
    E_HASH_MISMATCH,
    E_NAME,
    E_TYPE,
    E_UNKNOWN_DECL,
)
from tests.helpers import (
    FALSE,
    and_,
    app,
    axiom,
    bundle,
    const,
    encode,
    eq,
    forall,
    imp,
    pred,
    sort,
    theorem,
    var,
)

JSON = Any
PROP = "prop"
N = "arith.Nat"
Z = app("arith.zero")
UC = "hol.choice.unique_choice"
HOL = ("hol.funext", "hol.propext")
REC = (*HOL, UC)
NAT_REC_AXIOMS = (*REC, "arith.induction", "arith.succ_inj", "arith.succ_ne_zero")

LIST, NIL, CONS = "demo.l.List", "demo.l.List.nil", "demo.l.List.cons"
OPT, NONE, SOME = "demo.l.Option", "demo.l.Option.none", "demo.l.Option.some"
COLOR, RED, GREEN = "demo.l.Color", "demo.l.Color.red", "demo.l.Color.green"
EMPTY = "demo.l.Empty"
NR = "arith.Nat.rec"


def S(t: JSON) -> JSON:
    return app("arith.succ", t)


def fun(*types: JSON) -> JSON:
    result = types[-1]
    for t in reversed(types[:-1]):
        result = ["fun", t, result]
    return result


def ty(name: str, *args: JSON) -> JSON:
    return ["ty", name, list(args)]


def papp(name: str, types: list[JSON], *args: JSON) -> JSON:
    return ["papp", name, types, list(args)]


def call(index: int, *args: JSON) -> JSON:
    return ["call", index, list(args)]


def lam(t: JSON, body: JSON) -> JSON:
    return ["lam", t, body]


def standard(name: str, statements: dict[str, JSON]) -> JSON:
    decl = {"kind": "axiom", "name": name, **copy.deepcopy(statements[name])}
    decl["hash"] = declaration_hash(decl)
    return decl


def inductive(name: str, params: list[str], ctors: list[tuple[str, list[JSON]]]) -> JSON:
    decl = {
        "kind": "inductive",
        "name": name,
        "params": params,
        "constructors": [{"name": c, "args": a} for c, a in ctors],
    }
    decl["hash"] = declaration_hash(decl)
    return decl


def definition(
    name: str, args: list[JSON], result: JSON, statement: JSON, type_params: list[str] | None = None
) -> JSON:
    decl: dict[str, JSON] = {"kind": "definition", "name": name, "args": args, "result": result}
    if type_params is not None:
        decl["type_params"] = type_params
    decl["statement"] = statement
    decl["hash"] = declaration_hash(decl)
    return decl


def param_theorem(
    name: str, params: list[str], statement: JSON, proof: JSON, axioms: tuple[str, ...]
) -> JSON:
    decl = {"kind": "theorem", "name": name, "sort_params": params}
    decl |= {"statement": statement, "proof": proof}
    decl["hash"] = declaration_hash(decl)
    decl["axioms"] = sorted(axioms)
    return decl


def node(rule: str, decl: JSON, types: list[JSON], **fields: JSON) -> JSON:
    return {"rule": rule, "name": decl["name"], "hash": decl["hash"], **fields, "types": types}


FUNEXT = standard("hol.funext", HOL_STATEMENTS)
PROPEXT = standard("hol.propext", HOL_STATEMENTS)
UNIQUE = standard(UC, CHOICE_STATEMENTS)
LIST_DECL = inductive(LIST, ["A"], [(NIL, []), (CONS, ["A", ty(LIST, "A")])])
OPT_DECL = inductive(OPT, ["A"], [(NONE, []), (SOME, ["A"])])
COLOR_DECL = inductive(COLOR, [], [(RED, []), (GREEN, [])])
EMPTY_DECL = inductive(EMPTY, [], [])
LN = ty(LIST, N)


def arith() -> list[JSON]:
    decls = [
        sort(N),
        const("arith.zero", [], N),
        const("arith.succ", [N], N),
        const("arith.add", [N, N], N),
        const("arith.mul", [N, N], N),
    ]
    return decls + [axiom(n, s) for n, s in ARITH_STATEMENTS.items()]


def base(choice: bool = True) -> list[JSON]:
    return [*arith(), FUNEXT, PROPEXT, *([UNIQUE] if choice else [])]


def check(*decls: JSON, fragment: str = "L5") -> Any:
    policy = dict(EXTENSIONAL_AXIOMS)
    for d in decls:
        if d["kind"] == "axiom" and d["name"].startswith("demo."):
            policy[d["name"]] = d["hash"]
    return check_bundle(encode(bundle(*decls, theory="demo.l", fragment=fragment)), policy)


def result_of(report: Any, name: str) -> Any:
    assert report.bundle_ok, report.bundle_error
    return next(r for r in report.results if r.name == name)


def verified(report: Any, name: str, axioms: tuple[str, ...] = HOL) -> None:
    result = result_of(report, name)
    assert result.status == VERIFIED, result.error
    assert result.axioms == tuple(sorted(axioms))


def code_of(report: Any, name: str | None = None) -> str:
    if name is None:
        assert not report.bundle_ok, "the bundle was accepted"
        return str(report.bundle_error.code)
    result = result_of(report, name)
    assert result.status == REJECTED, f"{name} was {result.status}"
    return str(result.error.code)


# --- the laws, written by hand (kernel-spec §21.5) --------------------------------------

# I2 of Color: red ≠ green (no binders)
DISTINCT_COLOR = imp(eq(app(RED), app(GREEN)), FALSE)
# I1 of cons at Nat: ∀a1 a2 b1 b2. cons a1 a2 = cons b1 b2 → a1 = b1 ∧ a2 = b2
INJ_CONS = forall(
    N,
    forall(
        LN,
        forall(
            N,
            forall(
                LN,
                imp(
                    eq(papp(CONS, [N], var(3), var(2)), papp(CONS, [N], var(1), var(0))),
                    and_(eq(var(3), var(1)), eq(var(2), var(0))),
                ),
            ),
        ),
    ),
)
# I2 of nil, cons at a sort parameter A: ∀b1 b2. nil = cons b1 b2 → ⊥
DISTINCT_NIL_CONS = forall(
    "A",
    forall(
        ty(LIST, "A"),
        imp(eq(papp(NIL, ["A"]), papp(CONS, ["A"], var(1), var(0))), FALSE),
    ),
)
# I3 of List at Nat
INDUCT_LIST = forall(
    fun(LN, PROP),
    imp(
        call(0, papp(NIL, [N])),
        imp(
            forall(N, forall(LN, imp(call(2, var(0)), call(2, papp(CONS, [N], var(1), var(0)))))),
            forall(LN, call(1, var(0))),
        ),
    ),
)
# I3 of Empty: ∀P. ∀x. P x
INDUCT_EMPTY = forall(fun(EMPTY, PROP), forall(EMPTY, call(1, var(0))))
# I4 of List at Nat with result Nat: F1 = Nat, F2 = Nat → List Nat → Nat → Nat


def rec_list(f1: JSON, f2: JSON, u: JSON) -> JSON:
    return papp(LIST + ".rec", [N, N], f1, f2, u)


REC_NIL = forall(N, forall(fun(N, LN, N, N), eq(rec_list(var(1), var(0), papp(NIL, [N])), var(1))))
REC_CONS = forall(
    N,
    forall(
        fun(N, LN, N, N),
        forall(
            N,
            forall(
                LN,
                eq(
                    rec_list(var(3), var(2), papp(CONS, [N], var(1), var(0))),
                    call(2, var(1), var(0), rec_list(var(3), var(2), var(0))),
                ),
            ),
        ),
    ),
)
# N with result Prop
STEP_PROP = fun(N, PROP, PROP)
NAT_REC_ZERO = forall(PROP, forall(STEP_PROP, eq(papp(NR, [PROP], var(1), var(0), Z), var(1))))
NAT_REC_SUCC = forall(
    PROP,
    forall(
        STEP_PROP,
        forall(
            N,
            eq(
                papp(NR, [PROP], var(2), var(1), S(var(0))),
                call(1, var(0), papp(NR, [PROP], var(2), var(1), var(0))),
            ),
        ),
    ),
)
# get_or[A](d, o) = Option.rec[A, A](d, λa. a, o)
GET_OR_EQ = forall(
    "A",
    forall(
        ty(OPT, "A"),
        eq(
            papp("demo.l.get_or", ["A"], var(1), var(0)),
            papp(OPT + ".rec", ["A", "A"], var(1), lam("A", var(0)), var(0)),
        ),
    ),
)
GET_OR = definition("demo.l.get_or", ["A", ty(OPT, "A")], "A", GET_OR_EQ, ["A"])


# --- accepted declarations and laws ------------------------------------------------------


def test_datatypes_are_accepted() -> None:
    report = check(*base(), LIST_DECL, OPT_DECL, COLOR_DECL, EMPTY_DECL)
    for name in (LIST, OPT, COLOR, EMPTY):
        assert result_of(report, name).status == ACCEPTED


def test_constructor_laws() -> None:
    decls = [
        theorem(
            "demo.l.colors", DISTINCT_COLOR, node("ind_distinct", COLOR_DECL, [], ctors=[0, 1]), HOL
        ),
        theorem("demo.l.inj", INJ_CONS, node("ind_inj", LIST_DECL, [N], ctor=1), HOL),
        theorem("demo.l.induct", INDUCT_LIST, node("ind_induct", LIST_DECL, [N]), HOL),
        theorem("demo.l.empty", INDUCT_EMPTY, node("ind_induct", EMPTY_DECL, []), HOL),
    ]
    report = check(*base(choice=False), LIST_DECL, COLOR_DECL, EMPTY_DECL, *decls)
    for d in decls:
        verified(report, d["name"])  # no unique choice needed


def test_rules_at_a_sort_parameter() -> None:
    """The rules of a datatype are uniform, so a polymorphic theorem may use them at its
    own parameters (no C3-like restriction)."""
    law = node("ind_distinct", LIST_DECL, ["A"], ctors=[0, 1])
    decl = param_theorem("demo.l.nil_cons", ["A"], DISTINCT_NIL_CONS, law, HOL)
    report = check(*base(), LIST_DECL, decl)
    verified(report, "demo.l.nil_cons")


def test_recursor_laws_depend_on_unique_choice() -> None:
    decls = [
        theorem("demo.l.rec_nil", REC_NIL, node("ind_rec", LIST_DECL, [N, N], ctor=0), REC),
        theorem("demo.l.rec_cons", REC_CONS, node("ind_rec", LIST_DECL, [N, N], ctor=1), REC),
    ]
    report = check(*base(), LIST_DECL, *decls)
    for d in decls:
        verified(report, d["name"], REC)


def test_recursor_of_nat_with_result_prop() -> None:
    decls = [
        theorem(
            "demo.l.zero",
            NAT_REC_ZERO,
            {"rule": "nat_rec", "ctor": 0, "types": [PROP]},
            NAT_REC_AXIOMS,
        ),
        theorem(
            "demo.l.succ",
            NAT_REC_SUCC,
            {"rule": "nat_rec", "ctor": 1, "types": [PROP]},
            NAT_REC_AXIOMS,
        ),
    ]
    report = check(*base(), *decls)
    for d in decls:
        verified(report, d["name"], NAT_REC_AXIOMS)


def test_polymorphic_definition() -> None:
    use_poly = param_theorem(
        "demo.l.get_or_eq",
        ["A"],
        GET_OR_EQ,
        {"rule": "def", "name": GET_OR["name"], "hash": GET_OR["hash"], "types": ["A"]},
        (),
    )
    get_or_nat = forall(
        N,
        forall(
            ty(OPT, N),
            eq(
                papp("demo.l.get_or", [N], var(1), var(0)),
                papp(OPT + ".rec", [N, N], var(1), lam(N, var(0)), var(0)),
            ),
        ),
    )
    use_nat = theorem(
        "demo.l.get_or_nat",
        get_or_nat,
        {"rule": "def", "name": GET_OR["name"], "hash": GET_OR["hash"], "types": [N]},
        (),
    )
    report = check(*base(), OPT_DECL, GET_OR, use_poly, use_nat)
    assert result_of(report, "demo.l.get_or").status == ACCEPTED
    verified(report, "demo.l.get_or_eq", ())
    verified(report, "demo.l.get_or_nat", ())


def test_two_params_tree_function_arg_and_capture_avoidance() -> None:
    """Two-parameter Prod, binary Tree (2 recursive args), function-typed constructor arg,
    Prop-returning definitions, and capture avoidance in ind_rec."""
    prod_name, pair_name = "demo.l.Prod", "demo.l.Prod.pair"
    prod_decl = inductive(prod_name, ["A", "B"], [(pair_name, ["A", "B"])])
    tree_name, leaf_name, node_name = "demo.l.Tree", "demo.l.Tree.leaf", "demo.l.Tree.node"
    tree_decl = inductive(
        tree_name,
        ["A"],
        [(leaf_name, []), (node_name, ["A", ty(tree_name, "A"), ty(tree_name, "A")])],
    )
    wrap_name, mk_name = "demo.l.Wrap", "demo.l.Wrap.mk"
    wrap_decl = inductive(wrap_name, [], [(mk_name, [fun(N, N)])])

    # fst[A, B](p) = Prod.rec[A, B, A](λa b. a, p)
    fst_eq = forall(
        ty(prod_name, "A", "B"),
        eq(
            papp("demo.l.fst", ["A", "B"], var(0)),
            papp(prod_name + ".rec", ["A", "B", "A"], lam("A", lam("B", var(1))), var(0)),
        ),
    )
    fst_def = definition("demo.l.fst", [ty(prod_name, "A", "B")], "A", fst_eq, ["A", "B"])

    # Monomorphic Prop-returning explicit definition (uses 'pred' on LHS)
    is_red_eq = forall(COLOR, eq(pred("demo.l.is_red", var(0)), eq(var(0), app(RED))))
    is_red_def = definition("demo.l.is_red", [COLOR], PROP, is_red_eq)

    # Polymorphic Prop-returning explicit definition (uses 'papp' on LHS)
    is_none_eq = forall(
        ty(OPT, "A"), eq(papp("demo.l.is_none", ["A"], var(0)), eq(var(0), papp(NONE, ["A"])))
    )
    is_none_def = definition("demo.l.is_none", [ty(OPT, "A")], PROP, is_none_eq, ["A"])

    # Tree induction (2 recursive arguments in order)
    tn = ty(tree_name, N)
    tree_induct = forall(
        fun(tn, PROP),
        imp(
            call(0, papp(leaf_name, [N])),
            imp(
                forall(
                    N,
                    forall(
                        tn,
                        forall(
                            tn,
                            imp(
                                call(3, var(1)),
                                imp(
                                    call(3, var(0)),
                                    call(3, papp(node_name, [N], var(2), var(1), var(0))),
                                ),
                            ),
                        ),
                    ),
                ),
                forall(tn, call(1, var(0))),
            ),
        ),
    )

    # Tree recursor for node (2 recursive calls in order)
    def rec_tree(f1: JSON, f2: JSON, u: JSON) -> JSON:
        return papp(tree_name + ".rec", [N, N], f1, f2, u)

    tree_rec_node = forall(
        N,
        forall(
            fun(N, tn, tn, N, N, N),
            forall(
                N,
                forall(
                    tn,
                    forall(
                        tn,
                        eq(
                            rec_tree(var(4), var(3), papp(node_name, [N], var(2), var(1), var(0))),
                            call(
                                3,
                                var(2),
                                var(1),
                                var(0),
                                rec_tree(var(4), var(3), var(1)),
                                rec_tree(var(4), var(3), var(0)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )

    # Wrap injectivity (function-typed constructor arg)
    wrap_inj = forall(
        fun(N, N),
        forall(
            fun(N, N),
            imp(eq(app(mk_name, var(1)), app(mk_name, var(0))), eq(var(1), var(0))),
        ),
    )

    # Capture avoidance: List[B] with result type A inside a theorem with sort_params=["A", "B"]
    lb = ty(LIST, "B")
    swap_rec_nil = forall(
        "A",
        forall(
            fun("B", lb, "A", "A"),
            eq(papp(LIST + ".rec", ["B", "A"], var(1), var(0), papp(NIL, ["B"])), var(1)),
        ),
    )

    decls = [
        prod_decl,
        tree_decl,
        wrap_decl,
        fst_def,
        is_red_def,
        is_none_def,
        theorem("demo.l.tree_ind", tree_induct, node("ind_induct", tree_decl, [N]), HOL),
        theorem("demo.l.tree_rec", tree_rec_node, node("ind_rec", tree_decl, [N, N], ctor=1), REC),
        theorem("demo.l.wrap_inj", wrap_inj, node("ind_inj", wrap_decl, [], ctor=0), HOL),
        param_theorem(
            "demo.l.swap_rec",
            ["A", "B"],
            swap_rec_nil,
            node("ind_rec", LIST_DECL, ["B", "A"], ctor=0),
            REC,
        ),
    ]
    report = check(*base(), LIST_DECL, OPT_DECL, COLOR_DECL, *decls)
    for name in (prod_name, tree_name, wrap_name, "demo.l.fst", "demo.l.is_red", "demo.l.is_none"):
        assert result_of(report, name).status == ACCEPTED
    verified(report, "demo.l.tree_ind", HOL)
    verified(report, "demo.l.tree_rec", REC)
    verified(report, "demo.l.wrap_inj", HOL)
    verified(report, "demo.l.swap_rec", REC)


def test_function_returning_recursor_and_definition_application() -> None:
    """Recursor with function result type γ = Nat → Nat and function-returning definitions
    can be over-applied in app/papp and substituted via hereditary substitution."""
    fn_type = fun(N, N)
    # Monomorphic L5 definition returning a function type: const_fn(x) = λy. x
    const_fn_eq = forall(N, eq(app("demo.l.const_fn", var(0)), lam(N, var(1))))
    const_fn_def = definition("demo.l.const_fn", [N], fn_type, const_fn_eq)

    # Apply const_fn(0) to 0 using over-applied app and hereditary substitution via all_e
    id_fn = theorem(
        "demo.l.fn_refl",
        forall(fn_type, eq(call(0, Z), call(0, Z))),
        {
            "rule": "all_i",
            "sort": fn_type,
            "body": {"rule": "eq_refl", "term": call(0, Z)},
        },
        (),
    )
    use_app = theorem(
        "demo.l.use_app",
        eq(app("demo.l.const_fn", Z, Z), app("demo.l.const_fn", Z, Z)),
        {
            "rule": "all_e",
            "of": {"rule": "thm", "name": id_fn["name"], "hash": id_fn["hash"], "subst": {}},
            "term": app("demo.l.const_fn", Z),
        },
        (),
    )

    # nat_rec with result type Nat → Nat, applied via all_e (hereditary substitution on papp)
    step_fn = fun(N, fn_type, fn_type)
    z_fn = lam(N, var(0))
    s_fn = lam(N, lam(fn_type, var(0)))
    natrec_term = papp(NR, [fn_type], z_fn, s_fn, Z)
    natrec_applied = papp(NR, [fn_type], z_fn, s_fn, Z, Z)
    use_natrec = theorem(
        "demo.l.use_natrec",
        eq(natrec_applied, natrec_applied),
        {
            "rule": "all_e",
            "of": {"rule": "thm", "name": id_fn["name"], "hash": id_fn["hash"], "subst": {}},
            "term": natrec_term,
        },
        (),
    )
    # Also verify nat_rec law at result type Nat → Nat
    natrec_zero_fn = forall(
        fn_type,
        forall(step_fn, eq(papp(NR, [fn_type], var(1), var(0), Z), var(1))),
    )
    law_fn = theorem(
        "demo.l.natrec_fn",
        natrec_zero_fn,
        {"rule": "nat_rec", "ctor": 0, "types": [fn_type]},
        NAT_REC_AXIOMS,
    )
    report = check(*base(), const_fn_def, id_fn, use_app, use_natrec, law_fn)
    assert result_of(report, "demo.l.const_fn").status == ACCEPTED
    verified(report, "demo.l.use_app", ())
    verified(report, "demo.l.use_natrec", ())
    verified(report, "demo.l.natrec_fn", NAT_REC_AXIOMS)


def test_datatype_with_typedef_arg_and_d10_propagation() -> None:
    """A datatype whose constructor takes a typedef sort is accepted, and marks itself
    as an extension so primitive recursion cannot depend on it (E7, D10)."""
    positive = {
        "kind": "typedef",
        "name": "demo.l.Pos",
        "over": N,
        "pred": lam(N, ["imp", eq(var(0), Z), FALSE]),
    }
    positive["hash"] = declaration_hash(positive)
    box_decl = inductive("demo.l.Box", [], [("demo.l.Box.mk", ["demo.l.Pos"])])
    # Primitive recursion returning Box must be rejected by D10
    bad_rec = definition(
        "demo.l.bad_rec",
        ["demo.l.Box", N],
        "demo.l.Box",
        and_(
            forall("demo.l.Box", eq(app("demo.l.bad_rec", var(0), Z), var(0))),
            forall(
                "demo.l.Box",
                forall(
                    N,
                    eq(
                        app("demo.l.bad_rec", var(1), S(var(0))),
                        app("demo.l.bad_rec", var(1), var(0)),
                    ),
                ),
            ),
        ),
    )
    # Explicit definition mentioning Pos ONLY via papp type argument marks itself as extension;
    # a later primitive recursion calling it must be rejected by D10
    phantom = definition(
        "demo.l.phantom",
        [N],
        N,
        forall(N, eq(papp("demo.l.phantom", ["A"], var(0)), var(0))),
        ["A"],
    )
    wrap_pos = definition(
        "demo.l.wrap_pos",
        [N],
        N,
        forall(
            N, eq(app("demo.l.wrap_pos", var(0)), papp("demo.l.phantom", ["demo.l.Pos"], var(0)))
        ),
    )
    indirect_rec = definition(
        "demo.l.indirect_rec",
        [N],
        N,
        and_(
            eq(app("demo.l.indirect_rec", Z), app("demo.l.wrap_pos", Z)),
            forall(
                N, eq(app("demo.l.indirect_rec", S(var(0))), app("demo.l.indirect_rec", var(0)))
            ),
        ),
    )
    report = check(*base(), LIST_DECL, positive, box_decl, bad_rec, phantom, wrap_pos, indirect_rec)
    assert result_of(report, "demo.l.Box").status == ACCEPTED
    assert result_of(report, "demo.l.wrap_pos").status == ACCEPTED
    assert code_of(report, "demo.l.bad_rec") == E_DEFINITION
    assert code_of(report, "demo.l.indirect_rec") == E_DEFINITION


def test_recursor_into_a_typedef() -> None:
    """The result type of a recursor may be a typedef (M16's real-valued partial sums)."""
    positive = {
        "kind": "typedef",
        "name": "demo.l.Pos",
        "over": N,
        "pred": lam(N, ["imp", eq(var(0), Z), FALSE]),
    }
    positive["hash"] = declaration_hash(positive)
    pos = "demo.l.Pos"
    zero_law = forall(pos, forall(fun(N, pos, pos), eq(papp(NR, [pos], var(1), var(0), Z), var(1))))
    proof = {"rule": "nat_rec", "ctor": 0, "types": [pos]}
    decl = theorem("demo.l.pos_zero", zero_law, proof, NAT_REC_AXIOMS)
    report = check(*base(), positive, decl)  # D8 admits unique choice next to a typedef
    verified(report, "demo.l.pos_zero", NAT_REC_AXIOMS)


def test_a_wrong_law_is_a_conclusion_mismatch() -> None:
    flipped = imp(eq(app(GREEN), app(RED)), FALSE)
    decl = theorem("demo.l.bad", flipped, node("ind_distinct", COLOR_DECL, [], ctors=[0, 1]), HOL)
    assert code_of(check(*base(), COLOR_DECL, decl), "demo.l.bad") == E_CONCLUSION_MISMATCH


# --- rejected -------------------------------------------------------------------------------


def test_l5_constructs_are_outside_l4t() -> None:
    assert code_of(check(*base(), COLOR_DECL, fragment="L4T")) == E_FRAGMENT
    typed = axiom("demo.l.ax", forall(ty(LIST, N), FALSE))
    assert code_of(check(*base(), typed, fragment="L4T")) == E_FRAGMENT
    assert code_of(check(*arith(), typed, fragment="L2D")) == E_FRAGMENT
    poly = axiom("demo.l.ax", eq(papp(NIL, [N]), papp(NIL, [N])))
    assert code_of(check(*base(), poly, fragment="L4T")) == E_FRAGMENT
    assert code_of(check(*arith(), poly, fragment="L2D")) == E_FRAGMENT
    rule = theorem("demo.l.t", NAT_REC_ZERO, {"rule": "nat_rec", "ctor": 0, "types": [PROP]})
    assert code_of(check(*base(), rule, fragment="L4T")) == E_FRAGMENT
    for r in ("ind_inj", "ind_distinct", "ind_induct", "ind_rec"):
        extra: dict[str, JSON] = {"ctor": 0} if r in ("ind_inj", "ind_rec") else {}
        if r == "ind_distinct":
            extra = {"ctors": [0, 1]}
        t = theorem("demo.l.t", FALSE, node(r, COLOR_DECL, [], **extra), HOL)
        assert code_of(check(*base(), t, fragment="L4T")) == E_FRAGMENT, r
    poly_def = definition("demo.l.id", ["A"], "A", forall("A", eq(var(0), var(0))), ["A"])
    assert code_of(check(*base(), poly_def, fragment="L4T")) == E_FRAGMENT
    def_types = theorem(
        "demo.l.t",
        FALSE,
        {"rule": "def", "name": "demo.l.d", "hash": COLOR_DECL["hash"], "types": [N]},
    )
    assert code_of(check(*base(), def_types, fragment="L4T")) == E_FRAGMENT


def test_malformed_encodings() -> None:
    empty_ty = axiom("demo.l.ax", forall(["ty", LIST, []], FALSE))
    assert code_of(check(*base(), LIST_DECL, empty_ty)) == E_FORMAT
    empty_types = axiom("demo.l.ax", eq(papp(NIL, []), papp(NIL, [])))
    assert code_of(check(*base(), LIST_DECL, empty_types)) == E_FORMAT
    empty_def_types = theorem(
        "demo.l.t",
        FALSE,
        {"rule": "def", "name": GET_OR["name"], "hash": GET_OR["hash"], "types": []},
    )
    assert code_of(check(*base(), OPT_DECL, GET_OR, empty_def_types)) == E_FORMAT
    dup_param = inductive("demo.l.Dup", ["A", "A"], [])
    assert code_of(check(*base(), dup_param)) == E_FORMAT
    prop_param = inductive("demo.l.Bad", ["prop"], [])
    assert code_of(check(*base(), prop_param)) == E_NAME
    prop_def_param = definition("demo.l.bad", ["prop"], "prop", FALSE, ["prop"])
    assert code_of(check(*base(), prop_def_param)) == E_NAME
    empty_def_param = definition("demo.l.bad", [N], N, FALSE, [])
    assert code_of(check(*base(), empty_def_param)) == E_FORMAT
    for proof in (
        node("ind_inj", COLOR_DECL, [], ctor=0),  # red has no arguments
        node("ind_inj", COLOR_DECL, [], ctor=5),  # out of range
        node("ind_distinct", COLOR_DECL, [], ctors=[1, 0]),  # not increasing
        node("ind_distinct", COLOR_DECL, [], ctors=[0, 0]),  # equal
        node("ind_distinct", COLOR_DECL, [], ctors=[0, 2]),  # out of range
        node("ind_rec", COLOR_DECL, [N], ctor=2),  # out of range
        {"rule": "nat_rec", "ctor": 2, "types": [PROP]},
    ):
        decl = theorem("demo.l.t", DISTINCT_COLOR, proof, HOL)
        report = check(*base(), COLOR_DECL, decl)
        assert code_of(report, "demo.l.t" if report.bundle_ok else None) == E_FORMAT, proof


def test_positivity_and_uniformity() -> None:
    for args in (
        [fun(N, ty("demo.l.Tree", "A"))],  # infinitely branching
        [ty("demo.l.Tree", N)],  # not uniform
        [ty(LIST, ty("demo.l.Tree", "A"))],  # nested in another datatype
        [fun(ty("demo.l.Tree", "A"), N)],  # negative
    ):
        tree = inductive(
            "demo.l.Tree", ["A"], [("demo.l.Tree.leaf", []), ("demo.l.Tree.node", args)]
        )
        assert code_of(check(*base(), LIST_DECL, tree), "demo.l.Tree") == E_DEFINITION, args


def test_datatypes_need_arithmetic_and_extensionality() -> None:
    assert code_of(check(FUNEXT, PROPEXT, sort(N), COLOR_DECL), COLOR) == E_DEFINITION
    assert code_of(check(*arith(), COLOR_DECL), COLOR) == E_DEFINITION


def test_recursors_need_unique_choice() -> None:
    decl = theorem("demo.l.rec_nil", REC_NIL, node("ind_rec", LIST_DECL, [N, N], ctor=0), REC)
    assert code_of(check(*base(choice=False), LIST_DECL, decl), "demo.l.rec_nil") == E_DEFINITION
    proof = {"rule": "nat_rec", "ctor": 0, "types": [PROP]}
    nat = theorem("demo.l.zero", NAT_REC_ZERO, proof, NAT_REC_AXIOMS)
    assert code_of(check(*base(choice=False), nat), "demo.l.zero") == E_DEFINITION


def test_polymorphic_user_axioms_are_rejected_with_a_datatype() -> None:
    inhabited = {"kind": "axiom", "name": "demo.l.inhabited", "sort_params": ["A"]}
    inhabited["statement"] = ["exists", "A", eq(var(0), var(0))]
    inhabited["hash"] = declaration_hash(inhabited)
    assert code_of(check(*base(), EMPTY_DECL, inhabited)) == E_DEFINITION
    # In L4T, D8 still admits only hol.funext (not unique_choice) next to a typedef
    positive = {
        "kind": "typedef",
        "name": "demo.l.Pos",
        "over": N,
        "pred": lam(N, ["imp", eq(var(0), Z), FALSE]),
    }
    positive["hash"] = declaration_hash(positive)
    assert code_of(check(*base(), positive, fragment="L4T")) == E_DEFINITION


def test_constants_over_datatypes_are_rejected() -> None:
    """(E9) const c : Empty and the induction of Empty would prove ⊥ without an axiom."""
    for c in (const("demo.l.c", [], EMPTY), const("demo.l.f", [EMPTY], N)):
        assert code_of(check(*base(), EMPTY_DECL, c), c["name"]) == E_DEFINITION
    # Bare parameterized datatype in const/typedef/spec/rec-def is E_TYPE
    assert code_of(check(*base(), LIST_DECL, const("demo.l.c", [LIST], N)), "demo.l.c") == E_TYPE
    bad_td = {
        "kind": "typedef",
        "name": "demo.l.BadTd",
        "over": LIST,
        "pred": lam(N, FALSE),
    }
    bad_td["hash"] = declaration_hash(bad_td)
    assert code_of(check(*base(), LIST_DECL, bad_td), "demo.l.BadTd") == E_TYPE


def test_unknown_and_duplicate_names() -> None:
    unknown = inductive("demo.l.Box", ["A"], [("demo.l.Box.mk", ["B"])])
    assert code_of(check(*base(), unknown), "demo.l.Box") == E_UNKNOWN_DECL
    not_datatype = axiom("demo.l.ax", forall(ty(N, N), FALSE))
    assert code_of(check(*base(), not_datatype), "demo.l.ax") == E_UNKNOWN_DECL
    ind_on_sort = theorem("demo.l.t", FALSE, node("ind_induct", sort(N), []), HOL)
    assert code_of(check(*base(), ind_on_sort), "demo.l.t") == E_UNKNOWN_DECL
    later = axiom("demo.l.ax", forall(COLOR, FALSE))
    assert code_of(check(*base(), later, COLOR_DECL), "demo.l.ax") == E_UNKNOWN_DECL
    clash = inductive("demo.l.Two", [], [("demo.l.Color.red", [])])
    assert code_of(check(*base(), COLOR_DECL, clash)) == E_DUPLICATE_DECL
    reserved = const("arith.Nat.rec", [], N)
    assert code_of(check(*base(), reserved)) == E_DUPLICATE_DECL
    rec_name = sort(COLOR + ".rec")
    assert code_of(check(*base(), COLOR_DECL, rec_name)) == E_DUPLICATE_DECL


def test_type_errors() -> None:
    fn_def = definition(
        "demo.l.cf", [N], fun(N, N), forall(N, eq(app("demo.l.cf", var(0)), lam(N, var(1))))
    )
    cases = [
        axiom("demo.l.a1", forall(LIST, FALSE)),  # List without its argument
        axiom("demo.l.a2", forall(ty(LIST, N, N), FALSE)),  # two arguments
        axiom("demo.l.a3", eq(app(NIL), app(NIL))),  # polymorphic constant with app
        axiom("demo.l.a4", eq(papp(RED, [N]), papp(RED, [N]))),  # monomorphic with papp
        axiom("demo.l.a5", eq(papp(NIL, [N, N]), papp(NIL, [N, N]))),  # too many types
        axiom("demo.l.a6", eq(papp(CONS, [N], Z), papp(NIL, [N]))),  # too few arguments
        axiom("demo.l.a7", eq(papp(CONS, [N], Z, Z), papp(NIL, [N]))),  # Nat for List Nat
        axiom("demo.l.a8", eq(papp(NIL, [N], Z), papp(NIL, [N]))),  # extra arg on non-fun papp
        axiom("demo.l.a9", eq(app("demo.l.cf", Z, app(RED)), Z)),  # wrong type of extra arg on app
        axiom("demo.l.a10", eq(app("demo.l.cf", Z, Z, Z), Z)),  # too many extra args on app
        axiom(
            "demo.l.a11",
            eq(
                papp(NR, [fun(N, N)], lam(N, var(0)), lam(N, lam(fun(N, N), var(0))), Z, app(RED)),
                Z,
            ),
        ),  # wrong type of extra arg on papp
    ]
    for decl in cases:
        report = check(*base(), LIST_DECL, COLOR_DECL, fn_def, decl)
        assert code_of(report, decl["name"]) == E_TYPE, decl["name"]
    wrong_types = theorem("demo.l.t", INDUCT_LIST, node("ind_induct", LIST_DECL, [N, N]), HOL)
    assert code_of(check(*base(), LIST_DECL, wrong_types), "demo.l.t") == E_TYPE
    rec_types = theorem("demo.l.t", REC_NIL, node("ind_rec", LIST_DECL, [N], ctor=0), REC)
    assert code_of(check(*base(), LIST_DECL, rec_types), "demo.l.t") == E_TYPE
    nat_rec_types = theorem(
        "demo.l.t", NAT_REC_ZERO, {"rule": "nat_rec", "ctor": 0, "types": [N, N]}
    )
    assert code_of(check(*base(), nat_rec_types), "demo.l.t") == E_TYPE
    # Extra arg on a 1-char sort parameter result (non-fun) must be E_TYPE, not IndexError
    id_poly = definition(
        "demo.l.idp", ["A"], "A", forall("A", eq(papp("demo.l.idp", ["A"], var(0)), var(0))), ["A"]
    )
    over_papp = {
        "kind": "axiom",
        "name": "demo.l.over_papp",
        "sort_params": ["A"],
        "statement": forall("A", eq(papp("demo.l.idp", ["A"], var(0), var(0)), var(0))),
    }
    over_papp["hash"] = declaration_hash(over_papp)
    assert code_of(check(*base(), id_poly, over_papp), "demo.l.over_papp") == E_TYPE
    # Extra arg on a monomorphic app with 1-char sort param 'r' (colliding with "arith.Nat"[1])
    over_app = {
        "kind": "axiom",
        "name": "demo.l.over_app",
        "sort_params": ["r"],
        "statement": forall("r", eq(app("arith.zero", var(0)), app("arith.zero", var(0)))),
    }
    over_app["hash"] = declaration_hash(over_app)
    assert code_of(check(*base(), over_app), "demo.l.over_app") == E_TYPE
    # def node type argument errors
    missing_def_types = theorem(
        "demo.l.t", FALSE, {"rule": "def", "name": GET_OR["name"], "hash": GET_OR["hash"]}
    )
    assert code_of(check(*base(), OPT_DECL, GET_OR, missing_def_types), "demo.l.t") == E_TYPE
    extra_def_types = theorem(
        "demo.l.t",
        FALSE,
        {"rule": "def", "name": fn_def["name"], "hash": fn_def["hash"], "types": [N]},
    )
    assert code_of(check(*base(), fn_def, extra_def_types), "demo.l.t") == E_TYPE
    bad_def_type = theorem(
        "demo.l.t",
        FALSE,
        {"rule": "def", "name": GET_OR["name"], "hash": GET_OR["hash"], "types": ["B"]},
    )
    assert code_of(check(*base(), OPT_DECL, GET_OR, bad_def_type), "demo.l.t") == E_UNKNOWN_DECL


def test_reference_hash() -> None:
    stale = node("ind_induct", LIST_DECL, [N])
    stale["hash"] = COLOR_DECL["hash"]
    decl = theorem("demo.l.t", INDUCT_LIST, stale, HOL)
    assert code_of(check(*base(), LIST_DECL, COLOR_DECL, decl), "demo.l.t") == E_HASH_MISMATCH


def test_definitions() -> None:
    recursive = definition(
        "demo.l.loop",
        ["A"],
        "A",
        forall("A", eq(papp("demo.l.loop", ["A"], var(0)), papp("demo.l.loop", ["A"], var(0)))),
        ["A"],
    )
    assert code_of(check(*base(), recursive), "demo.l.loop") == E_DEFINITION
    statement = and_(
        eq(app("demo.l.r", Z), Z),
        forall(N, eq(app("demo.l.r", S(var(0))), app("demo.l.r", var(0)))),
    )
    typed_recursion = definition("demo.l.r", [N], N, statement, ["A"])
    assert code_of(check(*base(), typed_recursion), "demo.l.r") == E_DEFINITION
    # Primitive recursion with non-sort arg/result or papp in body
    prop_arg_rec = definition("demo.l.r2", [PROP, N], N, statement)
    assert code_of(check(*base(), prop_arg_rec), "demo.l.r2") == E_DEFINITION
    tuple_arg_rec = definition("demo.l.r3", [fun(N, N), N], N, statement)
    assert code_of(check(*base(), tuple_arg_rec), "demo.l.r3") == E_DEFINITION
    papp_rec_stmt = and_(
        eq(app("demo.l.r4", Z), papp(NR, [N], Z, lam(N, lam(N, var(0))), Z)),
        forall(N, eq(app("demo.l.r4", S(var(0))), app("demo.l.r4", var(0)))),
    )
    assert (
        code_of(check(*base(), definition("demo.l.r4", [N], N, papp_rec_stmt)), "demo.l.r4")
        == E_DEFINITION
    )
    # Explicit definition shape errors
    schem_def = definition(
        "demo.l.s", [N], PROP, forall(N, eq(pred("demo.l.s", var(0)), ["atom", "P"]))
    )
    assert code_of(check(*base(), schem_def), "demo.l.s") == E_DEFINITION
    bad_binder = definition("demo.l.b", [N], N, ["exists", N, eq(app("demo.l.b", var(0)), var(0))])
    assert code_of(check(*base(), bad_binder), "demo.l.b") == E_DEFINITION
    non_eq = definition("demo.l.ne", ["A"], "A", forall("A", FALSE), ["A"])
    assert code_of(check(*base(), non_eq), "demo.l.ne") == E_DEFINITION
    wrong_lhs = definition("demo.l.wl", ["A"], "A", forall("A", eq(var(0), var(0))), ["A"])
    assert code_of(check(*base(), wrong_lhs), "demo.l.wl") == E_DEFINITION
    unbound = definition(
        "demo.l.bad", ["A"], "B", forall("A", eq(papp("demo.l.bad", ["A"], var(0)), var(0))), ["A"]
    )
    assert code_of(check(*base(), unbound), "demo.l.bad") == E_UNKNOWN_DECL


def test_lift_with_a_datatype_type() -> None:
    """(E6, D11) T4 of a typedef may use a datatype type only if the datatype comes first
    and the type has no sort parameter."""
    positive = {
        "kind": "typedef",
        "name": "demo.l.Pos",
        "over": N,
        "pred": lam(N, ["imp", eq(var(0), Z), FALSE]),
    }
    positive["hash"] = declaration_hash(positive)

    def lift(types: list[JSON]) -> JSON:
        return {
            "rule": "typedef_lift",
            "name": positive["name"],
            "hash": positive["hash"],
            "args": types,
        }

    # Accepted: List declared BEFORE Pos, instantiated with Nat (declared before Pos)
    pos = "demo.l.Pos"
    lift_law = forall(
        fun(LN, N),
        imp(
            forall(LN, imp(eq(call(1, var(0)), Z), FALSE)),
            [
                "exists",
                fun(LN, pos),
                forall(LN, eq(app(pos + ".rep", call(1, var(0))), call(2, var(0)))),
            ],
        ),
    )
    ok_decl = theorem("demo.l.ok_lift", lift_law, lift([LN]), HOL)
    verified(check(*base(), LIST_DECL, positive, ok_decl), "demo.l.ok_lift", HOL)

    # Rejected: E_DEFINITION (after typedef or sort param), E_UNKNOWN_DECL (not datatype), E_TYPE (arity)
    statement = pred("demo.l.p")
    for decls, types, expected in (
        ([positive, COLOR_DECL], [COLOR], E_DEFINITION),  # 0-param datatype after typedef
        ([positive, LIST_DECL], [LN], E_DEFINITION),  # parameterized datatype after typedef
        ([LIST_DECL, positive], [ty(LIST, "A")], E_DEFINITION),  # sort parameter inside
        ([LIST_DECL, positive], [ty(N, N)], E_UNKNOWN_DECL),  # Nat is not a datatype
        ([LIST_DECL, positive], [ty(LIST, N, N)], E_TYPE),  # wrong arity
    ):
        decl = theorem("demo.l.t", statement, lift(types), HOL)
        report = check(*base(), const("demo.l.p", [], PROP), *decls, decl)
        assert code_of(report, "demo.l.t") == expected, types


def _l5_lean_bundle() -> bytes:
    """Small L5 bundle for Lean cross-validation (kernel-spec §21.9): Option, Prod, List,
    their recursive definitions, and a typedef-valued partial sum via arith.Nat.rec."""
    prod_name, pair_name = "demo.l.Prod", "demo.l.Prod.pair"
    prod_decl = inductive(prod_name, ["A", "B"], [(pair_name, ["A", "B"])])

    # fst[A, B](p) = Prod.rec[A, B, A](λa b. a, p)
    fst_eq = forall(
        ty(prod_name, "A", "B"),
        eq(
            papp("demo.l.fst", ["A", "B"], var(0)),
            papp(prod_name + ".rec", ["A", "B", "A"], lam("A", lam("B", var(1))), var(0)),
        ),
    )
    fst_def = definition("demo.l.fst", [ty(prod_name, "A", "B")], "A", fst_eq, ["A", "B"])

    # append[A](xs, ys) = List.rec[A, List A](ys, λx xs' r. cons[A](x, r), xs)
    la = ty(LIST, "A")
    append_eq = forall(
        la,
        forall(
            la,
            eq(
                papp("demo.l.append", ["A"], var(1), var(0)),
                papp(
                    LIST + ".rec",
                    ["A", la],
                    var(0),
                    lam("A", lam(la, lam(la, papp(CONS, ["A"], var(2), var(0))))),
                    var(1),
                ),
            ),
        ),
    )
    append_def = definition("demo.l.append", [la, la], la, append_eq, ["A"])

    # A typedef Val over Nat (e.g. standing in for Real) with zero and add specs,
    # and partial_sum(a : Nat → Val, n : Nat) : Val via arith.Nat.rec
    val = "demo.l.Val"
    val_td = {
        "kind": "typedef",
        "name": val,
        "over": N,
        "pred": lam(N, eq(var(0), var(0))),
    }
    val_td["hash"] = declaration_hash(val_td)

    # ∃z : Val. Val.rep(z) = 0  (via T4 with k=0)
    z_ex_stmt = ["exists", val, eq(app(val + ".rep", var(0)), Z)]
    z_ex_proof = {
        "rule": "imp_e",
        "fn": {
            "rule": "all_e",
            "of": {"rule": "typedef_lift", "name": val, "hash": val_td["hash"], "args": []},
            "term": Z,
        },
        "arg": {"rule": "eq_refl", "term": Z},
    }
    z_ex = theorem("demo.l.z_exists", z_ex_stmt, z_ex_proof, HOL)
    z_spec = {
        "kind": "spec",
        "name": "demo.l.val_zero",
        "args": [],
        "result": val,
        "exists": z_ex["name"],
        "exists_hash": z_ex["hash"],
    }
    z_spec["hash"] = declaration_hash(z_spec)

    # ∃g : Val → Val → Val. ∀x y. Val.rep(g x y) = add(Val.rep x, Val.rep y) (via T4 with k=2)
    add_ex_stmt = [
        "exists",
        fun(val, val, val),
        forall(
            val,
            forall(
                val,
                eq(
                    app(val + ".rep", call(2, var(1), var(0))),
                    app("arith.add", app(val + ".rep", var(1)), app(val + ".rep", var(0))),
                ),
            ),
        ),
    ]
    f_add = lam(
        val, lam(val, app("arith.add", app(val + ".rep", var(1)), app(val + ".rep", var(0))))
    )
    add_ex_proof = {
        "rule": "imp_e",
        "fn": {
            "rule": "all_e",
            "of": {"rule": "typedef_lift", "name": val, "hash": val_td["hash"], "args": [val, val]},
            "term": f_add,
        },
        "arg": {
            "rule": "all_i",
            "sort": val,
            "body": {
                "rule": "all_i",
                "sort": val,
                "body": {
                    "rule": "eq_refl",
                    "term": app("arith.add", app(val + ".rep", var(1)), app(val + ".rep", var(0))),
                },
            },
        },
    }
    add_ex = theorem("demo.l.add_exists", add_ex_stmt, add_ex_proof, HOL)
    add_spec = {
        "kind": "spec",
        "name": "demo.l.val_add",
        "args": [val, val],
        "result": val,
        "exists": add_ex["name"],
        "exists_hash": add_ex["hash"],
    }
    add_spec["hash"] = declaration_hash(add_spec)

    # partial_sum(a : Nat → Val, n : Nat) : Val = Nat.rec[Val](val_zero, λk s. val_add(s, a k), n)
    ps_eq = forall(
        fun(N, val),
        forall(
            N,
            eq(
                app("demo.l.partial_sum", var(1), var(0)),
                papp(
                    NR,
                    [val],
                    app("demo.l.val_zero"),
                    lam(N, lam(val, app("demo.l.val_add", var(0), call(3, var(1))))),
                    var(0),
                ),
            ),
        ),
    )
    ps_def = definition("demo.l.partial_sum", [fun(N, val), N], val, ps_eq)

    # Theorems exercising all L5 rules + def instantiation
    ps_zero_law = forall(
        val,
        forall(fun(N, val, val), eq(papp(NR, [val], var(1), var(0), Z), var(1))),
    )
    ps_succ_law = forall(
        val,
        forall(
            fun(N, val, val),
            forall(
                N,
                eq(
                    papp(NR, [val], var(2), var(1), S(var(0))),
                    call(1, var(0), papp(NR, [val], var(2), var(1), var(0))),
                ),
            ),
        ),
    )
    # Theorem directly using hol.choice.unique_choice (tests Lean #print axioms mapping)
    uc_nat_stmt = copy.deepcopy(CHOICE_STATEMENTS[UC]["statement"])
    uc_nat_proof = {
        "rule": "ax",
        "name": UC,
        "hash": UNIQUE["hash"],
        "subst": {},
        "sorts": {"A": "A", "B": "B"},
    }
    # Function-returning nat_rec applied via all_e (tests over-applied papp in Lean)
    fn_type = fun(N, N)
    id_fn = theorem(
        "demo.l.fn_refl",
        forall(fn_type, eq(call(0, Z), call(0, Z))),
        {"rule": "all_i", "sort": fn_type, "body": {"rule": "eq_refl", "term": call(0, Z)}},
        (),
    )
    natrec_applied = papp(NR, [fn_type], lam(N, var(0)), lam(N, lam(fn_type, var(0))), Z, Z)
    use_natrec_fn = theorem(
        "demo.l.use_natrec_fn",
        eq(natrec_applied, natrec_applied),
        {
            "rule": "all_e",
            "of": {"rule": "thm", "name": id_fn["name"], "hash": id_fn["hash"], "subst": {}},
            "term": papp(NR, [fn_type], lam(N, var(0)), lam(N, lam(fn_type, var(0))), Z),
        },
        (),
    )
    decls = [
        *base(),
        OPT_DECL,
        prod_decl,
        LIST_DECL,
        COLOR_DECL,
        EMPTY_DECL,
        GET_OR,
        fst_def,
        append_def,
        val_td,
        z_ex,
        z_spec,
        add_ex,
        add_spec,
        ps_def,
        id_fn,
        use_natrec_fn,
        param_theorem("demo.l.uc_copy", ["A", "B"], uc_nat_stmt, uc_nat_proof, (UC,)),
        theorem(
            "demo.l.colors", DISTINCT_COLOR, node("ind_distinct", COLOR_DECL, [], ctors=[0, 1]), HOL
        ),
        theorem("demo.l.inj", INJ_CONS, node("ind_inj", LIST_DECL, [N], ctor=1), HOL),
        param_theorem(
            "demo.l.nil_cons",
            ["A"],
            DISTINCT_NIL_CONS,
            node("ind_distinct", LIST_DECL, ["A"], ctors=[0, 1]),
            HOL,
        ),
        theorem("demo.l.induct", INDUCT_LIST, node("ind_induct", LIST_DECL, [N]), HOL),
        theorem("demo.l.empty", INDUCT_EMPTY, node("ind_induct", EMPTY_DECL, []), HOL),
        theorem("demo.l.rec_nil", REC_NIL, node("ind_rec", LIST_DECL, [N, N], ctor=0), REC),
        theorem("demo.l.rec_cons", REC_CONS, node("ind_rec", LIST_DECL, [N, N], ctor=1), REC),
        param_theorem(
            "demo.l.get_or_eq",
            ["A"],
            GET_OR_EQ,
            {"rule": "def", "name": GET_OR["name"], "hash": GET_OR["hash"], "types": ["A"]},
            (),
        ),
        param_theorem(
            "demo.l.fst_eq",
            ["A", "B"],
            fst_eq,
            {"rule": "def", "name": fst_def["name"], "hash": fst_def["hash"], "types": ["A", "B"]},
            (),
        ),
        param_theorem(
            "demo.l.append_eq",
            ["A"],
            append_eq,
            {"rule": "def", "name": append_def["name"], "hash": append_def["hash"], "types": ["A"]},
            (),
        ),
        theorem(
            "demo.l.ps_def",
            ps_eq,
            {"rule": "def", "name": ps_def["name"], "hash": ps_def["hash"]},
            (),
        ),
        theorem(
            "demo.l.ps_zero",
            ps_zero_law,
            {"rule": "nat_rec", "ctor": 0, "types": [val]},
            NAT_REC_AXIOMS,
        ),
        theorem(
            "demo.l.ps_succ",
            ps_succ_law,
            {"rule": "nat_rec", "ctor": 1, "types": [val]},
            NAT_REC_AXIOMS,
        ),
    ]
    return encode(bundle(*decls, theory="demo.l", fragment="L5"))


def test_l5_lean_export_and_cross_check(tmp_path: Path) -> None:
    data = _l5_lean_bundle()
    exported = export_lean(data, EXTENSIONAL_AXIOMS)
    assert exported.report.ok, exported.report
    assert not exported.skipped
    assert "inductive «demo».«l».«List»" in exported.text
    assert "abbrev «arith».«Nat».«rec»" in exported.text
    lean = shutil.which("lean")
    if lean is None:
        pytest.skip("lean is not installed")
    out = tmp_path / "l5_check.lean"
    out.write_text(exported.text, encoding="utf-8")
    proc = subprocess.run([lean, str(out)], capture_output=True, text=True, check=False)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert check_axioms(exported, proc.stdout) == []
