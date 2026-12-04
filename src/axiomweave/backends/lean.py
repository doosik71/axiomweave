"""Lean 4 export of kernel-accepted certificates (interop-spec §3).

The exporter is untrusted. It checks the bundle with the kernel first, decodes
it with the kernel's own decoder, and recomputes the conclusion of every
derivation node to write each Lean proof term with all implicit arguments
given explicitly (`@`). Whether that recomputation is right is what the Lean
check reveals.

Fragment L4T (logic-spec §19.10): a typedef becomes `abbrev T : Type := @Subtype τ P`,
`rep` is `Subtype.val`, and the laws T1, T2, T4 are `Subtype.property`, `Subtype.ext` and
`Subtype.mk`. A spec constant and its law are not defined with `Classical.choose`: they
become explicit parameters `(c : σ) (hc : Q c)` of every later declaration, which is the
∃-elimination argument of logic-spec §19.6.
"""

import re
from collections import Counter
from collections.abc import Mapping
from dataclasses import dataclass
from importlib import metadata
from typing import Any

from axiomweave.kernel import EXTENSIONAL_AXIOMS, REJECTED, KernelReport, check_bundle
from axiomweave.kernel.certificate import (
    DEFAULT_LIMITS,
    L5,
    PROP_RESULT,
    PROP_TYPE,
    Declaration,
    Node,
    Prop,
    PropTable,
    Type,
    check_bundle_header,
    decode_declaration,
    load_bundle,
    rename_type,
)
from axiomweave.kernel.errors import Diagnostic
from axiomweave.kernel.rules import (
    GAMMA,
    NAT_REC,
    Accepted,
    curried,
    inductive_law,
    nat_rec_law,
    recursor_args,
    self_type,
    split_over,
    typedef_law,
)

Delta = tuple[Type, ...]  # types of the bound variables in scope, outermost first
Signature = dict[str, tuple[Type, ...]]  # schematic variable -> argument types
Context = dict[str, tuple[Prop, int]]  # hypothesis -> (proposition, depth)

# --- standard axioms (interop-spec §3.6); changing this text bumps the exporter ---

_NAT = "arith.Nat"
# Standard sort and constants: (argument sorts, result sort, Lean definition).
_ARITH_DEFINITIONS: dict[str, tuple[tuple[str, ...], str, str]] = {
    "arith.zero": ((), _NAT, "_root_.Nat.zero"),
    "arith.succ": ((_NAT,), _NAT, "_root_.Nat.succ"),
    "arith.add": ((_NAT, _NAT), _NAT, "_root_.Nat.add"),
    "arith.mul": ((_NAT, _NAT), _NAT, "_root_.Nat.mul"),
}
# Proofs of the standard axioms; the statements are rendered from the bundle,
# whose axiom hashes the kernel has matched against the allow list.
_STANDARD_PROOFS: dict[str, str] = {
    "classical.em": "(_root_.Classical.em «P»)",
    "arith.succ_ne_zero": "(fun x0 => _root_.Nat.succ_ne_zero x0)",
    "arith.succ_inj": "(fun _ _ h => _root_.Nat.succ.inj h)",
    "arith.add_zero": "(fun _ => _root_.rfl)",
    "arith.add_succ": "(fun _ _ => _root_.rfl)",
    "arith.mul_zero": "(fun _ => _root_.rfl)",
    "arith.mul_succ": "(fun _ _ => _root_.rfl)",
    "arith.induction": "(fun h0 hs x0 => @_root_.Nat.rec «P» h0 hs x0)",
    "hol.funext": "(fun _ _ h => _root_.funext h)",
    "hol.propext": "(fun _ _ hab hba => _root_.propext (_root_.Iff.intro hab hba))",
    "hol.choice.unique_choice": (
        "(fun _ h => ⟨fun x => _root_.Classical.choose (h x), "
        "fun x => (_root_.Classical.choose_spec (h x)).left⟩)"
    ),
}
# Lean axioms that each standard axiom's Lean proof may depend on (language-spec §18.8).
# The other declarations written as Lean `axiom`s (sorts, constants, user axioms) stand
# for themselves.
LEAN_AXIOMS: dict[str, frozenset[str]] = {
    "classical.em": frozenset({"Classical.choice", "propext", "Quot.sound"}),
    "hol.funext": frozenset({"Quot.sound"}),
    "hol.propext": frozenset({"propext"}),
    "hol.choice.unique_choice": frozenset({"Classical.choice", "propext", "Quot.sound"}),
    **{name: frozenset() for name in _STANDARD_PROOFS if name.startswith("arith.")},
    # Lean 4.36 core proves Nat.succ_ne_zero with propext (checked with #print axioms).
    "arith.succ_ne_zero": frozenset({"propext"}),
}


class ExportError(Exception):
    """The kernel rejected the bundle, so nothing is exported."""

    def __init__(self, diagnostic: Diagnostic) -> None:
        super().__init__(f"{diagnostic.code} at {diagnostic.path}: {diagnostic.message}")
        self.diagnostic = diagnostic


@dataclass(frozen=True)
class LeanExport:
    text: str
    report: KernelReport
    exported: tuple[str, ...]  # declarations written to the Lean file
    skipped: tuple[str, ...]  # declarations the kernel rejected


def export_lean(
    data: bytes, allowed_axioms: Mapping[str, str], *, share_proofs: bool = False
) -> LeanExport:
    """Check a certificate with the kernel and translate its accepted declarations."""
    report = check_bundle(data, allowed_axioms)
    if not report.bundle_ok:
        assert report.bundle_error is not None
        raise ExportError(report.bundle_error)

    bundle = check_bundle_header(load_bundle(data, DEFAULT_LIMITS), DEFAULT_LIMITS)
    table = PropTable()
    decls = [
        decode_declaration(value, i, table, bundle["fragment"])
        for i, value in enumerate(bundle["declarations"])
    ]
    accepted = [d for d, r in zip(decls, report.results, strict=True) if r.status != REJECTED]
    skipped = tuple(r.name for r in report.results if r.status == REJECTED)

    standard = {
        d.name
        for d in accepted
        if d.kind == "axiom"
        and d.name in _STANDARD_PROOFS
        # the standard Lean proof fits only the axiom with the standard hash, whatever the
        # caller's policy maps the name to
        and EXTENSIONAL_AXIOMS.get(d.name) == d.computed_hash
    }
    writer = _Writer(
        table,
        uses_arith=any(name.startswith("arith.") for name in standard),
        fragment=bundle["fragment"],
        share_proofs=share_proofs,
    )
    blocks = [writer.declaration(d, d.name in standard) for d in accepted]

    header = [
        (
            f"-- Generated by AxiomWeave {_version()} from {bundle['theory']} "
            f"(bundle {bundle['bundle_hash']})"
        ),
        "-- Lean 4 core only. This file is a cross-check, not a source of truth.",
        "set_option autoImplicit false",
    ]
    theorems = [d.name for d in accepted if d.kind == "theorem"]
    prints = "\n".join(f"#print axioms {_name(name)}" for name in theorems)
    text = "\n\n".join(["\n".join(header), *blocks, *([prints] if prints else [])]) + "\n"
    return LeanExport(text, report, tuple(d.name for d in accepted), skipped)


def check_axioms(export: LeanExport, lean_output: str) -> list[str]:
    """Compare Lean's `#print axioms` with the kernel's axiom dependencies (language-spec
    §18.8): every Lean axiom of a theorem must come from one of its dependencies or be a
    declaration written as a Lean `axiom`. Returns the mismatches."""
    printed: dict[str, set[str]] = {}
    for line in lean_output.splitlines():
        line = line.strip()
        if line.startswith("'") and "' depends on axioms: [" in line:
            name, rest = line[1:].split("' depends on axioms: [", 1)
            printed[name] = {a.strip() for a in rest.rstrip("]").split(",") if a.strip()}
        elif line.startswith("'") and line.endswith("' does not depend on any axioms"):
            printed[line[1:].split("'", 1)[0]] = set()
    # Sorts and constants written as Lean `axiom`s stand for themselves; the kernel does
    # not count them as axioms. User axioms are not included: a theorem may depend on one
    # only if the kernel says so (then it is in result.axioms).
    own = {
        _plain(r.name)
        for r in export.report.results
        if r.kind in ("sort", "const") and r.status != REJECTED
    }
    problems = []
    for result in export.report.results:
        if result.kind != "theorem" or result.axioms is None:
            continue
        found = printed.get(_plain(result.name))
        if found is None:
            problems.append(f"{result.name}: no #print axioms output")
            continue
        allowed = set(own)
        for dependency in result.axioms:
            allowed |= LEAN_AXIOMS.get(dependency, {_plain(dependency)})
        extra = sorted(found - allowed)
        if extra:
            problems.append(
                f"{result.name}: Lean axioms {extra} are not explained by {list(result.axioms)}"
            )
    return problems


def _plain(name: str) -> str:
    """How Lean prints `«a».«b»`: a.b."""
    return name.replace("«", "").replace("»", "")


def _version() -> str:
    try:
        return metadata.version("axiomweave")
    except metadata.PackageNotFoundError:
        return "unknown"


def _name(name: str) -> str:
    """`a.b.c` -> `«a».«b».«c»` (interop-spec §3.3)."""
    return ".".join(f"«{part}»" for part in name.split("."))


def _spec(name: str) -> str:
    """The parameter standing for a spec constant: one atomic Lean name."""
    return f"«{name}»"


def _spec_law(name: str) -> str:
    return f"«{name}.law»"


# Names the translation introduces contain ":", which no AxiomWeave name has, so they
# cannot capture or be captured by a user's parameter, hypothesis or declaration.
def _hyp(name: str) -> str:
    return f"«hyp:{name}»"


def _var(depth: int) -> str:
    return f"«var:{depth}»"


_IH = "«rec:ih»"  # the recursive call in a primitive recursive definition
_LIFT = "«hyp:lift»"  # the hypothesis of T4


def _apply(head: str, args: list[str]) -> str:
    return f"({head} {' '.join(args)})" if args else head


def _type(ty: Type) -> str:
    """A type: a sort, a sort parameter, Prop or a function type (interop-spec §3.4)."""
    if isinstance(ty, tuple):
        return f"({_type(ty[1])} → {_type(ty[2])})"
    return "Prop" if ty == PROP_TYPE else _name(ty)


class _Writer:
    def __init__(
        self, table: PropTable, uses_arith: bool, fragment: str = "", share_proofs: bool = False
    ) -> None:
        self.table = table
        self.uses_arith = uses_arith
        self.fragment = fragment
        self.consts: dict[str, tuple[tuple[Type, ...], Type]] = {}
        self.poly_consts: dict[str, tuple[tuple[str, ...], tuple[Type, ...], Type]] = {}
        self.statements: dict[str, tuple[Prop, Signature, tuple[str, ...]]] = {}
        self.params: Signature = {}  # schematic parameters of the current declaration
        # Fragment L4T: typedefs, spec constants with their laws, the parameters (c, hc)
        # of the specs so far, and how many of them each declaration takes.
        self.typedefs: dict[str, Accepted] = {}
        self.datatypes: dict[str, Accepted] = {}
        self.recursors: dict[str, str] = {}
        self.specs: dict[str, Prop] = {}
        self.spec_binders: list[str] = []
        self.spec_args: list[str] = []
        self.prefix: dict[str, int] = {}
        self.share_proofs = share_proofs
        self.proof_scopes: dict[
            tuple[Delta, tuple[tuple[str, tuple[Prop, int]], ...]],
            tuple[dict[int, tuple[Prop, str]], list[tuple[str, str, str]]],
        ] = {}
        self.proof_keys: dict[tuple[Any, ...], int] = {}
        self.proof_ids: dict[int, int] = {}
        self.next_proof = 0

    def _type(self, ty: Type) -> str:
        """`_type`, with each typedef and datatype applied to its spec parameters."""
        if isinstance(ty, tuple) and ty[0] == "ty":
            return _apply(_name(ty[1]), [*self.args_of(ty[1]), *(self._type(a) for a in ty[2])])
        if isinstance(ty, tuple):
            return f"({self._type(ty[1])} → {self._type(ty[2])})"
        if ty in self.typedefs or ty in self.datatypes:
            return _apply(_name(ty), self.args_of(ty))
        return _type(ty)

    def args_of(self, name: str) -> list[str]:
        """The spec parameters a declaration takes (logic-spec §19.10)."""
        return self.spec_args[: self.prefix.get(name, 0)]

    def binders(self, name: str) -> str:
        """Record that `name` takes the specs so far; their binders."""
        self.prefix[name] = len(self.spec_args)
        return "".join(f" {b}" for b in self.spec_binders)

    def _constant(self, name: str, args: list[str]) -> str:
        """A constant applied: rep is Subtype.val, a spec constant is its parameter."""
        if name.endswith(".rep") and name[: -len(".rep")] in self.typedefs:
            return _apply("_root_.Subtype.val", args)
        if name in self.specs:
            return _apply(_spec(name), args)
        return _apply(_name(name), [*self.args_of(name), *args])

    def _poly_constant(self, name: str, types: list[str], args: list[str]) -> str:
        """A polymorphic constant applied to its spec parameters, type args and term args."""
        lean_name = self.recursors.get(name, _name(name))
        return _apply(lean_name, [*self.args_of(name), *types, *args])

    # --- declarations (interop-spec §3.5) -----------------------------------------

    def declaration(self, d: Declaration, standard: bool) -> str:
        if d.kind == "typedef":
            return self._typedef(d)
        if d.kind == "spec":
            return self._spec(d)
        if d.kind == "inductive":
            return self._inductive(d)
        if d.kind == "sort":
            if self.uses_arith and d.name == _NAT:
                nat_def = f"abbrev {_name(d.name)} : Type := _root_.Nat"
                if self.fragment == L5:
                    nat_rec = (
                        f"noncomputable abbrev {_name(NAT_REC)} ({_name(GAMMA)} : Type) "
                        f"(z : {_name(GAMMA)}) "
                        f"(s : _root_.Nat → {_name(GAMMA)} → {_name(GAMMA)}) "
                        f"(n : _root_.Nat) : {_name(GAMMA)} :=\n"
                        f"  @_root_.Nat.rec (fun _ => {_name(GAMMA)}) z s n"
                    )
                    return f"{nat_def}\n\n{nat_rec}"
                return nat_def
            return f"axiom {_name(d.name)} : Type"
        if d.kind == "const":
            self.consts[d.name] = (d.args, d.result)
            result = "Prop" if d.result == PROP_RESULT else _name(d.result)
            type_ = " → ".join([*(_name(s) for s in d.args), result])
            definition = _ARITH_DEFINITIONS.get(d.name)
            if self.uses_arith and definition and definition[:2] == (d.args, d.result):
                return f"abbrev {_name(d.name)} : {type_} := {definition[2]}"
            return f"axiom {_name(d.name)} : {type_}"
        if d.kind == "definition":
            return self._definition(d)

        assert d.statement is not None
        self.params = self.signature(d.statement)
        self.statements[d.name] = (d.statement, self.params, d.sort_params)
        # Sort parameters (fragment L2S) come first as type arguments (interop-spec §3.5);
        # in L4 they may be instantiated with Prop and function types, which are in Type.
        binders = self.binders(d.name)
        binders += "".join(f" ({_name(p)} : Type)" for p in d.sort_params)
        binders += "".join(f" ({_name(p)} : {self._param_type(s)})" for p, s in self.params.items())
        statement = self.prop(d.statement, ())
        if d.kind == "axiom" and not standard:
            return f"axiom {_name(d.name)}{binders} :\n    {statement}"
        if d.kind == "axiom":
            proof = _STANDARD_PROOFS[d.name]
        else:
            assert d.proof is not None
            proof = self.proof((), {}, d.proof)[1]
            if self.share_proofs:
                proof = self._spec_aliases(proof)
        return f"theorem {_name(d.name)}{binders} :\n    {statement} :=\n  {proof}"

    def _spec_aliases(self, proof: str) -> str:
        """Share repeatedly instantiated constants, types and theorem references.

        These partial applications contain only the declaration's explicit spec
        parameters. Binding them outside the derivation cannot capture local
        hypotheses or de Bruijn variables. Lean still checks every application.
        """
        bindings: list[str] = []
        for name in self.prefix:
            args = self.args_of(name)
            if not args:
                continue
            head = self.recursors.get(name, _name(name))
            prefix = f"({head} {' '.join(args)}"
            if len(prefix) < 100 or proof.count(prefix) < 2:
                continue
            alias = f"«constant:{len(bindings)}»"
            proof = proof.replace(prefix, f"({alias}")
            bindings.append(f"let {alias} := {prefix});\n")
        return "(" + "".join(bindings) + proof + ")" if bindings else proof

    def _definition(self, d: Declaration) -> str:
        """A definition (kernel-spec §18, §21.3) as a Lean `def`, primitive recursion through
        `Nat.rec`, and the theorem `f._def` for its statement, proved by `rfl`."""
        table = self.table
        assert d.statement is not None
        self.consts[d.name] = (d.args, d.result)
        if d.type_params:
            self.poly_consts[d.name] = (d.type_params, d.args, d.result)
        self.params = {}
        self.statements[d.name] = (d.statement, {}, d.type_params)
        k = len(d.args)
        result = self._type(d.result)
        specs = self.binders(d.name)
        type_binders = "".join(f" ({_name(p)} : Type)" for p in d.type_params)
        binders = (
            specs
            + type_binders
            + "".join(f" ({_var(i)} : {self._type(s)})" for i, s in enumerate(d.args))
        )

        def right_side(prop: Prop, binders_count: int) -> Prop:
            for _ in range(binders_count):
                prop = table.nodes[prop][2]
            return table.nodes[prop][2]

        def rfl(sorts: tuple[Type, ...]) -> str:
            return self._lambda(sorts, (), "_root_.rfl") if sorts else "_root_.rfl"

        head = f"noncomputable def {_name(d.name)}{binders} : {result} :="
        if table.nodes[d.statement][0] != "and":  # explicit definition
            value = self.term(right_side(d.statement, k), tuple(d.args))
            definition = f"{head}\n  {value}"
            proof = rfl(tuple(d.args))
        else:  # primitive recursion on the last argument
            base, step = table.nodes[d.statement][1], table.nodes[d.statement][2]
            m = k - 1
            call = table.make(
                ("app", d.name, tuple(table.make(("var", i)) for i in reversed(range(k))))
            )
            zero_case = self.term(right_side(base, m), tuple(d.args[:m]))
            step_case = self.term(right_side(step, k), tuple(d.args), {call: _IH})
            definition = (
                f"{head}\n  @_root_.Nat.rec (fun _ => {result}) {zero_case}\n"
                f"    (fun ({_var(m)} : {_name(_NAT)}) ({_IH} : {result}) => {step_case}) {_var(m)}"
            )
            proof = (
                f"(@_root_.And.intro {self.prop(base, ())} {self.prop(step, ())} "
                f"{rfl(tuple(d.args[:m]))} {rfl(tuple(d.args))})"
            )
        statement = self.prop(d.statement, ())
        self.prefix[d.name + "._def"] = self.prefix[d.name]
        theorem = (
            f"theorem {_name(d.name + '._def')}{specs}{type_binders} :\n"
            f"    {statement} :=\n  {proof}"
        )
        return f"{definition}\n\n{theorem}"

    def _inductive(self, d: Declaration) -> str:
        """An inductive datatype (kernel-spec §21.8): Lean `inductive` plus `abbrev`
        wrappers for the exported constructor names and recursor."""
        params = d.type_params
        own = self_type(d.name, params)
        accepted = Accepted(
            "inductive",
            d.computed_hash,
            type_params=params,
            constructors=d.constructors,
            datatype=d.name,
        )
        self.datatypes[d.name] = accepted
        self.params = {}
        specs = self.binders(d.name)
        type_binders = "".join(f" ({_name(p)} : Type)" for p in params)
        ctor_lines = []
        for i, (_, args) in enumerate(d.constructors):
            c_ty = self._type(curried(args, own))
            ctor_lines.append(f"  | «ctor:{i}» : {c_ty}")
        header = f"inductive {_name(d.name)}{specs}{type_binders} : Type where"
        ind_block = "\n".join([header, *ctor_lines])

        blocks = [ind_block]
        spec_and_params = [*self.args_of(d.name), *(_name(p) for p in params)]
        for i, (ctor, args) in enumerate(d.constructors):
            self.prefix[ctor] = self.prefix[d.name]
            self.consts[ctor] = (args, own)
            if params:
                self.poly_consts[ctor] = (params, args, own)
            c_ty = self._type(curried(args, own))
            rhs = _apply(f"@{_name(d.name)}.«ctor:{i}»", spec_and_params)
            blocks.append(f"abbrev {_name(ctor)}{specs}{type_binders} : {c_ty} :=\n  {rhs}")

        rec_name = d.name + ".rec"
        lean_rec = f"{_name(d.name)}.«rec:axw»"
        self.recursors[rec_name] = lean_rec
        self.prefix[rec_name] = self.prefix[d.name]
        rec_args = (*recursor_args(accepted, GAMMA), own)
        self.poly_consts[rec_name] = ((*params, GAMMA), rec_args, GAMMA)
        rec_ty = self._type(curried(rec_args, GAMMA))
        rec_binders = f"{specs}{type_binders} ({_name(GAMMA)} : Type)"
        rec_rhs = _apply(
            f"@{_name(d.name)}.rec",
            [*spec_and_params, f"(fun _ => {_name(GAMMA)})"],
        )
        blocks.append(f"noncomputable abbrev {lean_rec}{rec_binders} : {rec_ty} :=\n  {rec_rhs}")
        return "\n\n".join(blocks)

    def _typedef(self, d: Declaration) -> str:
        """`abbrev T : Type := @Subtype τ P` (logic-spec §19.10)."""
        assert d.pred is not None
        self.typedefs[d.name] = Accepted("typedef", d.computed_hash, over=d.over, pred=d.pred)
        domain, rho = split_over(d.over)
        result = PROP_RESULT if rho == PROP_TYPE else rho
        self.consts[d.name + ".rep"] = ((d.name, *domain), result)
        self.params = {}
        binders = self.binders(d.name)
        value = f"@_root_.Subtype {self._type(d.over)} {self.term(d.pred, ())}"
        return f"abbrev {_name(d.name)}{binders} : Type :=\n  {value}"

    def _spec(self, d: Declaration) -> str:
        """A spec becomes the parameters (c : σ) (hc : Q c) of the later declarations."""
        statement = self.statements[d.exists][0]
        table = self.table
        n = len(d.args)
        variables = tuple(table.make(("var", i)) for i in reversed(range(n)))
        constant = table.make(("pred" if d.result == PROP_RESULT else "app", d.name, variables))
        for sort in reversed(d.args):
            constant = table.make(("lam", sort, constant))
        law = table.instantiate(table.nodes[statement][2], (constant,))
        result = PROP_TYPE if d.result == PROP_RESULT else d.result
        self.consts[d.name] = (d.args, d.result)
        self.specs[d.name] = law
        self.spec_binders.append(f"({_spec(d.name)} : {self._type(curried(d.args, result))})")
        self.spec_args.append(_spec(d.name))
        self.params = {}
        self.spec_binders.append(f"({_spec_law(d.name)} : {self.prop(law, ())})")
        self.spec_args.append(_spec_law(d.name))
        return (
            f"-- {d.name}: a parameter of the declarations below, with its law from "
            f"{d.exists} (logic-spec §19.10)"
        )

    def _param_type(self, sorts: tuple[Type, ...]) -> str:
        return " → ".join([*(self._type(s) for s in sorts), "Prop"])

    def signature(self, statement: Prop) -> Signature:
        """Schematic variables in order of first occurrence, with argument types."""
        result: Signature = {}

        def go(p: Prop, delta: Delta) -> None:
            node = self.table.nodes[p]
            tag = node[0]
            if tag == "atom":
                result.setdefault(node[1], ())
            elif tag == "pvar":
                for a in node[2]:
                    go(a, delta)
                result.setdefault(node[1], tuple(self.sort_of(a, delta) for a in node[2]))
            elif tag in ("and", "or", "imp", "eq"):
                go(node[1], delta)
                go(node[2], delta)
            elif tag in ("forall", "exists", "lam"):
                go(node[2], (*delta, node[1]))
            elif tag in ("app", "pred", "call", "papp"):
                for a in node[2]:
                    go(a, delta)

        go(statement, ())
        return result

    # --- propositions and terms (interop-spec §3.4) --------------------------------

    def sort_of(self, term: Prop, delta: Delta) -> Type:
        """The type of a term (a sort before fragment L4)."""
        node = self.table.nodes[term]
        tag = node[0]
        if tag == "var":
            return delta[-1 - node[1]]
        if tag == "call":
            result = delta[-1 - node[1]]
            for _ in node[2]:
                result = result[2]
            return result
        if tag == "lam":
            return ("fun", node[1], self.sort_of(node[2], (*delta, node[1])))
        if tag == "papp":
            name, args, types = node[1], node[2], node[3]
            if name == NAT_REC:
                step = ("fun", _NAT, ("fun", GAMMA, GAMMA))
                type_params: tuple[str, ...] = (GAMMA,)
                arg_types: tuple[Type, ...] = (GAMMA, step, _NAT)
                res: Type = GAMMA
            else:
                type_params, arg_types, res = self.poly_consts[name]
            mapping = dict(zip(type_params, types, strict=True))
            ty = rename_type(res, mapping)
            for _ in range(len(args) - len(arg_types)):
                ty = ty[2]
            return ty
        if tag == "app":
            arg_types, res = self.consts[node[1]]
            ty = res
            for _ in range(len(node[2]) - len(arg_types)):
                ty = ty[2]
            return ty
        return PROP_TYPE

    def term(self, term: Prop, delta: Delta, replace: dict[Prop, str] | None = None) -> str:
        if replace and term in replace:
            return replace[term]
        node = self.table.nodes[term]
        tag = node[0]
        if tag == "var":
            return _var(len(delta) - 1 - node[1])
        if tag == "call":
            head = _var(len(delta) - 1 - node[1])
            return _apply(head, [self.term(a, delta, replace) for a in node[2]])
        if tag == "lam":
            body = self.term(node[2], (*delta, node[1]), replace)
            return f"(fun ({_var(len(delta))} : {self._type(node[1])}) => {body})"
        if tag == "papp":
            types = [self._type(ty) for ty in node[3]]
            args = [self.term(a, delta, replace) for a in node[2]]
            return self._poly_constant(node[1], types, args)
        if tag == "app":
            return self._constant(node[1], [self.term(a, delta, replace) for a in node[2]])
        return self.prop(term, delta)  # a proposition used as a term (fragment L4)

    def prop(self, prop: Prop, delta: Delta) -> str:
        node = self.table.nodes[prop]
        tag = node[0]
        if tag in ("var", "call", "lam", "app", "papp"):  # a Prop-typed term or application
            return self.term(prop, delta)
        if tag == "false":
            return "_root_.False"
        if tag == "atom":
            # Schematic variables that are not parameters of the declaration occur
            # only inside the proof; they are uniformly replaced by True (§3.5).
            return _name(node[1]) if self.params.get(node[1]) == () else "_root_.True"
        if tag == "pvar":
            sorts = tuple(self.sort_of(a, delta) for a in node[2])
            if self.params.get(node[1]) != sorts:
                return "_root_.True"
            return _apply(_name(node[1]), [self.term(a, delta) for a in node[2]])
        if tag == "pred":
            return self._constant(node[1], [self.term(a, delta) for a in node[2]])
        if tag in ("forall", "exists"):
            quantifier = "∀" if tag == "forall" else "∃"
            body = self.prop(node[2], (*delta, node[1]))
            return f"({quantifier} ({_var(len(delta))} : {self._type(node[1])}), {body})"
        if tag == "eq":
            sort = self._type(self.sort_of(node[1], delta))
            return f"(@_root_.Eq {sort} {self.term(node[1], delta)} {self.term(node[2], delta)})"
        symbol = {"and": "∧", "or": "∨", "imp": "→"}[tag]
        return f"({self.prop(node[1], delta)} {symbol} {self.prop(node[2], delta)})"

    def _lambda(self, sorts: tuple[Type, ...], delta: Delta, body: str) -> str:
        binders = " ".join(
            f"({_var(len(delta) + i)} : {self._type(sort)})" for i, sort in enumerate(sorts)
        )
        return f"(fun {binders} => {body})"

    # --- proofs (interop-spec §3.5) ---------------------------------------------------

    def proof(self, delta: Delta, gamma: Context, node: Node) -> tuple[Prop, str]:
        """Optionally share proof nodes within their exact lexical context.

        A changed term/hypothesis context starts its own let scope. Thus a proof
        mentioning a bound variable never escapes the binder that introduced it.
        The unshared export remains available for byte-stable small examples.
        """
        if not self.share_proofs:
            return self._proof(delta, gamma, node)
        key = (delta, tuple(sorted(gamma.items())))
        owner = key not in self.proof_scopes
        if owner:
            self.proof_scopes[key] = ({}, [])
        memo, bindings = self.proof_scopes[key]
        node_key = self._proof_key(node)
        if node_key in memo:
            return memo[node_key]
        prop, term = self._proof(delta, gamma, node)
        # Small leaves are cheaper to repeat than to bind with a large explicit type.
        if len(term) > 200:
            name = f"«proof:{self.next_proof}»"
            self.next_proof += 1
            bindings.append((name, self.prop(prop, delta), term))
            memo[node_key] = (prop, name)
        else:
            memo[node_key] = (prop, term)
        result = memo[node_key][1]
        if owner:
            del self.proof_scopes[key]
            result = self._proof_lets(bindings, result)
        return prop, result

    @staticmethod
    def _proof_lets(bindings: list[tuple[str, str, str]], result: str) -> str:
        """Keep only multiply used nodes; inline single uses without type overhead."""
        pattern = re.compile(r"«proof:\d+»")
        counts = Counter(pattern.findall(result))
        for _, _, term in bindings:
            counts.update(pattern.findall(term))
        replacements: dict[str, str] = {}
        kept = []
        for name, type_, term in bindings:
            term = pattern.sub(lambda match: replacements.get(match[0], match[0]), term)
            if counts[name] > 1:
                kept.append(f"let {name} : {type_} := {term};\n")
                replacements[name] = name
            else:
                replacements[name] = term
        result = pattern.sub(lambda match: replacements.get(match[0], match[0]), result)
        return "(" + "".join(kept) + result + ")" if kept else result

    def _proof_key(self, node: Node) -> int:
        """Intern structural proof keys, excluding source paths, in linear space."""
        found = self.proof_ids.get(id(node))
        if found is not None:
            return found

        def freeze(value: Any) -> Any:
            if isinstance(value, dict):
                return tuple((k, freeze(v)) for k, v in sorted(value.items()))
            if isinstance(value, tuple):
                if len(value) > 1 and isinstance(value[1], str) and value[1].startswith("$"):
                    return ("proof", self._proof_key(value))
                return tuple(freeze(v) for v in value)
            return value

        key = (node[0], *(freeze(v) for v in node[2:]))
        result = self.proof_keys.setdefault(key, len(self.proof_keys))
        self.proof_ids[id(node)] = result
        return result

    def _proof(self, delta: Delta, gamma: Context, node: Node) -> tuple[Prop, str]:
        """The conclusion of an accepted derivation node and its Lean term."""
        table = self.table
        rule = node[0]

        def show(p: Prop, d: Delta = delta) -> str:
            return self.prop(p, d)

        if rule == "hyp":
            prop, depth = gamma[node[2]]
            return table.shift(prop, len(delta) - depth), _hyp(node[2])

        if rule == "and_i":
            a, left = self.proof(delta, gamma, node[2])
            b, right = self.proof(delta, gamma, node[3])
            return table.make(
                ("and", a, b)
            ), f"(@_root_.And.intro {show(a)} {show(b)} {left} {right})"

        if rule in ("and_e1", "and_e2"):
            premise, of = self.proof(delta, gamma, node[2])
            _, a, b = table.nodes[premise]
            field = "left" if rule == "and_e1" else "right"
            return (a if rule == "and_e1" else b), f"(@_root_.And.{field} {show(a)} {show(b)} {of})"

        if rule == "or_i1":
            a, of = self.proof(delta, gamma, node[2])
            b = node[3]
            return table.make(("or", a, b)), f"(@_root_.Or.inl {show(a)} {show(b)} {of})"

        if rule == "or_i2":
            a = node[2]
            b, of = self.proof(delta, gamma, node[3])
            return table.make(("or", a, b)), f"(@_root_.Or.inr {show(a)} {show(b)} {of})"

        if rule == "or_e":
            _, _, of_node, left_name, left_node, right_name, right_node = node
            premise, of = self.proof(delta, gamma, of_node)
            _, a, b = table.nodes[premise]
            depth = len(delta)
            c, left = self.proof(delta, {**gamma, left_name: (a, depth)}, left_node)
            _, right = self.proof(delta, {**gamma, right_name: (b, depth)}, right_node)
            return c, (
                f"(@_root_.Or.elim {show(a)} {show(b)} {show(c)} {of} "
                f"(fun ({_hyp(left_name)} : {show(a)}) => {left}) "
                f"(fun ({_hyp(right_name)} : {show(b)}) => {right}))"
            )

        if rule == "imp_i":
            _, _, name, hyp, body_node = node
            c, body = self.proof(delta, {**gamma, name: (hyp, len(delta))}, body_node)
            return table.make(("imp", hyp, c)), f"(fun ({_hyp(name)} : {show(hyp)}) => {body})"

        if rule == "imp_e":
            fn_prop, fn = self.proof(delta, gamma, node[2])
            _, arg = self.proof(delta, gamma, node[3])
            return table.nodes[fn_prop][2], f"({fn} {arg})"

        if rule == "false_e":
            _, of = self.proof(delta, gamma, node[2])
            goal = node[3]
            return goal, f"(@_root_.False.elim {show(goal)} {of})"

        if rule == "all_i":
            _, _, sort, body_node = node
            c, body = self.proof((*delta, sort), gamma, body_node)
            return table.make(("forall", sort, c)), self._lambda((sort,), delta, body)

        if rule == "all_e":
            premise, of = self.proof(delta, gamma, node[2])
            term = node[3]
            conclusion = table.instantiate(table.nodes[premise][2], (term,))
            return conclusion, f"({of} {self.term(term, delta)})"

        if rule == "ex_i":
            _, _, prop, witness, of_node = node
            sort = self.sort_of(witness, delta)
            _, of = self.proof(delta, gamma, of_node)
            motive = self._lambda((sort,), delta, show(prop, (*delta, sort)))
            witness_text = self.term(witness, delta)
            return table.make(("exists", sort, prop)), (
                f"(@_root_.Exists.intro {self._type(sort)} {motive} {witness_text} {of})"
            )

        if rule == "ex_e":
            _, _, of_node, name, body_node = node
            premise, of = self.proof(delta, gamma, of_node)
            _, sort, prop = table.nodes[premise]
            inner = (*delta, sort)
            c, body = self.proof(inner, {**gamma, name: (prop, len(inner))}, body_node)
            conclusion = table.lower(c, "$")
            motive = self._lambda((sort,), delta, show(prop, inner))
            x = _var(len(delta))
            return conclusion, (
                f"(@_root_.Exists.elim {self._type(sort)} {motive} {show(conclusion)} {of} "
                f"(fun ({x} : {self._type(sort)}) ({_hyp(name)} : {show(prop, inner)}) => {body}))"
            )

        if rule == "eq_refl":
            term = node[2]
            sort = self._type(self.sort_of(term, delta))
            return table.make(("eq", term, term)), f"(@_root_.rfl {sort} {self.term(term, delta)})"

        if rule == "eq_e":
            _, _, eq_node, motive, of_node = node
            premise, eq = self.proof(delta, gamma, eq_node)
            _, left, right = table.nodes[premise]
            sort = self.sort_of(left, delta)
            _, of = self.proof(delta, gamma, of_node)
            motive_text = self._lambda((sort,), delta, show(motive, (*delta, sort)))
            return table.instantiate(motive, (right,)), (
                f"(@_root_.Eq.subst {self._type(sort)} {motive_text} {self.term(left, delta)} "
                f"{self.term(right, delta)} {eq} {of})"
            )

        if rule in ("thm", "ax"):
            _, _, name, _, subst, sort_args = node
            statement, signature, sort_params = self.statements[name]
            args = [*self.args_of(name), *(self._type(sort_args[p]) for p in sort_params)]
            if sort_args:
                statement = table.rename_sorts(statement, sort_args)
                signature = {
                    k: tuple(rename_type(s, sort_args) for s in v) for k, v in signature.items()
                }
            for key, sorts in signature.items():
                if key in subst:
                    params, body = subst[key]
                    value = show(body, (*delta, *params))
                    args.append(self._lambda(params, delta, value) if params else value)
                elif self.params.get(key) == sorts:
                    args.append(_name(key))
                else:
                    args.append(
                        self._lambda(sorts, delta, "_root_.True") if sorts else "_root_.True"
                    )
            return table.substitute(statement, subst), _apply(_name(name), args)

        if rule == "def":  # the theorem written after the definition
            name, types = node[2], node[4]
            statement, _, type_params = self.statements[name]
            args = [*self.args_of(name), *(self._type(ty) for ty in types)]
            if types:
                mapping = dict(zip(type_params, types, strict=True))
                statement = table.rename_sorts(statement, mapping)
            return statement, _apply(_name(name + "._def"), args)

        if rule == "spec":
            return self.specs[node[2]], _spec_law(node[2])

        if rule in ("typedef_pred", "typedef_inj", "typedef_lift"):
            name = node[2]
            sigmas = node[4] if rule == "typedef_lift" else ()
            conclusion = typedef_law(table, name, self.typedefs[name], rule, sigmas)
            names = [_var(len(delta) + i) for i in range(len(sigmas) + 2)]
            if rule == "typedef_pred":
                lean = f"fun {names[0]} => _root_.Subtype.property {names[0]}"
            elif rule == "typedef_inj":
                lean = f"fun {names[0]} {names[1]} {_LIFT} => _root_.Subtype.ext {_LIFT}"
            else:  # T4: g s̄ = ⟨F s̄, h s̄⟩
                f, s_names = names[0], names[1 : len(sigmas) + 1]
                value, proof = _apply(f, s_names), _apply(_LIFT, s_names)
                bound = f"fun {' '.join(s_names)} => " if s_names else ""
                lean = f"fun {f} {_LIFT} => ⟨{bound}⟨{value}, {proof}⟩, {bound}_root_.rfl⟩"
            return conclusion, f"(show {show(conclusion)} from {lean})"

        if rule in ("ind_inj", "ind_distinct", "ind_induct", "ind_rec"):
            name = node[2]
            decl = self.datatypes[name]
            types = node[-1]
            ctors: tuple[int, ...] = ()
            if rule in ("ind_inj", "ind_rec"):
                ctors = (node[4],)
            elif rule == "ind_distinct":
                ctors = node[4]
            conclusion = inductive_law(table, decl, rule, ctors, types)
            if rule == "ind_inj":
                n = len(decl.constructors[ctors[0]][1])
                vars_ = " ".join("_" for _ in range(2 * n))
                rfls = "_root_.rfl"
                for _ in range(1, n):
                    rfls = f"(_root_.And.intro {rfls} _root_.rfl)"
                lean = f"fun {vars_} {_LIFT} => by cases {_LIFT}; exact {rfls}"
            elif rule == "ind_distinct":
                i, j = ctors
                n = len(decl.constructors[i][1]) + len(decl.constructors[j][1])
                vars_ = " ".join("_" for _ in range(n))
                binders = f"{vars_} {_LIFT}" if n else _LIFT
                lean = f"fun {binders} => nomatch {_LIFT}"
            elif rule == "ind_induct":
                m = len(decl.constructors)
                names = [_var(len(delta) + i) for i in range(m + 2)]
                p_name, hs, x_name = names[0], names[1 : m + 1], names[m + 1]
                rec_args = [
                    *self.args_of(name),
                    *(self._type(ty) for ty in types),
                    p_name,
                    *hs,
                    x_name,
                ]
                lean = f"fun {' '.join(names)} => {_apply(f'@{_name(name)}.rec', rec_args)}"
            else:  # ind_rec: ι-reduction holds by rfl
                m = len(decl.constructors)
                n = len(decl.constructors[ctors[0]][1])
                vars_ = " ".join("_" for _ in range(m + n))
                lean = f"fun {vars_} => _root_.rfl"
            return conclusion, f"(show {show(conclusion)} from {lean})"

        if rule == "nat_rec":
            ctor, types = node[2], node[3]
            conclusion = nat_rec_law(table, ctor, types[0])
            vars_ = "_ _" if ctor == 0 else "_ _ _"
            return conclusion, f"(show {show(conclusion)} from fun {vars_} => _root_.rfl)"

        raise AssertionError(f"unhandled rule {rule!r}")
