"""Fragment L4T in the DSL: `thy.typedef`, `thy.specify`, `ctx.lift` (language-spec §19,
logic-spec §19)."""

import importlib.util
import shutil
import subprocess
from pathlib import Path
from types import ModuleType

import pytest

from axiomweave import (
    EXTENSIONAL_AXIOMS,
    Eq,
    Exists,
    Falsehood,
    ForAll,
    Fun,
    Lam,
    Prop,
    SortParam,
    Status,
    Theory,
    Var,
)
from axiomweave.backends.lean import check_axioms, export_lean
from axiomweave.errors import AxwTypeError, DeclarationError
from axiomweave.language.proof import ProofContext
from axiomweave.lib.arithmetic.peano import Nat, add, arith, zero
from axiomweave.lib.hol.hol import hol

ROOT = Path(__file__).resolve().parents[2]


def load_example() -> ModuleType:
    path = ROOT / "examples" / "logic" / "type_definitions.py"
    spec = importlib.util.spec_from_file_location("type_definitions_example", path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.fixture(scope="module")
def example() -> ModuleType:
    module = load_example()
    module.report = module.thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
    return module


def test_the_chained_example_is_verified(example: ModuleType) -> None:
    """Int → add → EvenInt → double (logic-spec §19.6)."""
    pytest.importorskip("sympy")  # ring on Nat needs SymPy
    report = example.report
    assert report.ok, str(report)
    assert example.thy._fragment == "L4T"
    axioms = {r.name.rsplit(".", 1)[1]: r.axioms for r in report.results}
    assert axioms["even_rep"] == {"hol.funext", "hol.propext"}
    assert {"hol.funext", "hol.propext", "arith.induction"} <= axioms["rep_add"]
    kinds = [d["kind"] for d in example.thy._export["declarations"]]
    assert kinds.count("typedef") == 2 and kinds.count("spec") == 2


def test_rep_and_the_laws(example: ModuleType) -> None:
    Int, EvenInt, int_add = example.Int, example.EvenInt, example.int_add
    i = Var("i", Int)
    assert str(Int.rep(i)) == "(λx1:Nat. (λx2:Nat. Int.rep(i, x1, x2)))"
    assert Int.rep(i).type == Fun(Nat, Nat, Prop)
    assert str(EvenInt.rep(Var("e", EvenInt))) == "EvenInt.rep(e)"
    assert str(EvenInt.pred_law.statement) == "∀t:EvenInt. ∃j:Int. EvenInt.rep(t) = add(j, j)"
    assert str(Int.inj_law.statement).startswith("∀t:Int. ∀u:Int. (λx1:Nat.")
    assert str(int_add.law).startswith("∀i:Int. ∀j:Int. (λx1:Nat. (λx2:Nat. Int.rep(add(i, j)")
    assert Int.rep_const.name == "examples.type_definitions.Int.rep"


def test_rep_takes_a_term_of_the_type(example: ModuleType) -> None:
    with pytest.raises(DeclarationError):
        example.Int.rep(Var("n", Nat))


def fresh_theory(*imports: Theory) -> Theory:
    return Theory("demo.typedef", imports=list(imports or (arith, hol)))


def test_typedef_declaration_errors() -> None:
    thy = fresh_theory()
    n = Var("n", Nat)
    good = Lam(n, Eq(n, n))
    for over, pred in [
        (Fun(Fun(Nat, Nat), Prop), Lam(Var("f", Fun(Nat, Nat)), Falsehood)),  # function argument
        (Fun(Prop, Nat), Lam(Var("p", Prop), Falsehood)),  # Prop argument
        (SortParam("A"), Lam(Var("a", SortParam("A")), Falsehood)),  # sort parameter
        (Nat, Lam(n, n)),  # the predicate is not Nat → Prop
        (Nat, Eq(zero, zero)),  # not a term
        (Nat, Lam(n, Eq(n, Var("m", Nat)))),  # a free variable
        (Nat, Lam(n, Prop.symbol("Q"))),  # a schematic variable
    ]:
        with pytest.raises((DeclarationError, AxwTypeError)):
            thy.typedef("T", over, pred)
    with pytest.raises(DeclarationError, match="invalid typedef name"):
        thy.typedef("a.b", Nat, good)
    with pytest.raises(DeclarationError, match="import axiomweave.lib.hol"):
        Theory("demo.nohol", imports=[arith]).typedef("T", Nat, good)
    thy.typedef("T", Nat, good)
    with pytest.raises(DeclarationError, match="already declared"):
        thy.typedef("T", Nat, good)


def test_specify_needs_a_closed_existence_theorem() -> None:
    thy = fresh_theory()
    n = Var("n", Nat)
    A = SortParam("A")

    @thy.theorem
    def universal() -> Prop:
        return ForAll(n, Eq(n, n))

    @thy.theorem
    def schematic() -> Prop:
        return Exists(n, Prop.symbol("Q"))

    @thy.theorem
    def polymorphic() -> Prop:
        return Exists(Var("a", A), Eq(Var("a", A), Var("a", A)))

    @thy.theorem
    def higher() -> Prop:
        return Exists(Var("f", Fun(Fun(Nat, Nat), Nat)), Falsehood >> Falsehood)

    for theorem in (universal, schematic, polymorphic, higher):
        with pytest.raises(DeclarationError):
            thy.specify("c", theorem)
    other = Theory("demo.other", imports=[arith])

    @other.theorem
    def elsewhere() -> Prop:
        return Exists(n, Eq(n, n))

    with pytest.raises(DeclarationError, match="environment"):
        thy.specify("c", elsewhere)


def test_a_spec_of_an_unproven_theorem_is_not_emitted() -> None:
    thy = fresh_theory()
    n = Var("n", Nat)

    @thy.theorem
    def some() -> Prop:
        return Exists(n, Eq(n, zero))

    c = thy.specify("c", some)

    @thy.theorem
    def use() -> Prop:
        return Eq(c(), zero)

    @thy.proof(use)
    def _(ctx: ProofContext) -> None:
        ctx.exact(ctx.thm(c))

    report = thy.check(EXTENSIONAL_AXIOMS)
    assert report.results[-1].status is Status.REJECTED
    assert "no elaborated proof" in str(report.results[-1].diagnostics[0])
    assert all(d["kind"] != "spec" for d in thy._export["declarations"])


def test_spec_of_a_constant_and_its_law() -> None:
    thy = fresh_theory()
    n = Var("n", Nat)

    @thy.theorem
    def some() -> Prop:
        return Exists(n, Eq(n, add(zero, zero)))

    @thy.proof(some)
    def _(ctx: ProofContext) -> None:
        ctx.exists(add(zero, zero))
        ctx.rfl()

    c = thy.specify("c", some)
    assert str(c.law) == "c = add(zero, zero)"

    @thy.theorem
    def use() -> Prop:
        return Eq(c(), add(zero, zero))

    @thy.proof(use)
    def _(ctx: ProofContext) -> None:
        ctx.exact(ctx.thm(c))

    report = thy.check(EXTENSIONAL_AXIOMS)
    assert report.ok, str(report)
    assert thy._fragment == "L4T"


def test_lift_errors(example: ModuleType) -> None:
    Int = example.Int
    thy = fresh_theory(example.thy)
    A = SortParam("A")
    i = Var("i", Int)

    @thy.theorem
    def bad() -> Prop:
        return ForAll(Var("a", A), Eq(Var("a", A), Var("a", A)))

    @thy.proof(bad)
    def _(ctx: ProofContext) -> None:
        ctx.lift(Int, Lam(Var("a", A), Int.rep(i)))

    @thy.theorem
    def wrong_type() -> Prop:
        return Falsehood >> Falsehood

    @thy.proof(wrong_type)
    def _(ctx: ProofContext) -> None:
        ctx.lift(Int, Lam(Var("n", Nat), Var("n", Nat)))

    @thy.theorem
    def not_a_typedef() -> Prop:
        return Falsehood >> Falsehood

    @thy.proof(not_a_typedef)
    def _(ctx: ProofContext) -> None:
        ctx.lift(Nat, Var("n", Nat))

    @thy.theorem
    def substituted() -> Prop:
        return Falsehood >> Falsehood

    @thy.proof(substituted)
    def _(ctx: ProofContext) -> None:
        ctx.thm(Int.pred_law, {Prop.symbol("Q"): Falsehood})

    results = {r.name.rsplit(".", 1)[1]: r for r in thy.check(EXTENSIONAL_AXIOMS).results}
    assert "sort parameters" in str(results["bad"].diagnostics[0])
    assert "not a function into" in str(results["wrong_type"].diagnostics[0])
    assert "expects a TypeDef" in str(results["not_a_typedef"].diagnostics[0])
    assert "takes no substitution" in str(results["substituted"].diagnostics[0])


# --- Lean export (logic-spec §19.10) --------------------------------------------------


def test_lean_export_of_type_definitions(example: ModuleType, tmp_path: Path) -> None:
    """Subtype for typedefs, parameters for specs, and no Classical.choice."""
    pytest.importorskip("sympy")  # ring on Nat needs SymPy
    path = example.thy.export(tmp_path / "td.axwp")
    export = export_lean(path.read_bytes(), EXTENSIONAL_AXIOMS)
    text = export.text
    assert "abbrev «examples».«type_definitions».«Int» : Type :=\n  @_root_.Subtype" in text
    assert "(«examples.type_definitions.add» :" in text  # a spec is a parameter
    assert "_root_.Subtype.property" in text and "_root_.Subtype.ext" in text
    assert "Classical" not in text
    lean = shutil.which("lean")
    if lean is None:
        pytest.skip("`lean` not found; the generated text is not compiled")
    target = tmp_path / "td.lean"
    target.write_text(text, encoding="utf-8")
    checked = subprocess.run(
        [lean, str(target)], capture_output=True, text=True, encoding="utf-8", check=False
    )
    assert checked.returncode == 0, checked.stdout + checked.stderr
    assert check_axioms(export, checked.stdout) == []
    assert "Classical.choice" not in checked.stdout


def test_counterexample_search_skips_type_definitions(example: ModuleType) -> None:
    """Z3 would ignore the typedef laws: ∀t. P(rep t) holds by T1 (interop-spec §4.1)."""
    pytest.importorskip("z3")
    from axiomweave.backends.smt import counterexample

    Int, int_add = example.Int, example.int_add
    i = Var("i", Int)
    assert counterexample(ForAll(i, Eq(i, i))).status == "unknown"
    assert counterexample(ForAll(i, Eq(int_add(i, i), i))).status == "unknown"
