"""Definitions in the DSL (language-spec §17) and their Lean export (interop-spec §3)."""

import json
import shutil
import subprocess
from pathlib import Path

import pytest

from axiomweave import Definition, Eq, ForAll, Ne, ProofContext, Prop, Status, Theory, Var
from axiomweave.backends.lean import export_lean
from axiomweave.errors import AxwTypeError, DeclarationError, TacticError
from axiomweave.kernel import STANDARD_AXIOMS, check_bundle
from axiomweave.kernel.axioms import ARITH_STATEMENTS
from axiomweave.lib.arithmetic.peano import Nat, add, arith, mul, numeral, succ, zero

x, y = Var("x", Nat), Var("y", Nat)


def functions() -> tuple[Theory, Definition, Definition, Definition]:
    thy = Theory("demo.functions", imports=[arith])
    double = thy.define("double", [Nat], Nat, lambda x: add(x, x))
    fact = thy.define_rec(
        "fact", [], Nat, zero=lambda: numeral(1), succ=lambda n, rec: mul(succ(n), rec)
    )
    power = thy.define_rec(
        "pow", [Nat], Nat, zero=lambda m: numeral(1), succ=lambda m, n, rec: mul(rec, m)
    )
    return thy, double, fact, power


def prove_fact_two(thy: Theory, fact: Definition) -> None:
    @thy.theorem
    def fact_two() -> Prop:
        return Eq(fact(numeral(2)), numeral(2))

    @thy.proof(fact_two)
    def _(ctx: ProofContext) -> None:
        zero_eq, succ_eq = ctx.and_left(ctx.thm(fact)), ctx.and_right(ctx.thm(fact))
        ctx.rewrite(ctx.spec(succ_eq, numeral(1)))
        ctx.rewrite(ctx.spec(succ_eq, zero))
        ctx.rewrite(zero_eq)
        ctx.norm_num()


# --- declaring ------------------------------------------------------------------------


def test_statements_of_the_definitions() -> None:
    _, double, fact, power = functions()
    assert double.statement == ForAll(x, Eq(double(x), add(x, x)))
    n, m = Var("n", Nat), Var("m", Nat)
    assert fact.statement == Eq(fact(zero), numeral(1)) & ForAll(
        n, Eq(fact(succ(n)), mul(succ(n), fact(n)))
    )
    assert power.statement == ForAll(m, Eq(power(m, zero), numeral(1))) & ForAll(
        [m, n], Eq(power(m, succ(n)), mul(power(m, n), m))
    )
    assert (double.recursive, fact.recursive) == (False, True)
    assert fact.axioms == frozenset(ARITH_STATEMENTS) and double.axioms == frozenset()


def test_definitions_verify_and_record_their_axioms() -> None:
    thy, double, fact, _ = functions()
    prove_fact_two(thy, fact)

    @thy.theorem
    def double_two() -> Prop:
        return Eq(double(numeral(2)), numeral(4))

    @thy.proof(double_two)
    def _(ctx: ProofContext) -> None:
        ctx.rewrite(ctx.spec(ctx.thm(double), numeral(2)))
        ctx.norm_num()

    results = {r.name: r for r in thy.check().results}
    fact_two = results["demo.functions.fact_two"]
    assert fact_two.status is Status.VERIFIED, fact_two.diagnostics
    assert fact_two.axioms == frozenset(ARITH_STATEMENTS)  # the recursion's dependencies
    assert results["demo.functions.double_two"].status is Status.VERIFIED
    assert thy._fragment == "L2D"


def test_exported_certificate_verifies_independently(tmp_path: Path) -> None:
    thy, _, fact, _ = functions()
    prove_fact_two(thy, fact)
    assert thy.check().ok
    path = thy.export(tmp_path / "functions.axwp")
    report = check_bundle(path.read_bytes(), STANDARD_AXIOMS)
    assert report.ok
    kinds = {r.name: (r.kind, r.status) for r in report.results}
    assert kinds["demo.functions.fact"] == ("definition", "ACCEPTED")
    data = json.loads(path.read_text(encoding="utf-8"))
    assert data["fragment"] == "L2D"


def test_definitions_build_terms_like_constants() -> None:
    thy, double, _, _ = functions()
    assert double(numeral(1)).sort == Nat
    one = thy.define("one", [], Nat, lambda: succ(zero))
    assert one().sort == Nat
    with pytest.raises(AxwTypeError):
        double(numeral(1), numeral(2))


@pytest.mark.parametrize(
    ("make", "message"),
    [
        (lambda thy: thy.define("f", [Nat], Nat, lambda a, b: a), "must take 1 parameters"),
        (lambda thy: thy.define("f", [Nat], Nat, lambda a: Eq(a, a)), "must return a Term"),
        (lambda thy: thy.define("f", [Nat], Nat, lambda a: add(a, y)), "uses other variables"),
        (lambda thy: thy.define("f", [Nat], "not_a_type", lambda a: a), "expected a type"),
        (lambda thy: thy.define("f", [Nat], Prop, lambda a: a), "expected Prop"),
        (
            lambda thy: thy.define_rec("f", [], Nat, zero=lambda: zero, succ=lambda n: n),
            "succ must take 2 parameters",
        ),
        (
            lambda thy: thy.define_rec("f", [Nat], Nat, zero=lambda: zero, succ=lambda m, n, r: r),
            "zero must take 1 parameters",
        ),
        (lambda thy: thy.define("double", [Nat], Nat, lambda a: a), "already declared"),
    ],
)
def test_declaration_errors(make: object, message: str) -> None:
    thy, *_ = functions()
    with pytest.raises((DeclarationError, AxwTypeError), match=message):
        make(thy)  # type: ignore[operator]


def test_step_may_not_apply_the_function_elsewhere() -> None:
    thy = Theory("demo.bad", imports=[arith])
    calls: list[object] = []

    def step(n: object, rec: object) -> object:
        calls.append(rec)
        # rec is f(n); building f(S(n)) needs the handle, reachable from rec's head
        head = rec._node[1]  # type: ignore[attr-defined]
        return head(succ(n))  # type: ignore[arg-type]

    with pytest.raises(DeclarationError, match="only as the recursive call"):
        thy.define_rec("f", [], Nat, zero=lambda: zero, succ=step)
    assert calls
    assert not thy._declarations  # nothing was added


def test_recursion_needs_arith() -> None:
    from axiomweave.lib.logic.predicate import predicate

    thy = Theory("demo.nonat", imports=[predicate])
    with pytest.raises(DeclarationError, match="needs the arith theory"):
        thy.define_rec("f", [], Nat, zero=lambda: zero, succ=lambda n, rec: rec)


def test_thm_of_a_definition_takes_no_substitution() -> None:
    thy, double, _, _ = functions()

    @thy.theorem
    def t() -> Prop:
        return ForAll(x, Eq(double(x), add(x, x)))

    @thy.proof(t)
    def _(ctx: ProofContext) -> None:
        with pytest.raises(TacticError, match="takes no substitution"):
            ctx.thm(double, {Prop.symbol("P"): Eq(zero, zero)})
        ctx.exact(ctx.thm(double))

    result = thy.check().results[-1]
    assert result.status is Status.VERIFIED
    assert result.axioms == frozenset()  # an explicit definition needs no axioms


def test_automation_does_not_use_definitions() -> None:
    thy, double, _, _ = functions()

    @thy.theorem
    def t() -> Prop:
        return Eq(double(zero), zero)

    @thy.proof(t)
    def _(ctx: ProofContext) -> None:
        assert all(getattr(c, "name", "") != "demo.functions.double" for c in ctx.search(50))
        ctx.rewrite(ctx.spec(ctx.thm(double), zero))
        ctx.norm_num()

    assert thy.check().results[-1].status is Status.VERIFIED


def test_earlier_certificates_keep_their_hashes() -> None:
    # Theories without definitions stay in their fragment; the kernel change did not
    # touch their encoding (kernel-spec §18.1).
    thy = Theory("demo.plain", imports=[arith])

    @thy.theorem
    def t() -> Prop:
        return Eq(add(zero, zero), zero)

    @thy.proof(t)
    def _(ctx: ProofContext) -> None:
        ctx.exact(ctx.spec(ctx.thm(arith_add_zero()), zero))

    assert thy.check().ok
    assert thy._fragment == "L2"


def arith_add_zero() -> object:
    from axiomweave.lib.arithmetic.peano import add_zero

    return add_zero


# --- Lean export ------------------------------------------------------------------------


def test_lean_export_of_definitions(tmp_path: Path) -> None:
    thy, _, fact, _ = functions()
    prove_fact_two(thy, fact)
    assert thy.check().ok
    path = thy.export(tmp_path / "functions.axwp")
    text = export_lean(path.read_bytes(), STANDARD_AXIOMS).text
    assert (
        "noncomputable def «demo».«functions».«double» («var:0» : «arith».«Nat») : «arith».«Nat» :=\n"
        "  («arith».«add» «var:0» «var:0»)"
    ) in text
    assert "@_root_.Nat.rec (fun _ => «arith».«Nat») («arith».«succ» «arith».«zero»)" in text
    assert (
        "(«rec:ih» : «arith».«Nat») => («arith».«mul» «rec:ih» «var:0»)) «var:1»" in text
    )  # pow recurses on x1
    assert "theorem «demo».«functions».«fact».«_def» :" in text
    assert "«demo».«functions».«fact».«_def»)" in text  # used by the proof of fact_two
    lean = shutil.which("lean")
    if lean is None:
        pytest.skip("`lean` not found; the generated text is not compiled")
    target = tmp_path / "functions.lean"
    target.write_text(text, encoding="utf-8")
    checked = subprocess.run([lean, str(target)], capture_output=True, text=True, check=False)
    assert checked.returncode == 0, checked.stdout + checked.stderr


# --- the library arith.function (language-spec §14.10) -----------------------------------


def test_function_library_is_verified_from_arith_alone() -> None:
    from axiomweave.lib.arithmetic.functions import function

    report = function.check()
    assert report.ok, str(report)
    for result in report.results:
        assert result.axioms is not None and result.axioms <= frozenset(ARITH_STATEMENTS)
    names = {r.name for r in report.results}
    assert "arith.function.exists_prime_gt_fact" in names


def test_euclid_with_the_factorial_states_the_same_theorem() -> None:
    from axiomweave.lib.arithmetic.functions import exists_prime_gt_fact
    from axiomweave.lib.arithmetic.prime import exists_prime_gt

    assert exists_prime_gt_fact.statement == exists_prime_gt.statement


def test_mod_library_is_verified_from_arith_alone() -> None:
    from axiomweave.lib.arithmetic.modular import mod_theory

    report = mod_theory.check()
    assert report.ok, str(report)
    for result in report.results:
        assert result.axioms is not None and result.axioms <= frozenset(ARITH_STATEMENTS)


def test_mod_and_div_compute_with_the_defining_equations() -> None:
    from axiomweave.lib.arithmetic.modular import div, mod, mod_theory, mod_unique

    thy = Theory("demo.modcalc", imports=[mod_theory])

    @thy.theorem
    def seven_mod_three() -> Prop:
        return Eq(mod(numeral(7), numeral(3)), numeral(1)) & Eq(
            div(numeral(7), numeral(3)), numeral(2)
        )

    @thy.proof(seven_mod_three)
    def _(ctx: ProofContext) -> None:
        below = ctx.have(lt_(numeral(1), numeral(3)))
        with ctx.focus():
            ctx.decide()
        total = ctx.have(Eq(add(mul(numeral(3), numeral(2)), numeral(1)), numeral(7)))
        with ctx.focus():
            ctx.norm_num()
        unique = ctx.spec(ctx.thm(mod_unique), numeral(3), numeral(2), numeral(1), numeral(7))
        ctx.exact(ctx.mp(ctx.mp(unique, below), total))

    assert thy.check().results[-1].status is Status.VERIFIED


def lt_(a: object, b: object) -> Prop:
    from axiomweave.lib.arithmetic.order import lt

    return lt(a, b)  # type: ignore[arg-type]


def test_gcd_library_is_verified_from_arith_alone() -> None:
    from axiomweave.lib.arithmetic.gcd import gcd_theory

    report = gcd_theory.check()
    assert report.ok, str(report)
    for result in report.results:
        assert result.axioms is not None and result.axioms <= frozenset(ARITH_STATEMENTS)


def test_gcd_computes_by_euclid_steps() -> None:
    from axiomweave.lib.arithmetic.gcd import gcd, gcd_rec, gcd_theory, gcd_zero_right
    from axiomweave.lib.arithmetic.modular import mod_unique

    thy = Theory("demo.gcdcalc", imports=[gcd_theory])

    @thy.theorem
    def gcd_12_18() -> Prop:
        return Eq(gcd(numeral(12), numeral(18)), numeral(6))

    @thy.proof(gcd_12_18)
    def _(ctx: ProofContext) -> None:
        def step(a: int, b: int, q: int, r: int) -> None:
            """gcd(a, b) → gcd(b, r) with a = b·q + r, r < b."""
            nonzero = ctx.have(Ne(numeral(b), zero))
            with ctx.focus():
                ctx.norm_num()
            ctx.rewrite(ctx.mp(ctx.spec(ctx.thm(gcd_rec), numeral(a), numeral(b)), nonzero))
            below = ctx.have(lt_(numeral(r), numeral(b)))
            with ctx.focus():
                ctx.decide()
            total = ctx.have(Eq(add(mul(numeral(b), numeral(q)), numeral(r)), numeral(a)))
            with ctx.focus():
                ctx.norm_num()
            unique = ctx.spec(ctx.thm(mod_unique), numeral(b), numeral(q), numeral(r), numeral(a))
            ctx.rewrite(ctx.and_left(ctx.mp(ctx.mp(unique, below), total)))

        step(12, 18, 0, 12)
        step(18, 12, 1, 6)
        step(12, 6, 2, 0)
        ctx.exact(ctx.spec(ctx.thm(gcd_zero_right), numeral(6)))

    result = thy.check().results[-1]
    assert result.status is Status.VERIFIED, result.diagnostics


def test_congruence_library_is_verified_from_arith_alone() -> None:
    from axiomweave.lib.arithmetic.congruence import congruence

    report = congruence.check()
    assert report.ok, str(report)
    for result in report.results:
        assert result.axioms is not None and result.axioms <= frozenset(ARITH_STATEMENTS)


def test_define_sum_builds_the_recursion() -> None:
    thy = Theory("demo.sums", imports=[arith])
    tri = thy.define_sum("tri", [], lambda i: i)
    scaled = thy.define_sum("scaled", [Nat], lambda m, i: mul(m, i))
    i, m = Var("i", Nat), Var("m", Nat)
    assert tri.statement == Eq(tri(zero), zero) & ForAll(i, Eq(tri(succ(i)), add(tri(i), i)))
    assert scaled.statement == ForAll(m, Eq(scaled(m, zero), zero)) & ForAll(
        [m, i], Eq(scaled(m, succ(i)), add(scaled(m, i), mul(m, i)))
    )
    renamed = thy.define_sum("same", [], lambda rec: rec)  # a summand variable named rec
    r = Var("rec", Nat)
    assert renamed.statement == Eq(renamed(zero), zero) & ForAll(
        r, Eq(renamed(succ(r)), add(renamed(r), r))
    )
    with pytest.raises(DeclarationError, match="must take 1 parameters"):
        thy.define_sum("bad", [], lambda a, b: a)
    assert thy.check().ok


def test_sum_library_is_verified_from_arith_alone() -> None:
    from axiomweave.lib.arithmetic.sums import sum_theory

    report = sum_theory.check()
    assert report.ok, str(report)
    for result in report.results:
        assert result.axioms is not None and result.axioms <= frozenset(ARITH_STATEMENTS)


def test_number_library_is_verified_from_arith_alone() -> None:
    from axiomweave.lib.arithmetic.number import number

    report = number.check()
    assert report.ok, str(report)
    for result in report.results:
        assert result.axioms is not None and result.axioms <= frozenset(ARITH_STATEMENTS)


def test_factor_library_is_verified_from_arith_alone() -> None:
    from axiomweave.lib.arithmetic.factor import factor

    report = factor.check()
    assert report.ok, str(report)
    for result in report.results:
        assert result.axioms is not None and result.axioms <= frozenset(ARITH_STATEMENTS)


def test_fta_library_is_verified_from_arith_alone() -> None:
    from axiomweave.lib.arithmetic.fta import fta

    report = fta.check()
    assert report.ok, str(report)
    for result in report.results:
        assert result.axioms is not None and result.axioms <= frozenset(ARITH_STATEMENTS)
    names = {r.name for r in report.results}
    assert {"arith.fta.factorization", "arith.fta.eq_of_val_eq"} <= names
