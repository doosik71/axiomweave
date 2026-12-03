"""LaTeX display of props and terms (tooling-spec §5.2–§5.4)."""

import pytest

from axiomweave import Eq, Exists, ForAll, Iff, Implies, Prop, Var
from axiomweave.core.expressions import Fun, Lam
from axiomweave.display import formula, latex
from axiomweave.language.latex import name
from axiomweave.language.notation import typeset
from axiomweave.lib.arithmetic import congruence as CG
from axiomweave.lib.arithmetic import divisibility as DV
from axiomweave.lib.arithmetic import functions as FN
from axiomweave.lib.arithmetic import peano as PE
from axiomweave.lib.numbers import analysis as AN
from axiomweave.lib.numbers import real as RE
from axiomweave.lib.numbers.integer import Int
from axiomweave.lib.numbers.rational import Rat
from axiomweave.lib.numbers.real import Real

x, y = Var("x", Real), Var("y", Real)
m, n = Var("m", PE.Nat), Var("n", PE.Nat)
q = Var("q", Rat)
P, Q, R = Prop.symbol("P"), Prop.symbol("Q"), Prop.symbol("R")


@pytest.mark.parametrize(
    ("value", "expected"),
    [
        # connectives and precedence
        (Implies(P, Q, R), r"P \to Q \to R"),
        (Implies(Implies(P, Q), R), r"(P \to Q) \to R"),
        ((P & Q) | R, r"P \land Q \lor R"),
        (P & (Q & R), r"P \land (Q \land R)"),
        (~P, r"\neg P"),
        (Iff(P, Q), r"P \leftrightarrow Q"),
        # quantifiers are grouped by sort
        (
            ForAll([x, y, n], Eq(x, y)),
            r"\forall x, y \in \mathbb{R}.\ \forall n \in \mathbb{N}.\ x = y",
        ),
        (Exists(x, x < y), r"\exists x \in \mathbb{R}.\ x < y"),
        # comparisons are folded, not shown as their definitions
        (x <= y, r"x \le y"),
        (~(x < y), r"\neg (x < y)"),
        (~Eq(x, y), r"x \ne y"),
        (m < n + 1, r"m < n + 1"),
        # number operations and literals
        (Eq(x - y * (-x), x + (-3)), r"x - y \cdot (-x) = x - 3"),
        (Eq(Real(2) + Real(3), Real(5)), r"2 + 3 = 5"),
        (Eq((x + y) * (x + y), x * x), r"(x + y) \cdot (x + y) = x \cdot x"),
        (Eq(q * Rat(1), q), r"q \cdot 1 = q"),
        (Eq(Int(3) + Int(-2), Int(1)), r"3 - 2 = 1"),
        (Eq(PE.succ(n), PE.numeral(4)), r"n + 1 = 4"),
        # registered constants and abbreviations
        (Eq(AN.abs_(x - y), RE.div(x, y)), r"\lvert x - y \rvert = x \cdot y^{-1}"),
        (Eq(RE.sqrt(x), RE.inv(x + 1)), r"\sqrt{x} = (x + 1)^{-1}"),
        (DV.dvd(m, n + 2), r"m \mid n + 2"),
        (CG.cong(m, n, PE.numeral(3)), r"m \equiv n \pmod{3}"),
        (Eq(FN.fact(n + 1), FN.power(m, n)), r"(n + 1)! = m^{n}"),
    ],
)
def test_latex(value: object, expected: str) -> None:
    assert latex(value) == expected


def test_abbreviations_are_folded_and_lambdas_applied() -> None:
    s = Var("s", Fun(PE.Nat, Real))
    k = Var("k", PE.Nat)
    sequence = Lam(k, s(k) + s(k))
    assert latex(AN.tends(s, x)) == r"\lim_{n \to \infty} s(n) = x"
    assert latex(AN.tends(sequence, x + y)) == r"\lim_{n \to \infty} (s(n) + s(n)) = x + y"


def test_names() -> None:
    assert [name(t) for t in ("x", "x0", "h12", "r1_2", "eps", "delta", "abc")] == [
        "x",
        "x_{0}",
        "h_{12}",
        "r_{1,2}",
        r"\varepsilon",
        r"\delta",
        r"\mathit{abc}",
    ]


def test_sorts_and_unregistered_constants() -> None:
    assert latex(Fun(PE.Nat, Real)) == r"\mathbb{N} \to \mathbb{R}"
    from axiomweave import Theory

    thy = Theory("demo.latex.unregistered")
    S = thy.sort("Shape")
    f = thy.const("f_x", [S], S)
    a = Var("a", S)
    assert (
        latex(ForAll(a, Eq(f(a), a))) == r"\forall a : \mathrm{Shape}.\ \operatorname{f\_x}(a) = a"
    )
    typeset(S, r"\mathcal{S}")
    typeset(f, r"\hat{#1}")
    assert latex(ForAll(a, Eq(f(a), a))) == r"\forall a \in \mathcal{S}.\ \hat{a} = a"


def test_notebook_reprs() -> None:
    assert (x < y)._repr_latex_() == "$x < y$"
    assert (x + 1)._repr_latex_() == "$x + 1$"
    assert formula(x <= y)._repr_markdown_() == r"$$x \le y$$"
    with pytest.raises(TypeError):
        latex(3)
    with pytest.raises(TypeError):
        formula("x")


@pytest.mark.parametrize(
    ("value", "expected"),
    [
        # evaluation §5.3, step 6
        (x - (-y), r"x - (-y)"),
        (x - y * x, r"x - y \cdot x"),
        (x - (y + x), r"x - (y + x)"),
        (RE.inv(RE.inv(x)), r"(x^{-1})^{-1}"),
        (FN.power(FN.power(n, m), PE.numeral(2)), r"(n^{m})^{2}"),
        (FN.fact(FN.fact(n)), r"(n!)!"),
        (Rat(1, 2) + Rat(1, 3), r"\frac{1}{2} + \frac{1}{3}"),  # not folded to 5/6
        (~~P, r"\neg \neg P"),
        (Implies(P, Iff(Q, R)), r"P \to (Q \leftrightarrow R)"),
        (Iff(Implies(P, Q), R), r"(P \to Q) \leftrightarrow R"),
    ],
)
def test_parentheses_and_literals(value: object, expected: str) -> None:
    assert latex(value) == expected


def test_typeset_rejects_placeholders_without_an_argument() -> None:
    from axiomweave import Theory
    from axiomweave.errors import AxwTypeError

    thy = Theory("demo.latex.placeholders")
    S = thy.sort("S")
    g = thy.const("g", [S], S)
    for template in (r"#0", r"#2 + #1"):  # #0, and #2 for a one-argument constant
        with pytest.raises(AxwTypeError):
            typeset(g, template)
    with pytest.raises(AxwTypeError):
        typeset(S, r"#1")  # a sort takes no argument
