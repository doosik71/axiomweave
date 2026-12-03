"""LaTeX rendering of props, terms and goals for notebooks (tooling-spec §5.4).

Display only: the renderer reads props and terms and the notation registry
(`axiomweave.language.notation`), and changes nothing. Registered abbreviations are tried
first, then comparisons of the number sorts, then the number operations and literals, then
registered constants; whatever does not match is written as its structure.
"""

import re
from fractions import Fraction
from typing import Any

from axiomweave.core.expressions import PROP_TYPE, Fun, Prop, Sort, Term, TypeApp
from axiomweave.errors import AxwError

# Precedence, loosest first; a subexpression looser than its position is parenthesized.
# SUP is a term with a superscript or a postfix sign (x^{-1}, n^{m}, n!): it may stand
# anywhere an atom may, except right before another ^ or !.
QUANT, IFF, IMP, OR, AND, NOT, REL, ADD, MUL, NEG, SUP, ATOM = range(12)

_NAT_ZERO, _NAT_SUCC = "arith.zero", "arith.succ"

_GREEK = {
    name: "\\" + name
    for name in [
        "alpha",
        "beta",
        "gamma",
        "delta",
        "zeta",
        "eta",
        "theta",
        "iota",
        "kappa",
        "lambda",
        "mu",
        "nu",
        "xi",
        "pi",
        "rho",
        "sigma",
        "tau",
        "upsilon",
        "phi",
        "chi",
        "psi",
        "omega",
        "Gamma",
        "Delta",
        "Theta",
        "Lambda",
        "Xi",
        "Pi",
        "Sigma",
        "Phi",
        "Psi",
        "Omega",
    ]
}
_GREEK.update({"eps": r"\varepsilon", "epsilon": r"\varepsilon"})
_NAME = re.compile(r"^(.*?)_?(\d+)$")
_PLACEHOLDER = re.compile(r"#(\d)(\((\w+)\))?")
# a template argument between these needs no parentheses
_OPENERS = ("{", "(", "[", ",", r"\lvert", r"\lfloor", r"\lceil", r"\langle")
_CLOSERS = ("}", ")", "]", ",", r"\rvert", r"\rfloor", r"\rceil", r"\rangle")


def name(text: str) -> str:
    """A variable or hypothesis name: x0 → x_{0}, r1_2 → r_{1,2}, eps → ε, other long
    names in italics."""
    base, indices = text, list[str]()
    while (match := _NAME.match(base)) is not None and match.group(1):
        base = match.group(1)
        indices.insert(0, match.group(2))
    digits = ",".join(indices)
    if base in _GREEK:
        head = _GREEK[base]
    elif len(base) == 1 and base.isalpha():
        head = base
    else:
        head = r"\mathit{" + base.replace("_", r"\_") + "}"
    return head + (f"_{{{digits}}}" if digits else "")


def sort(s: Sort) -> str:
    from axiomweave.language.notation import sort_template

    template = sort_template(s)
    if template is not None:
        return template
    if isinstance(s, TypeApp):
        args = r"\,".join(
            f"({sort(a)})" if isinstance(a, Fun | TypeApp) else sort(a) for a in s.args
        )
        return f"{sort(s.datatype)}\\,{args}"
    if isinstance(s, Fun):
        domain = sort(s.domain)
        if isinstance(s.domain, Fun):
            domain = f"({domain})"
        return f"{domain} \\to {sort(s.codomain)}"
    if s == PROP_TYPE:
        return r"\mathrm{Prop}"
    return r"\mathrm{" + s.short.replace("_", r"\_") + "}"


def prop(p: Prop) -> str:
    return _prop(p)[0]


def term(t: Term) -> str:
    return _term(t)[0]


def goal(variables: Any, context: Any, target: Prop) -> str:
    """`x ∈ ℝ, h₁ : x < y ⊢ target`."""
    parts = [_binding(v) for v in variables]
    parts += [f"{name(h)} : {prop(p)}" for h, p in context]
    left = ",\\ ".join(parts)
    return (left + " " if left else "") + r"\vdash " + prop(target)


def _binding(v: Term) -> str:
    from axiomweave.language.notation import sort_template

    joint = r"\in" if sort_template(v.sort) is not None else ":"
    return f"{name(v.name)} {joint} {sort(v.sort)}"


def _wrap(rendered: tuple[str, int], least: int) -> str:
    text, prec = rendered
    return text if prec >= least else f"({text})"


# --- props --------------------------------------------------------------------------------------


def _prop(p: Prop) -> tuple[str, int]:
    folded = _fold_prop(p)
    if folded is not None:
        return folded
    tag = p.tag
    if tag == "false":
        return r"\bot", ATOM
    if tag == "atom":
        return name(p.name), ATOM
    if tag == "term":
        return _term(p.term)
    if tag in ("pvar", "pred"):
        if tag == "pred":
            return _application(p._node[1], p.args, REL)
        return _call(name(p.name), p.args), ATOM
    if tag == "eq":
        left, right = p.sides
        return f"{_wrap(_term(left), ADD)} = {_wrap(_term(right), ADD)}", REL
    if tag in ("forall", "exists"):
        return _quantifier(p)
    if tag == "imp" and p.right.tag == "false":
        if p.left.tag == "false":
            return r"\top", ATOM
        if p.left.tag == "eq":
            left, right = p.left.sides
            return f"{_wrap(_term(left), ADD)} \\ne {_wrap(_term(right), ADD)}", REL
        inner = _prop(p.left)
        # ¬¬P without parentheses; a relation or looser in parentheses: ¬(x < y)
        return r"\neg " + (inner[0] if inner[1] == NOT else _wrap(inner, REL + 1)), NOT
    if tag == "and" and _is_iff(p):
        a, b = p.left.left, p.left.right
        # ↔ binds more loosely than →: P → (Q ↔ R)
        return f"{_wrap(_prop(a), OR)} \\leftrightarrow {_wrap(_prop(b), OR)}", IFF
    prec, symbol = {"and": (AND, r"\land"), "or": (OR, r"\lor"), "imp": (IMP, r"\to")}[tag]
    first = _wrap(_prop(p.left), prec + 1)
    # → is right-associative; a right-nested ∧ or ∨ keeps its parentheses (as Prop.__str__)
    second = _wrap(_prop(p.right), prec if tag == "imp" else prec + 1)
    return f"{first} {symbol} {second}", prec


def _is_iff(p: Prop) -> bool:
    a, b = p.left, p.right
    return (
        a.tag == "imp"
        and b.tag == "imp"
        and a.right.tag != "false"
        and a.left == b.right
        and a.right == b.left
    )


def _quantifier(p: Prop) -> tuple[str, int]:
    tag = p.tag
    symbol = r"\forall" if tag == "forall" else r"\exists"
    groups: list[tuple[Sort, list[str]]] = []
    body = p
    while True:
        var = body.var
        if groups and groups[-1][0] == var.sort:
            groups[-1][1].append(name(var.name))
        else:
            groups.append((var.sort, [name(var.name)]))
        body = body.body
        if body.tag != tag or _fold_prop(body) is not None:
            break
    from axiomweave.language.notation import sort_template

    heads = []
    for s, names in groups:
        joint = r"\in" if sort_template(s) is not None else ":"
        heads.append(f"{symbol} {', '.join(names)} {joint} {sort(s)}")
    return ".\\ ".join(heads) + ".\\ " + _prop(body)[0], QUANT


def _fold_prop(p: Prop) -> tuple[str, int] | None:
    from axiomweave.language.notation import comparison

    found = _abbreviation(p, is_prop=True)
    if found is not None:
        return found
    if p.tag not in ("forall", "exists", "and", "imp", "pred", "eq"):
        return None
    try:
        compared = comparison(p)
    except AxwError:
        compared = None
    if compared is not None:
        _, kind, a, b = compared
        symbol = "<" if kind == "lt" else r"\le"
        return f"{_wrap(_term(a), ADD)} {symbol} {_wrap(_term(b), ADD)}", REL
    return None


def _abbreviation(x: Any, is_prop: bool) -> tuple[str, int] | None:
    from axiomweave.language.notation import abbreviations
    from axiomweave.language.proof import _match_prop, _match_term

    for entry in abbreviations():
        pattern = entry.pattern
        if isinstance(pattern, Prop) != is_prop or pattern._node[0] != x._node[0]:
            continue
        if not is_prop and pattern.sort != x.sort:
            continue
        keys = {v.key for v in entry.variables}
        solution: dict[Any, Term] = {}
        try:
            matcher = _match_prop if is_prop else _match_term
            if not matcher(pattern, x, keys, {}, solution):
                continue
            if any(v.key not in solution for v in entry.variables):
                continue
            arguments = [solution[v.key] for v in entry.variables]
            if entry.builder(*arguments) != x:
                continue
        except AxwError:
            continue
        result = REL if is_prop else _template_level(entry.template)
        return _fill(entry.template, arguments, result), result
    return None


def _template_level(template: str) -> int:
    """SUP for a term template with a superscript or a trailing postfix sign (#1^{-1},
    #1^{#2}, #1!), so that it is parenthesized before another one; ATOM otherwise."""
    return SUP if "^" in template or template.rstrip().endswith("!") else ATOM


def _fill(template: str, arguments: Any, result: int) -> str:
    """Put the arguments into #1, #2, …. An argument is not parenthesized where its place is
    delimited (braces, brackets, parentheses, commas); between spaces it is parenthesized when
    looser than the template's operands (+ for a relation, · for a term); elsewhere (as in
    `#1!` or `#1^{-1}`) unless it is atomic. `#k(x)` applied to a λ-term is β-reduced."""

    def replace(match: re.Match[str]) -> str:
        argument = arguments[int(match.group(1)) - 1]
        applied = match.group(3)
        if applied is not None:
            reduced = _beta(argument, applied)
            if reduced is not None:
                return _wrap(_term(reduced), ATOM)
        rendered = _prop(argument) if isinstance(argument, Prop) else _term(argument)
        suffix = match.group(2) or ""
        before = template[: match.start()]
        after = template[match.end() - len(suffix) :]
        if before.rstrip().endswith(_OPENERS) and after.lstrip().startswith(_CLOSERS):
            return rendered[0] + suffix
        if before[-1:] in ("", " ") and after[:1] in ("", " "):
            return _wrap(rendered, ADD if result == REL else MUL) + suffix
        return _wrap(rendered, ATOM) + suffix

    return _PLACEHOLDER.sub(replace, template)


def _beta(argument: Any, variable: str) -> Term | None:
    """λv. body applied to the variable named `variable`, when that name is free to use."""
    from axiomweave.core.expressions import term_var

    if not isinstance(argument, Term) or argument.tag != "lam":
        return None
    var, body = argument._node[1], argument._node[2]
    if any(key[0] == variable for key in body.free_vars() if key != var.key):
        return None
    reduced: Term = body._replace({var.key: term_var(variable, var.sort)})
    return reduced


# --- terms --------------------------------------------------------------------------------------


def _term(t: Term) -> tuple[str, int]:
    tag = t.tag
    if tag == "var":
        return name(t.name), ATOM
    if tag == "prop":
        return _prop(t._node[1])
    found = _abbreviation(t, is_prop=False)
    if found is not None:
        return found
    number = _number(t)
    if number is not None:
        return number
    if tag == "lam":
        var, body = t._node[1], t._node[2]
        return f"\\lambda {name(var.name)}.\\, {_term(body)[0]}", QUANT
    if tag == "call":
        head = _wrap(_term(t._node[1]), ATOM)
        return _call(head, t._node[2]), ATOM
    return _application(t._node[1], t._node[2], ATOM)


def _call(head: str, args: Any) -> str:
    if not args:
        return head
    return f"{head}({', '.join(_argument(a) for a in args)})"


def _argument(a: Any) -> str:
    return prop(a) if isinstance(a, Prop) else term(a)


def _application(const: Any, args: Any, prec: int) -> tuple[str, int]:
    from axiomweave.language.notation import const_template

    template = const_template(const.name)
    if template is not None:
        level = prec if prec == REL else _template_level(template)
        return _fill(template, args, level), level
    head = r"\operatorname{" + const.short.replace("_", r"\_") + "}"
    return _call(head, args), ATOM


def _number(t: Term) -> tuple[str, int] | None:
    """Literals and + − · of a registered number sort."""
    from axiomweave.language.notation import system_of

    system = system_of(t.sort)
    if system is None:
        return None
    value = _literal_value(t, system)
    if value is not None:
        return _literal(value)
    parts = _parts(t, system)
    if parts is None:
        return None
    kind, args = parts
    if kind == "neg":
        return "-" + _wrap(_term(args[0]), NEG + 1), NEG
    if kind == "succ":
        return f"{_wrap(_term(args[0]), ADD)} + 1", ADD
    left, right = args
    if kind == "mul":
        return f"{_wrap(_term(left), MUL)} \\cdot {_wrap(_term(right), NEG + 1)}", MUL
    negated = _parts(right, system)
    if negated is not None and negated[0] == "neg":
        subtrahend = _term(negated[1][0])  # x - (-y), x - (y + z), but x - y·z
        shown = (
            subtrahend[0] if subtrahend[1] > ADD and subtrahend[1] != NEG else f"({subtrahend[0]})"
        )
        return f"{_wrap(_term(left), ADD)} - {shown}", ADD
    right_value = _literal_value(right, system)
    if right_value is not None and right_value < 0:
        return f"{_wrap(_term(left), ADD)} - {_literal(-right_value)[0]}", ADD
    return f"{_wrap(_term(left), ADD)} + {_wrap(_term(right), ADD + 1)}", ADD


def _parts(t: Term, system: Any) -> tuple[str, tuple[Term, ...]] | None:
    if system.view is not None:
        parts = system.view(t)
        if parts is None or parts[0] == "const":
            return None
        return parts[0], tuple(parts[1])
    node = t._node
    if node[0] != "app":
        return None
    head = node[1].name
    if head == _NAT_SUCC:
        return "succ", tuple(node[2])
    for kind in ("add", "mul"):
        operation = getattr(system, kind)
        if operation is not None and getattr(operation, "name", None) == head:
            return kind, tuple(node[2])
    return None


def _literal_value(t: Term, system: Any) -> Fraction | None:
    """The value of a literal: a constant of the view, or exactly what the notation builds
    for an int (so 2 + 3 stays a sum)."""
    if system.view is not None:
        parts = system.view(t)
        if parts is not None and parts[0] == "const":
            return Fraction(parts[1][0])
    value = _value(t, system)
    if value is None or system.view is None:
        return value  # Nat: succ(…(zero))
    if value.denominator != 1:
        return None  # 1/2 + 1/3 is a sum; only the view's constants are fractions
    if system.literal is None or system.literal(int(value)) != t:
        return None
    return value


def _value(t: Term, system: Any) -> Fraction | None:
    """The value of a closed numeral built from the literals and + − · of its sort."""
    if t.free_vars():
        return None
    node = t._node
    if system.view is None:  # Nat: succ(…(zero))
        count = 0
        while node[0] == "app" and node[1].name == _NAT_SUCC:
            count += 1
            node = node[2][0]._node
        return Fraction(count) if node[0] == "app" and node[1].name == _NAT_ZERO else None
    parts = system.view(t)
    if parts is None:
        return None
    kind, args = parts
    if kind == "const":
        return Fraction(args[0])
    values = [_value(a, system) for a in args]
    if any(v is None for v in values):
        return None
    if kind == "add":
        return values[0] + values[1]  # type: ignore[operator]
    if kind == "mul":
        return values[0] * values[1]  # type: ignore[operator]
    return -values[0]  # type: ignore[operator]


def _literal(value: Fraction) -> tuple[str, int]:
    magnitude = abs(value)
    text = (
        str(magnitude.numerator)
        if magnitude.denominator == 1
        else f"\\frac{{{magnitude.numerator}}}{{{magnitude.denominator}}}"
    )
    return ("-" + text, NEG) if value < 0 else (text, ATOM)
