# AxiomWeave 튜토리얼

이 문서는 AxiomWeave로 처음 증명을 작성하는 사람을 위한 안내서이다. Python을 쓸 줄 알고 명제 논리의 기초(함의, 논리곱, 논리합)를 안다고 가정한다. 끝까지 따라 하면 다음을 할 수 있다.

- 정리를 선언하고 전술로 증명하여 커널로 검증한다.
- 검증 보고서와 오류 진단을 읽는다.
- 일차 논리, 등식, 자연수의 정리를 증명하고 표준 라이브러리를 쓴다.
- 자동화(`auto`, `search`, `prove`)에 증명을 맡긴다.
- 인증서를 저장하여 증명 코드 없이 다시 검증하고, Lean 4로 교차 검증한다.

규범적인 정의는 [language-spec.md](language-spec.md)(DSL과 전술), [ai-spec.md](ai-spec.md)(자동화), [tooling-spec.md](tooling-spec.md)(명령행과 도구)에 있다. 이 문서의 모든 예제는 v0.2 기준으로 실행하여 출력을 확인하였다.

> **노트북 튜토리얼:** 수 체계(정수·유리수·실수), 해석학, 수 표기와 산술 자동화, 증명 과정의 수식 표시까지 다루는 노트북 17편과 주제별 예제(대수, 해석학, 기하, 정수론, 집합론, 위상, 복소해석)가 [docs/tutorial/](tutorial/)에 있다. 이 문서는 v0.2까지의 기능을 다루며, 그 뒤의 기능은 노트북을 따른다.

## 1. 준비

저장소를 받고 의존성을 설치한다. Python 의존성은 `uv`로 관리한다 (`pip`는 쓰지 않는다).

```bash
git clone <repository-url> axiomweave && cd axiomweave
uv sync
uv run axw check examples/logic/implication.py
```

마지막 명령이 `VERIFIED`로 끝나면 준비가 된 것이다. `ring` 전술은 SymPy를, 반례 탐색은 Z3를 쓰며 둘 다 `uv sync`로 설치된다. Lean 교차 검증(9장)에는 별도로 설치한 Lean 4가 필요하다.

## 2. 첫 정리

$P \to ((P \to Q) \to Q)$를 증명해 보자. 다음을 `first.py`로 저장한다.

```python
from axiomweave import Prop, Theory

P, Q = Prop.symbol("P"), Prop.symbol("Q")
thy = Theory("tutorial.first")


@thy.theorem
def modus_ponens() -> Prop:
    return P >> ((P >> Q) >> Q)


@thy.proof(modus_ponens)
def _(ctx):
    hp = ctx.intro()   # hp : P
    hpq = ctx.intro()  # hpq : P → Q
    ctx.exact(ctx.mp(hpq, hp))
```

```bash
uv run axw check first.py
```

```text
theory tutorial.first: ok
  VERIFIED  tutorial.first.modus_ponens
```

구성 요소는 다음과 같다.

| 요소                       | 의미                                                                                    |
| -------------------------- | --------------------------------------------------------------------------------------- |
| `Prop.symbol("P")`         | 명제 원자. 참·거짓 값이 아니라 기호이다.                                                |
| `Theory("tutorial.first")` | 선언을 담는 이름공간. 정리의 정규 이름은 `tutorial.first.modus_ponens`가 된다.          |
| `@thy.theorem`             | 함수가 돌려주는 명제를 정리로 선언한다. 함수 이름이 정리 이름이다.                      |
| `@thy.proof(...)`          | 증명 함수를 등록한다. 인자 `ctx`는 증명 문맥(목표와 가정)이다.                          |
| `ctx.intro()`              | 목표 $A \to B$에서 $A$를 가정으로 들이고 목표를 $B$로 바꾼다. 가정을 `Fact`로 돌려준다. |
| `ctx.mp(f, g)`             | 전건 긍정: `f : A → B`와 `g : A`에서 `B`를 만든다.                                      |
| `ctx.exact(f)`             | `f`가 현재 목표를 증명하면 목표를 닫는다.                                               |

**신뢰 모델.** 증명 함수는 증명 객체를 만들 뿐이다. `axw check`(또는 `thy.check()`)는 그 객체를 작은 검증 커널에 넘기며, 커널이 수락할 때만 `VERIFIED`가 된다. 전술이나 자동화에 결함이 있어도 틀린 정리가 검증되지는 않는다.

연산자는 `>>`(함의), `&`(논리곱), `|`(논리합), `~`(부정)이다. Python의 `>>`는 왼쪽부터 묶으므로 `P >> Q >> R`은 $(P \to Q) \to R$이다. 오른쪽으로 묶으려면 괄호를 쓰거나 `Implies(P, Q, R)`($P \to (Q \to R)$)를 쓴다.

## 3. 증명 상태와 오류 읽기

### 3.1. 증명 상태 출력

증명 도중 `print(ctx)`로 현재 목표를 볼 수 있다. 위 증명에서 두 번째 `intro` 뒤에 넣으면 다음이 출력된다.

```text
goal 1/1
  h1 : P
  h2 : P → Q
  ⊢ Q
```

`h1`, `h2`는 자동으로 붙은 가정 이름이고 `⊢` 뒤가 증명할 목표이다. Python 변수 `hp`, `hpq`는 이 가정들을 가리키는 `Fact`이다.

### 3.2. 실패한 증명

검증은 예외를 던지지 않고 정리별 상태를 보고한다. 다음 두 증명은 각각 다른 방식으로 실패한다.

```python
thy = Theory("tutorial.broken")


@thy.theorem
def and_swap() -> Prop:
    return (P & Q) >> (Q & P)


@thy.proof(and_swap)
def _(ctx):
    h = ctx.intro()
    ctx.split()
    with ctx.focus():
        ctx.exact(ctx.and_right(h))
    # 두 번째 목표(P)를 닫지 않았다


@thy.theorem
def wrong() -> Prop:
    return P >> Q


@thy.proof(wrong)
def _(ctx):
    hp = ctx.intro()
    ctx.exact(hp)  # 목표는 Q인데 P를 준다
```

```text
theory tutorial.broken: FAILED
  UNPROVEN  tutorial.broken.and_swap
    [elaboration]: proof ended with open goals
    goal 1/1
      h1 : P ∧ Q
      ⊢ P
  REJECTED  tutorial.broken.wrong
    [elaboration] broken.py:29: TacticError: exact: fact proves P, goal is Q
    goal 1/1
      h1 : P
      ⊢ Q
```

| 상태       | 뜻                                                                                                                                                       |
| ---------- | -------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `VERIFIED` | 커널이 증명을 수락하였다.                                                                                                                                |
| `UNPROVEN` | 증명이 없거나, 증명 함수가 끝났는데 닫히지 않은 목표가 남았다. 남은 목표가 표시된다.                                                                     |
| `REJECTED` | 전술이 실패하였거나(파일과 줄 번호, 그 시점의 목표가 표시된다. 위 출력은 경로를 줄였다) 커널이 거부하였다. 이 정리를 쓰는 뒤의 정리도 `REJECTED`가 된다. |

Python 코드에서는 `report = thy.check()`로 보고서를 받아 `report.ok`(모두 검증되었는지)와 `report.results`(정리별 상태, 진단, 의존 공리)를 쓴다.

## 4. 기본 전술

### 4.1. 목표를 나누는 전술

| 목표        | 전술                            | 결과                   |
| ----------- | ------------------------------- | ---------------------- |
| $A \to B$   | `h = ctx.intro()`               | 가정 `h : A`, 목표 $B$ |
| $A \land B$ | `ctx.split()`                   | 목표 둘: $A$, $B$      |
| $A \lor B$  | `ctx.left()` / `ctx.right()`    | 목표 $A$ / $B$         |
| 무엇이든    | `ctx.exfalso()`                 | 목표 $\bot$            |
| 무엇이든    | `ctx.apply(f)` (`f : A → 목표`) | 목표 $A$               |

목표가 여럿이면 `with ctx.focus():` 블록마다 첫 목표 하나를 다룬다. 블록이 끝날 때 그 목표가 닫혀 있어야 한다.

### 4.2. 가정에서 사실을 만드는 연산

| 연산                                  | 입력                 | 결과                                                                       |
| ------------------------------------- | -------------------- | -------------------------------------------------------------------------- |
| `ctx.mp(f, g)`                        | `f : A → B`, `g : A` | `B`                                                                        |
| `ctx.and_left(f)`, `ctx.and_right(f)` | `f : A ∧ B`          | `A`, `B`                                                                   |
| `ctx.and_intro(f, g)`                 | `f : A`, `g : B`     | `A ∧ B`                                                                    |
| `hp, hq = ctx.cases(f)`               | `f : A ∨ B`          | 현재 목표를 두 경우로 나누고, 각 경우의 가정 `hp : A`, `hq : B`를 돌려준다 |

`cases`를 쓰는 예 (논리합 교환):

```python
@thy.theorem
def or_swap() -> Prop:
    return (P | Q) >> (Q | P)


@thy.proof(or_swap)
def _(ctx):
    h = ctx.intro()
    hp, hq = ctx.cases(h)  # 두 목표: hp : P 인 경우, hq : Q 인 경우
    with ctx.focus():
        ctx.right()
        ctx.exact(hp)
    with ctx.focus():
        ctx.left()
        ctx.exact(hq)
```

`hp`는 첫 번째 경우에서만, `hq`는 두 번째 경우에서만 쓸 수 있다. 다른 경우에서 쓰면 `ScopeError`가 난다.

## 5. 정리 재사용과 고전 논리

앞서 증명한 정리나 가져온 Theory의 정리는 `ctx.thm(정리)`로 `Fact`가 된다. `Theory(..., imports=[...])`로 다른 Theory를 가져온다.

기본 논리는 **직관주의** 논리이다. 배중률 $P \lor \lnot P$는 표준 Theory `classical`의 공리 `em`으로 제공되며, 쓰면 보고서에 표시된다.

```python
from axiomweave.lib.logic.classical import classical, em

thy = Theory("tutorial.logic", imports=[classical])


@thy.theorem
def double_negation() -> Prop:
    return ~~P >> P


@thy.proof(double_negation)
def _(ctx):
    h = ctx.intro()                   # h : (P → ⊥) → ⊥
    hp, hnp = ctx.cases(ctx.thm(em))  # 배중률 P ∨ ¬P
    with ctx.focus():
        ctx.exact(hp)
    with ctx.focus():
        ctx.exfalso()
        ctx.exact(ctx.mp(h, hnp))
```

```text
  VERIFIED  tutorial.logic.double_negation  [axioms: classical.em]
```

`[axioms: ...]`는 그 정리가 의존하는 공리이다. 보고서에는 가져온 Theory의 정리(여기서는 `classical.dne`, `classical.peirce`)도 함께 나온다. $\lnot P$는 $P \to \bot$의 축약이므로 `ctx.mp(h, hnp)`처럼 함의로 다룬다.

## 6. 일차 논리와 등식

### 6.1. 종, 상수, 양화사

대상의 종류(sort)와 함수·술어 기호는 Theory에 선언한다.

```python
from axiomweave import Eq, Exists, ForAll, Var

U = thy.sort("U")                   # 종
a = thy.const("a", [], U)           # 상수 a : U
f = thy.const("f", [U], U)          # 함수 f : U → U
Even = thy.const("Even", [U], Prop) # 술어 Even : U → Prop
x, y = Var("x", U), Var("y", U)


@thy.theorem
def exists_even() -> Prop:
    return ForAll(x, Even(x)) >> Exists(y, Even(f(y)))


@thy.proof(exists_even)
def _(ctx):
    h = ctx.intro()          # h : ∀x:U. Even(x)
    ctx.exists(a)            # 증인 a: 목표가 Even(f(a))가 된다
    ctx.exact(ctx.spec(h, f(a)))
```

| 전술·연산                | 의미                                                              |
| ------------------------ | ----------------------------------------------------------------- |
| `x0 = ctx.intro()`       | 목표 $\forall x.\, A$에서 새 변수 `x0`을 들인다 (목표 $A[x_0/x]$) |
| `ctx.spec(f, t)`         | `f : ∀x. A`를 항 `t`로 인스턴스화하여 $A[t/x]$                    |
| `ctx.exists(t)`          | 목표 $\exists x.\, A$를 증인 `t`로 바꿔 목표 $A[t/x]$             |
| `y0, hy = ctx.obtain(f)` | `f : ∃x. A`를 열어 새 변수 `y0`과 가정 `hy : A[y0/x]`             |

### 6.2. 등식

`Eq(s, t)`는 등식, `Ne(s, t)`는 $\lnot(s = t)$이다.

```python
@thy.theorem
def even_congr() -> Prop:
    return ForAll([x, y], Eq(x, y) >> (Even(f(x)) >> Even(f(y))))


@thy.proof(even_congr)
def _(ctx):
    ctx.intro()
    ctx.intro()
    h = ctx.intro()                # h : x = y
    he = ctx.intro()               # he : Even(f(x))
    ctx.rewrite(h, reverse=True)   # 목표의 y를 x로: Even(f(x))
    ctx.exact(he)
```

| 전술·연산                        | 의미                                                                     |
| -------------------------------- | ------------------------------------------------------------------------ |
| `ctx.rewrite(h)`                 | `h : s = t`로 목표의 `s`를 `t`로 바꾼다 (`reverse=True`이면 `t`를 `s`로) |
| `ctx.rfl()`                      | 목표 $t = t$를 닫는다                                                    |
| `ctx.symm(h)`, `ctx.trans(h, k)` | $t = s$, $s = u$ (`h : s = t`, `k : t = u`)                              |
| `ctx.congr(h, (z, ctx_term))`    | `h : s = t`에서 `ctx_term[s/z] = ctx_term[t/z]`                          |

## 7. 자연수

표준 Theory `arith`는 자연수의 종 `Nat`, 상수 `zero`, `succ`, `add`, `mul`과 페아노 공리, 귀납 공리 스키마를 제공한다. `numeral(3)`은 `succ(succ(succ(zero)))`를 만든다.

### 7.1. 귀납

`ctx.induction()`은 목표 $\forall n.\, A(n)$을 기저 $A(0)$와 단계 $\forall n.\, A(n) \to A(S(n))$로 나눈다.

```python
from axiomweave.lib.arithmetic.peano import Nat, add, add_succ, add_zero, zero

n = Var("n", Nat)


@thy.theorem
def zero_plus() -> Prop:
    return ForAll(n, Eq(add(zero, n), n))


@thy.proof(zero_plus)
def _(ctx):
    ctx.induction()
    with ctx.focus():                                       # 0 + 0 = 0
        ctx.exact(ctx.spec(ctx.thm(add_zero), zero))
    with ctx.focus():                                       # 0 + n = n → 0 + S(n) = S(n)
        x = ctx.intro()
        ih = ctx.intro()
        ctx.rewrite(ctx.spec(ctx.thm(add_succ), zero, x))   # 목표: S(0 + x) = S(x)
        ctx.rewrite(ih)                                     # 목표: S(x) = S(x)
        ctx.rfl()
```

이 정리의 의존 공리는 `arith.add_succ`, `arith.add_zero`, `arith.induction`이다.

### 7.2. 다항식 항등식: `ring`

자연수 다항식 항등식은 `ctx.ring()`이 증명한다. SymPy로 항등식인지 확인한 뒤, 커널이 검사할 수 있는 등식 증명을 만든다.

```python
from axiomweave.lib.arithmetic.peano import mul, numeral

one, two = numeral(1), numeral(2)


@thy.theorem
def square_expand() -> Prop:
    n1 = add(n, one)
    return ForAll(n, Eq(mul(n1, n1), add(add(mul(n, n), mul(two, n)), one)))


@thy.proof(square_expand)
def _(ctx):
    ctx.intro()
    ctx.ring()  # (n + 1)² = n² + 2n + 1
```

### 7.3. 표준 라이브러리

| Theory               | 모듈                          | 내용                                                           |
| -------------------- | ----------------------------- | -------------------------------------------------------------- |
| `arith`              | `lib.arithmetic.peano`        | 덧셈·곱셈의 교환·결합·분배 법칙 등                             |
| `arith.order`        | `lib.arithmetic.order`        | `le(m, n)`, `lt(m, n)`과 순서 정리 25개                        |
| `arith.divisibility` | `lib.arithmetic.divisibility` | `dvd(m, n)`, 곱셈 소거, 나눗셈 정리                            |
| `arith.prime`        | `lib.arithmetic.prime`        | 강한 귀납, `is_gcd`, `prime`, 유클리드 보조정리, 소수의 무한성 |

`le`, `dvd`, `prime` 같은 표기는 새 기호가 아니라 원시 명제의 **축약**이다. 예를 들어 `le(m, n)`은 $\exists k.\, m + k = n$을 만든다. 그래서 라이브러리는 새 공리 없이 `arith` 공리만으로 증명되어 있다. 축약을 증명할 때는 원시 명제를 다루듯 하면 된다.

```python
from axiomweave.lib.arithmetic.order import le, le_trans, order
from axiomweave.lib.arithmetic.peano import succ

thy = Theory("tutorial.nat", imports=[order])


@thy.theorem
def le_two_steps() -> Prop:
    return ForAll(n, le(n, succ(succ(n))))


@thy.proof(le_two_steps)
def _(ctx):
    n0 = ctx.intro()
    first = ctx.have(le(n0, succ(n0)))   # 보조 목표를 먼저 증명한다
    with ctx.focus():
        ctx.exists(one)                  # le는 ∃k. n + k = S(n)
        ctx.ring()
    second = ctx.have(le(succ(n0), succ(succ(n0))))
    with ctx.focus():
        ctx.exists(one)
        ctx.ring()
    law = ctx.spec(ctx.thm(le_trans), n0, succ(n0), succ(succ(n0)))
    ctx.exact(ctx.mp(ctx.mp(law, first), second))
```

`ctx.have(A)`는 목표 $A$를 먼저 증명하게 하고, 그 뒤 남은 목표에서 `A`를 가정으로 쓰게 한다.

## 8. 자동화

자동화는 증명 객체를 만들어 줄 뿐이며, 결과는 다른 증명과 똑같이 커널이 검사한다.

| 전술           | 하는 일                                                                                                           |
| -------------- | ----------------------------------------------------------------------------------------------------------------- |
| `ctx.auto()`   | 명제 논리의 결정 절차와 일차 규칙(인스턴스화, 등식 폐포)으로 목표를 닫는다. `using=[...]`로 쓸 사실을 줄 수 있다. |
| `ctx.search()` | 목표에 맞는 정리 후보를 찾는다. 증명 상태는 바꾸지 않는다.                                                        |
| `ctx.prove()`  | `intro`, 귀납, 증인, 분할, 보조 정리 선택, 전방 추론을 조합한 계획을 찾아 실행하고, 찾은 계획을 돌려준다.         |

다음은 `arith`를 가져온 Theory에서의 증명이다 (정리 선언은 주석의 명제로 줄였다).

```python
@thy.proof(curry)          # ((P ∧ Q) → R) → (P → (Q → R))
def _(ctx):
    ctx.auto()


@thy.proof(succ_cancel)    # ∀m n. S(m) = S(n) → m = n
def _(ctx):
    ctx.intro()
    ctx.intro()
    r = ctx.search()[0]
    print(r)               # arith.succ_inj : ctx.spec(ctx.thm(succ_inj), m, n)
    ctx.exact(r.fact) if not r.premises else ctx.apply(r.fact)


@thy.proof(n_ne_succ)      # ∀n. n ≠ S(n)
def _(ctx):
    plan = ctx.prove()
    print(plan)
```

```text
induction@0(auto(using=[arith.succ_ne_zero, arith.succ_inj]); auto(using=[arith.succ_inj]))
```

출력된 계획은 "첫 번째 변수에 대해 귀납하고, 기저는 `succ_ne_zero`와 `succ_inj`로, 단계는 `succ_inj`로 `auto`"라는 뜻이다. 찾은 계획을 보고 직접 쓴 증명으로 옮기면 검사가 빨라진다.

- 자동화가 실패하면 `TacticError`가 나며 증명 상태는 바뀌지 않는다. 그때는 직접 몇 단계를 진행한 뒤 다시 부르거나, `ctx.prove(lemmas=[...])`로 쓸 정리를 알려 준다.
- `ctx.counterexample()`은 Z3로 현재 목표의 반례를 찾는다. 거짓 목표를 증명하느라 시간을 쓰기 전에 확인하는 데 쓴다.
- 자동화의 능력은 벤치마크로 측정한다: `uv run axw bench --solver portfolio` (결과는 [ai-spec.md §5](ai-spec.md#5-벤치마크)).

## 9. 인증서와 독립 검증

`thy.check()` 뒤에 `thy.export(path)`를 부르면 증명 객체를 담은 인증서(`.axwp`)가 저장된다. 인증서는 증명 코드(Python) 없이 커널만으로 다시 검증할 수 있다.

```python
report = thy.check()
thy.export("first.axwp")
```

```bash
uv run axw verify first.axwp
```

```text
VERIFIED  tutorial.first.modus_ponens
ok
```

Lean 4가 설치되어 있으면 인증서를 Lean 파일로 옮겨 Lean으로도 검사할 수 있다.

```bash
uv run axw export-lean first.axwp -o first.lean --check
```

```lean
theorem «tutorial».«first».«modus_ponens» («P» : Prop) («Q» : Prop) :
    («P» → ((«P» → «Q») → «Q»)) :=
  (fun («h_h1» : «P») => (fun («h_h2» : («P» → «Q»)) => («h_h2» «h_h1»)))
```

## 10. 다음 단계

- **예제**: [examples/logic/](../examples/logic/)(명제·일차 논리, 등식, 종 매개변수), [examples/arithmetic/](../examples/arithmetic/)(순서, 나누어떨어짐, 소수), [examples/notebooks/tour.ipynb](../examples/notebooks/tour.ipynb)(Jupyter에서의 표시).
- **명령행**: `uv run axw --help`. 정리 찾기(`axw search`), 의존 그래프(`axw graph`), 편집기 연동용 JSON(`axw check --json`)과 언어 서버(`axw lsp`)는 [tooling-spec.md](tooling-spec.md)에 있다.
- **명세**: 전술 전체는 [language-spec.md §6](language-spec.md#6-증명-문맥)과 §12–§15, 표준 라이브러리 목록은 §10과 §14, 다형 정리(종 매개변수)는 §15에 있다.
