# AxiomWeave 언어 명세 (Language Specification)

> **문서 상태:** 초안(Draft) · 단편 L0, L1, L2, L2S와 단계 L3 · 대상 버전 v0.1 (L1: [§12](#12-단편-l1-dsl), L2: [§13](#13-단편-l2-dsl), L3: [§14](#14-단계-l3-dsl-자연수), L2S: [§15](#15-단편-l2s-dsl-종-매개변수), L2D: [§17](#17-단편-l2d-dsl-정의), L4: [§18](#18-단편-l4-dsl-고차-논리), L4T: [§19](#19-단편-l4t-dsl))  
> 상위 문서: [specification.md](specification.md), 논리 규칙: [logic-spec.md](logic-spec.md). 이 문서는 v0.1 Python 임베디드 DSL의 표면 문법, 선언과 증명 작성 방식, 커널 입력으로의 변환(Elaboration)을 정의한다. 규범적 표현은 [specification.md §1.1](specification.md#11-규범적-표현)을 따른다.

## 1. 범위

| 포함                                              | 제외                                                            |
| ------------------------------------------------- | --------------------------------------------------------------- |
| L0 명제의 Python 표현 (`Prop`, 연산자, 생성 함수) | `ForAll`, `Exists`, `Real`, `Symbol` 등 L1 이후 구성 요소       |
| `Theory` 객체를 통한 공리·정리·증명 선언          | 독립 `.axw` 문법과 파서                                         |
| 증명 문맥(`ctx`)의 목표 전술과 전방 추론 연산     | `rewrite`, `unfold`, `induction`, `ring`, `linarith`, `auto` 등 |
| Elaboration 규칙과 검증 상태 전이                 | 증명 객체·인증서의 인코딩 (`kernel-spec.md`)                    |
| 진단 메시지와 예외 분류                           | 외부 백엔드, AxiomAI, Jupyter·IDE 연계                          |

README §4와 `proposal.md` §5의 예제 중 이 문서와 다른 부분은 설계 방향을 보여주는 비규범적 예시이다. v0.1 동작은 이 문서를 따른다.

## 2. 설계 결정 요약

| 항목           | 결정                                                                                        |
| -------------- | ------------------------------------------------------------------------------------------- |
| 신뢰 수준      | DSL 전체는 비신뢰 계층이다. DSL이 무엇을 하든 최종 판정은 커널이 한다.                      |
| 환경 노출      | 명시적 `Theory` 객체를 사용한다. 전역 정리 레지스트리를 두지 않는다.                        |
| 증명 작성 방식 | 혼합형. 목표 기반 전술과, 사실(`Fact`)을 조합하는 전방 추론 연산을 함께 제공한다.           |
| 검증 시점      | 데코레이터는 등록만 한다. `Theory.check()` 또는 `axw check` 호출 시 선언 순서대로 검증한다. |
| 함의 연산자    | `>>`를 유지하되 괄호 사용을 규정하고, 우결합 가변 인자 `Implies(A, B, C, …)`를 제공한다.    |
| 축약 표기      | `Not`, `Truth`, `Iff`, `~`는 생성 시점에 원시 연산자로 전개된 `Prop`을 반환한다.            |
| 명제의 `==`    | 구조적 동일성(bool)이다. 수학적 등식은 L2의 `Eq()`로만 표현한다.                            |

## 3. 신뢰 경계

- DSL, Elaborator, 전술은 [specification.md §5.4](specification.md#54-신뢰-기반)의 비신뢰 구성 요소이다.
- DSL의 검사(타입 오류, 목표 불일치, 가정 범위 오류 등)는 사용성을 위한 조기 진단이며, 커널 검사를 대체해서는 안 된다.
- 정리의 상태를 `VERIFIED`로 바꿀 수 있는 것은 커널의 수락 결과뿐이어야 한다. Elaborator의 성공만으로 `VERIFIED`가 되어서는 안 된다.
- 정리 선언 함수와 증명 함수는 일반 Python 코드로 실행된다. `axw check`로 파일을 검사하는 것은 그 파일의 코드를 실행하는 것이므로, 신뢰할 수 없는 파일은 인증서(`.axwp`)로만 받아 `axw verify`로 검증하는 것을 권장한다.

## 4. 명제

### 4.1. `Prop` 객체

`Prop`은 L0 명제([logic-spec.md §3.4](logic-spec.md#34-항))를 나타내는 Python 클래스이다.

- `Prop` 객체는 불변이어야 하며 해시 가능해야 한다.
- `Prop` 객체의 구조는 원자, `Falsehood`, 또는 원시 연산자(`and`, `or`, `imp`)를 두 `Prop`에 적용한 트리뿐이어야 한다.
- `Prop` 객체는 축약 표기 노드를 포함해서는 안 된다 ([4.4](#44-축약-표기)).

### 4.2. 원자와 상수

| API                 | 의미                      |
| ------------------- | ------------------------- |
| `Prop.symbol(name)` | 이름이 `name`인 명제 원자 |
| `Falsehood`         | 거짓 명제 $\bot$          |

```python
from axiomweave import Prop

P, Q, R = (Prop.symbol(name) for name in ("P", "Q", "R"))
```

- 원자는 이름으로 식별된다. 같은 이름으로 만든 원자는 어느 모듈에서 만들었든 같은 원자이다 (`Prop.symbol("P") == Prop.symbol("P")`).
- 원자 이름은 Python 식별자 형식(`[A-Za-z_][A-Za-z0-9_]*`)이어야 하며, 예약어 `and`, `or`, `imp`, `false`일 수 없다. 이 규칙은 [kernel-spec.md §3](kernel-spec.md#3-이름-구문)의 이름 구문과 같다.
- 잘못된 이름은 생성 시점에 `AxwTypeError`를 일으켜야 한다.

### 4.3. 생성 함수와 연산자

| 논리                     | 생성 함수            | 연산자   | 결과 구조                                                        |
| ------------------------ | -------------------- | -------- | ---------------------------------------------------------------- |
| $A \land B$              | `And(A, B)`          | `A & B`  | $\mathsf{and}\ A\ B$                                             |
| $A \lor B$               | `Or(A, B)`           | `A \| B` | $\mathsf{or}\ A\ B$                                              |
| $A \to B$                | `Implies(A, B)`      | `A >> B` | $\mathsf{imp}\ A\ B$                                             |
| $A_1 \to \ldots \to A_n$ | `Implies(A₁, …, Aₙ)` | —        | $\mathsf{imp}\ A_1\ (\mathsf{imp}\ A_2\ (\ldots\ A_n))$ (우결합) |
| $\lnot A$                | `Not(A)`             | `~A`     | $\mathsf{imp}\ A\ \bot$                                          |
| $\top$                   | `Truth`              | —        | $\mathsf{imp}\ \bot\ \bot$                                       |
| $A \leftrightarrow B$    | `Iff(A, B)`          | —        | $\mathsf{and}\ (\mathsf{imp}\ A\ B)\ (\mathsf{imp}\ B\ A)$       |

- `And`, `Or`, `Iff`는 정확히 두 인자를 받아야 한다. `Implies`는 두 개 이상의 인자를 받아야 한다.
- 모든 인자와 피연산자는 `Prop`이어야 한다. Python `bool`, 숫자, 문자열 등은 자동 변환하지 않으며 `AxwTypeError`(또는 연산자의 경우 Python 기본 `TypeError`)를 일으켜야 한다. 특히 `True`/`False`를 `Truth`/`Falsehood`로 변환해서는 안 된다.
- `P & Q & R`은 Python 규칙에 따라 `(P & Q) & R`로 구성된다. 커널은 결합법칙을 사용하지 않으므로 `P & (Q & R)`과 다른 명제이다.

### 4.4. 축약 표기

`Not`, `~`, `Truth`, `Iff`는 생성 시점에 [logic-spec.md §4](logic-spec.md#4-축약-표기)의 전개 결과를 반환해야 한다.

```python
assert Not(P) == Implies(P, Falsehood)
assert ~~P == Implies(Implies(P, Falsehood), Falsehood)
```

따라서 축약 표기는 커널에 도달하지 않는다.

### 4.5. 연산자 우선순위와 괄호 규칙

Python의 연산자 우선순위는 `~` > `>>` > `&` > `|` 이며, 이항 연산자는 모두 좌결합이다. 이는 논리 표기 관례([logic-spec.md §3.5](logic-spec.md#35-표기-규약): $\land$ > $\lor$ > $\to$, $\to$ 우결합)와 다르다.

| 작성한 코드   | Python이 구성하는 명제 | 의도했을 가능성이 높은 명제 |
| ------------- | ---------------------- | --------------------------- |
| `P >> Q >> R` | $(P \to Q) \to R$      | $P \to (Q \to R)$           |
| `P & Q >> R`  | $P \land (Q \to R)$    | $(P \land Q) \to R$         |
| `P >> Q \| R` | $(P \to Q) \lor R$     | $P \to (Q \lor R)$          |

런타임에서는 괄호가 있었는지 구분할 수 없으므로 DSL은 위 차이를 검출할 수 없다. 사용자 코드는 다음 규칙을 따라야 한다.

1. `>>`를 연쇄해서는 안 된다. 연쇄 함의는 `Implies(A, B, C)` 또는 명시적 괄호 `A >> (B >> C)`로 작성한다.
2. 서로 다른 이항 연산자(`&`, `|`, `>>`)를 섞을 때는 모든 하위 식에 괄호를 써야 한다.
3. `~`는 원자나 괄호로 묶인 식에만 붙이는 것을 권장한다 (`~P`, `~(P & Q)`).

이 규칙의 정적 검출(린트)은 후속 도구에서 제공한다. 규칙을 어긴 코드도 명제는 구성되며, 의도와 다른 명제는 결론 불일치로 증명 단계에서 드러난다.

### 4.6. Python 진릿값 및 비교

- `Prop.__bool__`은 `AxwTypeError`를 일으켜야 한다. 따라서 `if P:`, `P and Q`, `P or Q`, `not P`는 모두 오류이다.
- `A == B`는 두 명제의 구조적 동일성([logic-spec.md §3.6](logic-spec.md#36-항의-동등성))을 `bool`로 반환한다. 이는 Python 객체 비교이며 수학적 명제를 만들지 않는다.
- `<`, `<=`, `>`, `>=`는 `Prop`에 정의하지 않는다.

### 4.7. 표시

- `str(A)`는 원시 연산자만 사용한 유니코드 표기(`∧`, `∨`, `→`, `⊥`)를 [logic-spec.md §3.5](logic-spec.md#35-표기-규약)의 우선순위에 따라 최소 괄호로 출력해야 한다. v0.1은 $A \to \bot$를 $\lnot A$로 다시 접어 표시하지 않는다.
- `repr(A)`는 평가하면 같은 명제를 만드는 생성 함수 형식(예: `Implies(Prop.symbol('P'), Falsehood)`)을 출력하는 것을 권장한다.

## 5. Theory

### 5.1. 생성

```python
from axiomweave import Theory

thy = Theory("demo.logic", imports=[])
```

| 매개변수  | 의미                                                      |
| --------- | --------------------------------------------------------- |
| `name`    | 점으로 구분된 식별자. 선언의 정규 이름 접두사로 사용된다. |
| `imports` | 이 Theory보다 앞에 놓이는 다른 `Theory` 객체들의 목록     |

- `Theory`의 선언 목록은 가져온 Theory의 선언들(가져온 순서, 전이적 포함, 같은 객체는 한 번만)과 이 Theory의 선언들(선언 순서)을 이어 붙인 것이다.
- 커널에 전달되는 [logic-spec.md §7](logic-spec.md#7-환경)의 환경은 이 선언 목록에서 공리와 `VERIFIED` 정리만 순서대로 포함한다. `VERIFIED`가 아닌 정리는 환경에 들어가지 않으므로, 이를 참조하는 증명은 커널에서 거부된다.
- 선언의 정규 이름은 `"<theory name>.<declaration name>"`이다. 환경 안에서 정규 이름이 중복되면 `DeclarationError`를 일으켜야 한다.
- 전역 기본 Theory는 제공하지 않는다.

### 5.2. 공리 선언

```python
@thy.axiom
def my_axiom() -> Prop:
    return P >> P
```

- `@thy.axiom`은 함수를 즉시 한 번 호출하여 반환된 `Prop`을 공리 스키마로 등록하고, `Axiom` 핸들을 반환한다.
- 함수는 매개변수를 받아서는 안 되며 `Prop`을 반환해야 한다. 위반 시 `DeclarationError`를 일으켜야 한다.
- 명제의 원자는 스키마 변수이다 ([logic-spec.md §7.1](logic-spec.md#71-선언)).
- 공리는 검증 시 허용 목록에 있어야 한다 ([5.6](#56-검증)).

### 5.3. 정리 선언

```python
@thy.theorem
def imp_self() -> Prop:
    return P >> P
```

- `@thy.theorem`은 함수를 즉시 한 번 호출하여 반환된 `Prop`을 정리의 명제로 등록하고, `Theorem` 핸들을 반환한다.
- 함수는 매개변수를 받아서는 안 되며 `Prop`을 반환해야 한다. 매개변수를 받는 정리 선언(README §4.3)은 전칭 양화가 필요하므로 L1 이후에 정의한다.
- 선언 순서는 `@thy.theorem`/`@thy.axiom`이 적용된 순서이다. 이 순서가 환경의 순서이며, 정리는 자신보다 앞선 선언만 사용할 수 있다.
- 정리 선언 함수를 실행하는 것은 명제를 만드는 일일 뿐이며, 증명이나 검증을 수행하지 않는다.

### 5.4. 증명 등록

```python
@thy.proof(imp_self)
def _(ctx):
    hp = ctx.intro()
    ctx.exact(hp)
```

- `@thy.proof(theorem)`은 증명 함수를 `theorem`에 등록만 하고, 함수를 실행하지 않는다. 데코레이터는 원래 함수를 그대로 반환한다.
- `theorem`은 같은 Theory에 선언된 `Theorem`이어야 한다. 한 정리에 증명을 두 번 등록하면 `DeclarationError`를 일으켜야 한다.
- 증명 함수는 증명 문맥 하나를 인자로 받고, 반환값은 무시된다.
- 증명 등록 위치는 환경의 순서에 영향을 주지 않는다. 사용할 수 있는 정리는 정리 선언의 순서로 결정된다.

### 5.5. 핸들

| 핸들      | 주요 속성                                                           |
| --------- | ------------------------------------------------------------------- |
| `Theorem` | `name`(정규 이름), `statement`(`Prop`), `status`, `axioms`(검증 후) |
| `Axiom`   | `name`, `statement`                                                 |

- `Theorem.status`의 초기값은 `UNPROVEN`이며, [5.7](#57-검증-상태-전이)에 따라서만 바뀐다.
- `Theorem.axioms`는 커널이 계산한 의존 공리의 정규 이름 집합이다 ([logic-spec.md §8.4](logic-spec.md#84-공리-의존성)). 검증 전에는 `None`이다.

### 5.6. 검증

```python
report = thy.check(allowed_axioms=None)
```

- `check()`는 가져온 Theory를 먼저 검증한 뒤(이미 검증된 Theory는 다시 검증하지 않을 수 있다), 이 Theory의 정리들을 선언 순서대로 처리한다. v0.1 구현은 가져온 Theory의 정리까지 환경 전체를 매번 하나의 번들로 다시 검증하며, 그 정리들의 상태도 갱신한다.
- 각 정리에 대해 증명 함수를 실행하여 증명 객체를 만든다(Elaboration, [7](#7-elaboration)). 그런 다음 공리와 Elaboration에 성공한 정리들로 인증서 번들([kernel-spec.md §6](kernel-spec.md#6-인증서-번들))을 구성하고, 그 직렬화 바이트를 커널 진입점 `check_bundle`에 전달한다 ([kernel-spec.md §8.1](kernel-spec.md#81-진입점)). 번들의 선언 해시와 `axioms` 필드는 Elaborator가 채우며, 커널이 다시 계산하여 확인한다.
- `allowed_axioms`는 허용 공리 정규 이름의 집합이다. `None`이면 표준 허용 목록 `STANDARD_AXIOMS = {"classical.em"}`을 사용한다 ([logic-spec.md §8.3](logic-spec.md#83-공리-허용-정책), [§9](logic-spec.md#9-고전-원리)). Elaborator는 이 이름 집합을 이름→선언 해시 사상으로 바꾸어 커널에 명시적으로 전달해야 한다. 표준 이름은 커널에 내장된 표준 해시로, 그 밖의 이름은 이 Theory에 선언된 공리의 해시로 대응시킨다 ([kernel-spec.md §9](kernel-spec.md#9-허용-공리-정책)).
- 환경에 허용되지 않은 공리가 있으면 환경 전체를 거부해야 한다. 이때 어떤 정리도 커널 검사를 받지 않으며, Elaboration에 성공한 모든 정리는 `REJECTED`(진단 단계 `environment`)가 된다. 증명이 없거나 Elaboration 단계에서 멈춘 정리는 [5.7](#57-검증-상태-전이)의 상태를 유지한다.
- `check()`는 예외를 일으키지 않고 `CheckReport`를 반환한다. 단, API 오용은 예외를 일으킨다. `allowed_axioms`에 문자열 하나를 넘기면 `AxwTypeError`, 표준 목록에도 환경에도 없는 공리 이름을 넘기면 `DeclarationError`가 발생한다.
- `check()`는 매번 전체 Theory를 다시 처리한다. v0.1은 검증 결과 캐싱을 요구하지 않는다.
- v0.1의 `check()`는 커널을 같은 프로세스에서 실행할 수 있다. 별도 프로세스의 독립 재검증은 인증서와 `axw verify`로 수행한다 ([8](#8-인증서와-명령행)).

`CheckReport`는 다음을 제공해야 한다.

| 속성/메서드 | 의미                                                                              |
| ----------- | --------------------------------------------------------------------------------- |
| `ok`        | 모든 정리가 `VERIFIED`이고 `rejected`가 비어 있으면 `True`                        |
| `results`   | 정리별 상태, 진단 목록, 의존 공리 (가져온 Theory의 정리를 포함한 환경 순서)       |
| `rejected`  | 커널이 거부한 정리 아닌 선언과 거부된 번들 (`DeclarationIssue`: 이름, 종류, 진단) |
| `__str__`   | 사람이 읽을 수 있는 요약                                                          |

- 커널은 정리 아닌 선언(종, 상수, 공리, 정의, 타입 정의, 명세)도 검사한다 (kernel-spec §8.2). 그중 거부된 것은 `rejected`에 `DeclarationIssue(name, kind, diagnostic)`로 보고하며 (진단 단계 `kernel`), `export()`의 인증서에서 뺀다. 거부된 선언을 쓰는 정리는 커널이 거부하므로 `REJECTED`가 된다.
- 번들 단계에서 환경 전체가 거부되면(허용되지 않은 공리 등) 종류 `"bundle"`, 이름이 Theory 이름인 항목을 하나 더한다. 따라서 정리가 하나도 없는 Theory도 이 경우 `ok`가 `False`이다.

### 5.7. 검증 상태 전이

| 상황                                                    | 상태       | 진단 단계   |
| ------------------------------------------------------- | ---------- | ----------- |
| 증명 함수가 등록되지 않음                               | `UNPROVEN` | —           |
| 증명 함수가 정상 종료했으나 닫히지 않은 목표가 남음     | `UNPROVEN` | elaboration |
| 증명 함수 실행 중 `AxwError` 또는 기타 Python 예외 발생 | `REJECTED` | elaboration |
| 증명 객체를 커널이 거부                                 | `REJECTED` | kernel      |
| 허용되지 않은 공리로 환경이 거부됨                      | `REJECTED` | environment |
| 증명 객체를 커널이 수락                                 | `VERIFIED` | —           |

- 앞선 정리가 `VERIFIED`가 아닌데 뒤의 증명이 그 정리를 사용하면, 뒤의 정리는 `REJECTED`가 되어야 한다 ([specification.md §5.5](specification.md#55-언어)).
- `check()`를 다시 호출하면 모든 상태를 다시 계산한다.

## 6. 증명 문맥

### 6.1. 개념

| 개념        | 의미                                                                                 |
| ----------- | ------------------------------------------------------------------------------------ |
| 목표 (Goal) | 증명해야 할 명제와, 그 목표에서 사용할 수 있는 가정들의 문맥 $\Gamma$                |
| 목표 목록   | 아직 닫히지 않은 목표들의 순서 목록. 처음에는 정리의 명제 하나이며 문맥은 비어 있다. |
| 현재 목표   | 목표 목록의 첫 번째 목표. 목표 전술은 항상 현재 목표에 작용한다.                     |
| 사실 (Fact) | 어떤 문맥에서 도출된 명제를 나타내는 핸들. `fact.prop`으로 명제를 얻는다.            |

- `Fact`는 그것이 만들어진 문맥의 가정에만 의존한다. 현재 목표의 문맥이 그 가정들을 모두 포함할 때만 `Fact`를 사용할 수 있으며, 그렇지 않으면 `ScopeError`를 일으켜야 한다.
- 전방 추론 연산은 가정을 해제하지 않으므로, 이 조건을 만족하는 `Fact`의 도출은 현재 목표의 문맥에서도 유효하다 (약화, [logic-spec.md §10](logic-spec.md#10-메타-성질)).
- 목표 목록이 비어 있을 때 목표 전술을 호출하면 `TacticError`를 일으켜야 한다.

### 6.2. 가정 이름

- `intro`, `cases`가 도입하는 가정은 이름을 가진다. 이름을 주지 않으면 Elaborator가 결정적 규칙으로 신선한 이름(`h1`, `h2`, …)을 생성해야 한다.
- 한 증명 안에서 가정 이름은 모두 달라야 하며, 중복되면 `TacticError`를 일으켜야 한다. 이는 [logic-spec.md §8.2](logic-spec.md#82-가정-이름-규칙)보다 엄격한 규칙으로, `Fact`의 범위 판정을 단순하게 하기 위한 것이다.
- 가정 이름은 원자 이름과 같은 형식 규칙([4.2](#42-원자와-상수))을 따른다.

### 6.3. 목표 전술

| 전술                                                           | 현재 목표 ($\Gamma \vdash \cdot$)                   | 결과                                                                                                                                                                                                   |
| -------------------------------------------------------------- | --------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `ctx.intro(name=None)`                                         | $A \to B$                                           | 목표를 $\Gamma, h : A \vdash B$로 바꾸고 가정 $h$의 `Fact`를 반환                                                                                                                                      |
| `ctx.split()`                                                  | $A \land B$                                         | 목표를 $\Gamma \vdash A$, $\Gamma \vdash B$ 두 개로 바꿈 (이 순서)                                                                                                                                     |
| `ctx.left()`                                                   | $A \lor B$                                          | 목표를 $\Gamma \vdash A$로 바꿈                                                                                                                                                                        |
| `ctx.right()`                                                  | $A \lor B$                                          | 목표를 $\Gamma \vdash B$로 바꿈                                                                                                                                                                        |
| `ctx.cases(f, names=None)`                                     | 임의의 $C$, $f : A \lor B$                          | 목표를 $\Gamma, h_1 : A \vdash C$, $\Gamma, h_2 : B \vdash C$ 두 개로 바꾸고 ($h_1$의 `Fact`, $h_2$의 `Fact`) 반환                                                                                     |
| `ctx.exfalso()`                                                | 임의의 $A$                                          | 목표를 $\Gamma \vdash \bot$로 바꿈                                                                                                                                                                     |
| `ctx.apply(f)`                                                 | $B$, $f : A_1 \to \ldots \to A_n \to B$ ($n \ge 1$) | 목표를 $\Gamma \vdash A_1$, …, $\Gamma \vdash A_n$로 바꿈                                                                                                                                              |
| `ctx.exact(f)`                                                 | $A$, `f.prop == A`                                  | 현재 목표를 닫음                                                                                                                                                                                       |
| `ctx.assumption()`                                             | $A$                                                 | $\Gamma$에 $A$와 같은 가정이 있으면 가장 최근의 것으로 목표를 닫음                                                                                                                                     |
| `ctx.have(A, name=None)`                                       | 임의의 $B$                                          | 목표를 $\Gamma \vdash A$, $\Gamma, h : A \vdash B$ 두 개로 바꾸고 가정 $h$의 `Fact`를 반환                                                                                                             |
| `ctx.prove(lemmas=None, induction_depth=None, max_plans=None)` | 임의의 $A$                                          | `intro`, `induction`, `auto`, `ring`의 계획을 시험 문맥에서 찾아 목표를 닫고 계획을 돌려줌 ([ai-spec.md §7](ai-spec.md#7-증명-탐색-루프))                                                              |
| `ctx.search(limit=None)`                                       | 임의의 $A$                                          | 목표를 바꾸지 않고, 결론이 $A$와 맞는 환경의 정리를 찾아 돌려줌 ([ai-spec.md §4](ai-spec.md#4-정리-검색))                                                                                              |
| `ctx.auto(using=(), limit=None, depth=None, first_order=True)` | 임의의 $A$                                          | $\Gamma$와 `using`에서 직관주의 추론으로 $A$를 찾아 목표를 닫음. 명제 부분은 완전, 양화사·등식은 `depth` 안에서 탐색 ([ai-spec.md §3](ai-spec.md#3-명제-논리-결정-절차), [§6](ai-spec.md#6-일차-확장)) |

- 현재 목표의 형태가 표의 조건과 맞지 않으면 `TacticError`를 일으켜야 한다.
- `apply`는 `f.prop`을 오른쪽으로 펼쳐 결론이 현재 목표와 같아지는 가장 짧은 $n$을 사용한다. 그런 $n$이 없으면 `TacticError`를 일으켜야 한다.
- `have`가 반환한 `Fact`는 두 번째 목표(및 그로부터 파생된 목표)에서만 유효하다.

### 6.4. 전방 추론 연산

다음 연산은 목표 목록을 바꾸지 않고 새 `Fact`를 반환한다. 결과 `Fact`의 문맥은 인자 `Fact`들의 문맥 중 가장 큰 것이며, 인자들의 문맥이 서로 포함 관계가 아니면 `ScopeError`를 일으켜야 한다.

| 연산                        | 인자                            | 결과                              |
| --------------------------- | ------------------------------- | --------------------------------- |
| `ctx.mp(f, g)`              | $f : A \to B$, $g : A$          | $B$                               |
| `ctx.and_intro(f, g)`       | $f : A$, $g : B$                | $A \land B$                       |
| `ctx.and_left(f)`           | $f : A \land B$                 | $A$                               |
| `ctx.and_right(f)`          | $f : A \land B$                 | $B$                               |
| `ctx.or_inl(f, B)`          | $f : A$, $B : \texttt{Prop}$    | $A \lor B$                        |
| `ctx.or_inr(A, f)`          | $A : \texttt{Prop}$, $f : B$    | $A \lor B$                        |
| `ctx.absurd(f, A)`          | $f : \bot$, $A : \texttt{Prop}$ | $A$                               |
| `ctx.thm(decl, subst=None)` | `Theorem` 또는 `Axiom`, 치환    | $\texttt{decl.statement}[\sigma]$ |

- 인자의 명제 형태가 맞지 않으면 `TacticError`를 일으켜야 한다.
- `ctx.thm`의 `subst`는 원자 `Prop`을 키로, `Prop`을 값으로 하는 `dict`이다. 예: `ctx.thm(and_comm, {P: A | B, Q: C})`. 키가 원자가 아니거나 `decl.statement`에 없는 원자이면 `TacticError`를 일으켜야 한다 ([logic-spec.md §6.3](logic-spec.md#63-인스턴스화-조건)).
- `ctx.thm`의 `decl`은 현재 정리보다 앞서 선언된 것이어야 하며, 그렇지 않으면 `DeclarationError`를 일으켜야 한다.
- `ctx.thm`이 만드는 `Fact`는 빈 문맥에 의존하므로 어느 목표에서나 사용할 수 있다.

### 6.5. 목표 구조화

```python
with ctx.focus():
    ...
```

- `ctx.focus()`는 블록에 들어갈 때의 현재 목표를 대상으로 하며, 블록이 끝날 때 그 목표와 그로부터 파생된 목표가 모두 닫혀 있지 않으면 `TacticError`를 일으켜야 한다.
- 블록 안의 전술은 대상 목표에서 파생된 목표에만 작용해야 한다.
- 블록 안에서 예외가 나거나 목표가 닫히지 않아 `TacticError`가 나면, 대상 목표는 블록에 들어가기 전의 풀리지 않은 상태로 원래 자리에 돌아간다. 따라서 예외를 잡은 증명은 그 목표에서 계속할 수 있다.
- 이름을 받는 전술(`cases`, `obtain`, `funext`)은 이름을 모두 검사한 뒤에 목표를 바꾼다. 이름 때문에 실패하면 증명 상태는 그대로이다. `linarith`가 실패하면 목표와 이름도 호출 전으로 돌아간다.
- 여러 목표를 만드는 전술(`split`, `cases`, `apply`, `have`) 다음에는 각 목표를 `focus` 블록으로 감싸는 것을 권장한다.

### 6.6. 증명 상태 조회

| API                                             | 의미                                                                                                            |
| ----------------------------------------------- | --------------------------------------------------------------------------------------------------------------- |
| `ctx.goals`                                     | 현재 목표 목록 (각 목표의 문맥과 명제를 읽기 전용으로 제공)                                                     |
| `str(ctx)`                                      | 목표 목록의 사람이 읽을 수 있는 표시                                                                            |
| `ctx.counterexample(using=(), timeout_ms=5000)` | 현재 목표의 고전 반례 탐색. 목표와 도출을 바꾸지 않는다 ([interop-spec.md §4](interop-spec.md#4-smt-반례-탐색)) |

`str(ctx)`의 형식은 다음을 권장한다.

```text
goal 1/2
  h1 : P → Q
  h2 : P
  ⊢ Q
```

`ctx.goals`는 AxiomAI 등 자동화 도구가 사용하는 구조화된 상태이므로, 같은 증명 진행에 대해 결정적이어야 한다.

## 7. Elaboration

Elaboration은 증명 함수의 실행 기록을 [logic-spec.md §8](logic-spec.md#8-추론-규칙)의 도출로 변환하는 과정이다.

### 7.1. 대응 규칙

| DSL 연산                | 생성되는 규칙 적용                                                              |
| ----------------------- | ------------------------------------------------------------------------------- |
| `intro`                 | $\to\mathrm{I}$ (가정 이름, 가정 명제 $A$)                                      |
| 가정 `Fact`의 사용      | $\mathrm{Hyp}$ (가정 이름)                                                      |
| `split`, `and_intro`    | $\land\mathrm{I}$                                                               |
| `and_left`, `and_right` | $\land\mathrm{E}_1$, $\land\mathrm{E}_2$                                        |
| `left`, `or_inl`        | $\lor\mathrm{I}_1$ (추가되는 오른쪽 명제)                                       |
| `right`, `or_inr`       | $\lor\mathrm{I}_2$ (추가되는 왼쪽 명제)                                         |
| `cases`                 | $\lor\mathrm{E}$ (가정 이름 $h_1$, $h_2$)                                       |
| `exfalso`, `absurd`     | $\bot\mathrm{E}$ (결론 명제)                                                    |
| `mp`                    | $\to\mathrm{E}$                                                                 |
| `apply` ($n$개 전제)    | $\to\mathrm{E}$를 $n$번                                                         |
| `have A`                | $\to\mathrm{E}$ ($\to\mathrm{I}$ ($h : A$)로 만든 $A \to B$의 도출, $A$의 도출) |
| `thm` (정리)            | $\mathrm{Thm}$ (정규 이름, 치환)                                                |
| `thm` (공리)            | $\mathrm{Ax}$ (정규 이름, 치환)                                                 |
| `exact`, `assumption`   | 새 규칙 없음. `Fact`의 도출 또는 $\mathrm{Hyp}$을 목표 자리에 연결              |

- 위 표 외의 규칙 적용을 생성해서는 안 된다.
- 생성한 도출은 커널이 결론을 재계산할 수 있도록 [logic-spec.md §8.5](logic-spec.md#85-결론-재계산에-필요한-정보-참고)의 정보를 포함해야 한다.
- 같은 증명 함수와 같은 Theory에 대해 Elaboration은 같은 증명 객체를 만들어야 한다. 자동 생성 가정 이름도 결정적이어야 한다.

### 7.2. 완료 조건

증명 함수가 반환된 뒤 목표 목록이 비어 있으면 Elaborator는 도출을 증명 객체로 만들어 커널에 전달한다. 목표가 남아 있으면 커널에 전달하지 않고 정리를 `UNPROVEN`으로 둔다 ([5.7](#57-검증-상태-전이)).

## 8. 인증서와 명령행

- `thy.export(path)`는 이 Theory의 자기완결 인증서 번들을 `path`에 기록해야 한다. 번들은 가져온 Theory의 선언과 이 Theory의 공리 및 `VERIFIED` 정리를 포함한다. 인증서 형식은 [kernel-spec.md §6](kernel-spec.md#6-인증서-번들)에서 정의한다. 번들은 마지막 `check()`의 결과로 만들며, `check()`를 호출하기 전에 `export()`를 호출하면 `AxwError`가 발생한다. 파일은 압축 JSON(구분자 `,`와 `:`, 공백 없음)으로 쓴다 (M12c부터. 이전에는 들여쓴 JSON이었다. 해시는 정규형으로 계산하므로 형식과 무관하다, [kernel-spec.md §7](kernel-spec.md#7-정규화와-해시)). M15b부터 기본 형식은 반복되는 부분 트리를 한 번만 쓰는 형식 v2이며 ([kernel-spec.md §22](kernel-spec.md#22-인증서-형식-v2-구조-공유와-압축-m15b)), `thy.export(path, format_version=1)`은 v1을 쓴다. `compress=True`이거나 경로가 `.gz`로 끝나면 gzip으로 감싼다. 어느 형식이든 선언 해시와 번들 해시는 같다.
- `axw check <file.py>`는 파일을 모듈로 가져와 모듈 최상위의 `Theory` 객체를 모두 찾아 `check()`를 수행하고, 모든 정리가 `VERIFIED`일 때만 종료 코드 0을 반환해야 한다. 다른 최상위 Theory가 가져온 Theory(예: `classical`)는 그 Theory의 검증에 포함되므로 따로 검사하지 않는다.
- `axw check <file.py> --json`은 같은 검사의 결과를 JSON으로 출력한다 ([tooling-spec.md §4.3](tooling-spec.md#43-axw-check---json)).
- `axw verify <file.axwp>`는 Python 증명 코드를 실행하지 않고 인증서만으로 커널 검증을 수행한다. 상세 동작은 [kernel-spec.md](kernel-spec.md)에서 정의한다.
- `axw axioms <file.py>`는 `axw check`와 같은 검사를 한 뒤, Theory마다 정리의 공리 의존을 한 줄씩 출력한다. `VERIFIED` 정리는 커널이 확인한 공리 이름을 쉼표로 나열하고(없으면 `(none)`), 그 밖의 정리는 상태(`UNPROVEN`, `REJECTED`)를 출력한다. 마지막 줄 `uses: …`는 `VERIFIED` 정리 전체가 의존하는 공리의 합집합이다. 종료 코드는 `axw check`와 같다.
- `axw prove <file.py>`는 증명이 등록되지 않은 정리마다 `ctx.prove()`([ai-spec.md §7](ai-spec.md#7-증명-탐색-루프))를 증명으로 삼아 `axw check`와 같은 검사를 한다. 증명은 선언 순서로 만들며, 앞에서 찾은 증명은 뒤의 정리가 보조 정리로 쓸 수 있다. `ctx.prove()`가 증명을 찾지 못한 정리(`ProofNotFound`: 계획 없음, 반례, 시간 한도)는 `UNPROVEN`으로 남는다. 그 밖의 오류는 `REJECTED`이다. 검사 보고 뒤에 시도한 정리마다 `found  <이름>` 또는 `open   <이름>`을 출력한다. 사용자 파일을 고치거나 인증서를 쓰지 않으며, 증명이 이미 있는 정리는 그 증명을 그대로 쓴다. 종료 코드는 `axw check`와 같다.
- 파일 인자를 받는 모든 명령(`check`, `verify`, `search`, `axioms`, `prove`, `export-lean`)은 파일이 없거나 일반 파일이 아니면 `axw: <path>: no such file`(또는 `not a file`)을 표준 오류에 쓰고 종료 코드 2를 반환해야 한다.
- `axw check`, `axw search`, `axw axioms`, `axw prove`는 증명 파일을 가져오는 중 예외가 발생하면 `axw: <path>: <예외 이름>: <메시지>` 한 줄을 표준 오류에 쓰고 종료 코드 1을 반환해야 한다. 추적 정보(traceback)는 출력하지 않는다.

## 9. 예외와 진단

| 예외                      | 기반 클래스             | 발생 상황                                              |
| ------------------------- | ----------------------- | ------------------------------------------------------ |
| `AxwError`                | `Exception`             | 모든 AxiomWeave 오류의 기반                            |
| `AxwTypeError`            | `AxwError`, `TypeError` | 잘못된 명제 구성, `Prop`의 진릿값 변환                 |
| `DeclarationError`        | `AxwError`              | 잘못된 선언, 이름 중복, 증명 중복 등록, 선언 순서 위반 |
| `TacticError`             | `AxwError`              | 목표 형태 불일치, 가정 이름 중복, 닫히지 않은 `focus`  |
| `ScopeError`              | `AxwError`              | 범위를 벗어난 `Fact` 사용                              |
| `BackendUnavailableError` | `AxwError`              | 선택적 외부 도구(Z3 등)가 설치되지 않음                |

진단 정보는 최소한 다음을 포함해야 한다.

- 정리의 정규 이름과 진단 단계 (`elaboration`, `kernel`, `environment`)
- Elaboration 단계 오류의 경우, 오류가 발생한 증명 코드의 파일과 줄 번호
- 오류 시점의 목표 목록 ([6.6](#66-증명-상태-조회) 형식)
- 커널 단계 오류의 경우, 거부한 규칙 적용과 사유

## 10. 표준 Theory

v0.1 패키지는 AxiomLib의 표준 Theory로 `classical`(10.1), `propositional`(10.2), 다형 법칙의 `predicate`(10.3)를 제공한다. 표준 산술 Theory `arith`는 [14.3](#143-표준-theory-arith)에서 정의한다. 표준 Theory는 일반 사용자 Theory와 같은 DSL로 작성하며, 다른 Theory와 마찬가지로 `check()`에서 커널이 검증한다. 표준 Theory라는 이유로 검증을 생략해서는 안 된다.

### 10.1. `classical`

v0.1 패키지는 [logic-spec.md §9](logic-spec.md#9-고전-원리)의 고전 원리를 담은 Theory를 제공해야 한다.

```python
from axiomweave.lib.logic.classical import classical, em, dne, peirce
```

| 핸들     | 종류      | 정규 이름          | 명제 (원자 `P`, `Q`)   |
| -------- | --------- | ------------------ | ---------------------- |
| `em`     | `Axiom`   | `classical.em`     | `P \| ~P`              |
| `dne`    | `Theorem` | `classical.dne`    | `~~P >> P`             |
| `peirce` | `Theorem` | `classical.peirce` | `((P >> Q) >> P) >> P` |

- `dne`와 `peirce`는 `em`으로부터 증명되어야 한다.
- 이 Theory를 가져오지 않은 Theory의 정리는 고전 원리에 의존할 수 없다.

### 10.2. `propositional`

v0.1 패키지는 직관주의 명제 논리의 기본 법칙을 담은 Theory를 제공해야 한다.

```python
from axiomweave.lib.logic.propositional import propositional, and_comm, iff_trans
```

- Theory 이름은 `propositional`이며, 아무 Theory도 가져오지 않고 공리를 선언하지 않는다. 따라서 모든 정리의 의존 공리 집합은 비어 있어야 한다.
- 정리의 명제는 원자 `P`, `Q`, `R`만 사용한다. 다른 명제에 쓰려면 `ctx.thm(and_comm, {P: A, Q: B})`처럼 치환한다 ([6.4](#64-전방-추론-연산)).
- 모듈은 아래 표의 각 정리를 같은 이름의 `Theorem` 핸들로 노출해야 하며, 선언 순서는 표의 순서이다. 뒤의 정리의 증명은 앞의 정리를 사용할 수 있다.
- 고전 원리가 필요한 법칙(예: $\lnot(P \land Q) \to \lnot P \lor \lnot Q$)은 이 Theory에 넣어서는 안 된다.

| 분류      | 핸들                | 명제 (DSL 표기)                             |
| --------- | ------------------- | ------------------------------------------- |
| 함의      | `imp_refl`          | `P >> P`                                    |
|           | `imp_const`         | `Implies(P, Q, P)`                          |
|           | `imp_trans`         | `Implies(P >> Q, Q >> R, P >> R)`           |
|           | `imp_swap`          | `Implies(P, Q, R) >> Implies(Q, P, R)`      |
|           | `imp_distrib`       | `Implies(Implies(P, Q, R), P >> Q, P >> R)` |
| 논리곱    | `and_intro`         | `Implies(P, Q, P & Q)`                      |
|           | `and_left`          | `(P & Q) >> P`                              |
|           | `and_right`         | `(P & Q) >> Q`                              |
|           | `and_comm`          | `(P & Q) >> (Q & P)`                        |
|           | `and_assoc`         | `Iff((P & Q) & R, P & (Q & R))`             |
|           | `and_self`          | `Iff(P & P, P)`                             |
| 논리합    | `or_inl`            | `P >> (P \| Q)`                             |
|           | `or_inr`            | `Q >> (P \| Q)`                             |
|           | `or_elim`           | `Implies(P \| Q, P >> R, Q >> R, R)`        |
|           | `or_comm`           | `(P \| Q) >> (Q \| P)`                      |
|           | `or_assoc`          | `Iff((P \| Q) \| R, P \| (Q \| R))`         |
|           | `or_self`           | `Iff(P \| P, P)`                            |
| 분배·커링 | `and_or_distrib`    | `Iff(P & (Q \| R), (P & Q) \| (P & R))`     |
|           | `or_and_distrib`    | `Iff(P \| (Q & R), (P \| Q) & (P \| R))`    |
|           | `curry`             | `Iff((P & Q) >> R, Implies(P, Q, R))`       |
|           | `or_imp`            | `Iff((P \| Q) >> R, (P >> R) & (Q >> R))`   |
| 부정      | `false_elim`        | `Falsehood >> P`                            |
|           | `truth_intro`       | `Truth`                                     |
|           | `explosion`         | `Implies(~P, P, Q)`                         |
|           | `not_contradiction` | `~(P & ~P)`                                 |
|           | `contrapositive`    | `(P >> Q) >> (~Q >> ~P)`                    |
|           | `dni`               | `P >> ~~P`                                  |
|           | `tne`               | `Iff(~~~P, ~P)`                             |
|           | `not_not_em`        | `~~(P \| ~P)`                               |
|           | `not_or`            | `Iff(~(P \| Q), ~P & ~Q)`                   |
|           | `not_and_of_or_not` | `(~P \| ~Q) >> ~(P & Q)`                    |
| 동치      | `iff_refl`          | `Iff(P, P)`                                 |
|           | `iff_symm`          | `Iff(P, Q) >> Iff(Q, P)`                    |
|           | `iff_trans`         | `Implies(Iff(P, Q), Iff(Q, R), Iff(P, R))`  |

- `and_intro`, `and_left`, `or_inl` 등은 증명 문맥의 같은 이름 전방 추론 연산([6.4](#64-전방-추론-연산))과 이름이 같지만, 이 표의 핸들은 `ctx.thm`으로 사용하는 정리이다.
- 표는 v0.1의 최소 집합이다. 정리를 추가할 때는 이 표에 먼저 추가하고, 기존 정리의 이름·명제·순서를 바꾸지 않는 것을 권장한다. 정리의 선언 해시가 바뀌면 그 정리를 참조하는 기존 인증서는 재검증되지 않는다.

### 10.3. `predicate`

v0.1 이후 패키지는 종 매개변수([§15](#15-단편-l2s-dsl-종-매개변수))를 쓰는 등식과 양화사의 기본 법칙을 담은 Theory를 제공한다.

```python
from axiomweave.lib.logic.predicate import predicate, A, B, eq_symm, eq_trans, all_comm
```

- Theory 이름은 `predicate`이며, 아무 Theory도 가져오지 않고 공리를 선언하지 않는다. 모든 정리의 의존 공리 집합은 비어 있어야 하며, 인증서의 단편은 `L2S`이다.
- 모든 정리는 종 매개변수 `A`(두 종을 잇는 법칙은 `A`, `B`)를 가진다. 스키마 술어 변수는 `P`, `Q : A → Prop`, `R : A → B → Prop`이다. 구체적인 종에서는 `ctx.thm(eq_symm, sorts={A: U})`로 쓰거나 종을 추론하게 한다 ([§15.6](#156-종-인자-추론)).
- 고전 원리가 필요한 법칙(예: $\lnot\forall x.\, P(x) \to \exists x.\, \lnot P(x)$, 술꾼 역설)은 이 Theory에 넣어서는 안 된다.

| 분류   | 핸들          | 명제 (`x`, `y`, `z : A`, `w : B`)                                    |
| ------ | ------------- | -------------------------------------------------------------------- |
| 등식   | `eq_refl`     | `ForAll(x, Eq(x, x))`                                                |
|        | `eq_symm`     | `ForAll([x, y], Eq(x, y) >> Eq(y, x))`                               |
|        | `eq_trans`    | `ForAll([x, y, z], Implies(Eq(x, y), Eq(y, z), Eq(x, z)))`           |
|        | `eq_subst`    | `ForAll([x, y], Implies(Eq(x, y), P(x), P(y)))`                      |
| 양화사 | `all_and`     | `Iff(ForAll(x, P(x) & Q(x)), ForAll(x, P(x)) & ForAll(x, Q(x)))`     |
|        | `ex_or`       | `Iff(Exists(x, P(x) \| Q(x)), Exists(x, P(x)) \| Exists(x, Q(x)))`   |
|        | `all_imp`     | `Implies(ForAll(x, P(x) >> Q(x)), ForAll(x, P(x)), ForAll(x, Q(x)))` |
|        | `ex_imp`      | `Implies(ForAll(x, P(x) >> Q(x)), Exists(x, P(x)), Exists(x, Q(x)))` |
|        | `all_comm`    | `ForAll(x, ForAll(w, R(x, w))) >> ForAll(w, ForAll(x, R(x, w)))`     |
|        | `ex_comm`     | `Exists(x, Exists(w, R(x, w))) >> Exists(w, Exists(x, R(x, w)))`     |
|        | `ex_all_comm` | `Exists(x, ForAll(w, R(x, w))) >> ForAll(w, Exists(x, R(x, w)))`     |
|        | `not_ex`      | `Iff(~Exists(x, P(x)), ForAll(x, ~P(x)))`                            |
|        | `ex_not`      | `Exists(x, ~P(x)) >> ~ForAll(x, P(x))`                               |

- 양화사 법칙의 증명은 `ctx.auto()`(일차 확장, [ai-spec.md §6](ai-spec.md#6-일차-확장))로 한다.

## 11. 예제

예제는 비규범적이다. 모든 예제는 다음 머리말을 전제로 한다.

```python
from axiomweave import Prop, Theory, Implies, Falsehood

P, Q, R = (Prop.symbol(name) for name in ("P", "Q", "R"))
thy = Theory("demo.logic")
```

### 11.1. 함의 추이성 (README §4.1의 v0.1 형식)

```python
@thy.theorem
def imp_trans() -> Prop:
    return Implies(P >> Q, Q >> R, P >> R)


@thy.proof(imp_trans)
def _(ctx):
    hpq = ctx.intro()
    hqr = ctx.intro()
    hp = ctx.intro()
    hq = ctx.mp(hpq, hp)
    ctx.exact(ctx.mp(hqr, hq))
```

생성되는 도출은 [logic-spec.md §11.2](logic-spec.md#11-예제)와 같다.

### 11.2. 논리곱 교환 (목표 분할)

```python
@thy.theorem
def and_comm() -> Prop:
    return (P & Q) >> (Q & P)


@thy.proof(and_comm)
def _(ctx):
    h = ctx.intro()
    ctx.split()
    with ctx.focus():
        ctx.exact(ctx.and_right(h))
    with ctx.focus():
        ctx.exact(ctx.and_left(h))
```

### 11.3. 논리합 교환 (경우 분리)

```python
@thy.theorem
def or_comm() -> Prop:
    return (P | Q) >> (Q | P)


@thy.proof(or_comm)
def _(ctx):
    h = ctx.intro()
    hp, hq = ctx.cases(h)
    with ctx.focus():
        ctx.right()
        ctx.exact(hp)
    with ctx.focus():
        ctx.left()
        ctx.exact(hq)
```

### 11.4. 커링 (`apply`)

```python
@thy.theorem
def curry() -> Prop:
    return ((P & Q) >> R) >> Implies(P, Q, R)


@thy.proof(curry)
def _(ctx):
    h = ctx.intro()
    hp = ctx.intro()
    hq = ctx.intro()
    ctx.apply(h)  # 목표: P ∧ Q
    ctx.exact(ctx.and_intro(hp, hq))
```

### 11.5. 정리 인스턴스화

```python
A, B, C = (Prop.symbol(name) for name in ("A", "B", "C"))


@thy.theorem
def and_comm_inst() -> Prop:
    return ((A | B) & C) >> (C & (A | B))


@thy.proof(and_comm_inst)
def _(ctx):
    ctx.exact(ctx.thm(and_comm, {P: A | B, Q: C}))
```

### 11.6. 고전 원리 사용

```python
from axiomweave.lib.logic.classical import classical, em

cthy = Theory("demo.classical", imports=[classical])


@cthy.theorem
def dne_again() -> Prop:
    return ~~P >> P


@cthy.proof(dne_again)
def _(ctx):
    h = ctx.intro()  # h : (P → ⊥) → ⊥
    hp, hnp = ctx.cases(ctx.thm(em))  # P ∨ (P → ⊥)
    with ctx.focus():
        ctx.exact(hp)
    with ctx.focus():
        ctx.exfalso()
        ctx.exact(ctx.mp(h, hnp))


report = cthy.check()  # dne_again.axioms == {"classical.em"}
```

### 11.7. 오류 예

| 코드                                         | 결과                                                          |
| -------------------------------------------- | ------------------------------------------------------------- |
| `if P: ...`                                  | `AxwTypeError` (진릿값 변환)                                  |
| `P & True`                                   | `TypeError` (`Prop`이 아닌 피연산자)                          |
| 목표가 $P \land Q$일 때 `ctx.intro()`        | `TacticError` (목표 형태 불일치)                              |
| 11.3에서 첫 번째 `focus` 안에서 `hq` 사용    | `ScopeError` (`hq`는 두 번째 목표의 가정)                     |
| `ctx.thm(and_comm, {R: C})`                  | `TacticError` ($R \notin \mathrm{atoms}(\mathit{statement})$) |
| 증명 함수가 `split()` 후 첫 목표만 닫고 반환 | 정리 상태 `UNPROVEN`                                          |
| `ctx.thm(t)`에서 `t`가 뒤에 선언된 정리      | `DeclarationError` (선언 순서 위반)                           |

## 12. 단편 L1 DSL

> **상태:** 확정 · 구현됨 (`axiomweave.core.expressions`, `axiomweave.language`). 이 절은 [logic-spec.md §12](logic-spec.md#12-단편-l1-일차-술어-논리)의 L1을 Python DSL로 표현하는 방법을 정의한다. 커널 인코딩은 [kernel-spec.md §13](kernel-spec.md#13-단편-l1-인코딩과-검사)을 따른다. 이 절에서 정하지 않은 사항은 §1–§11을 따른다.

### 12.1. 설계 결정 요약

| 항목             | 결정                                                                                                              |
| ---------------- | ----------------------------------------------------------------------------------------------------------------- |
| 종과 상수        | `thy.sort(name)`, `thy.const(name, args, result)` 호출로 선언한다. 데코레이터가 아니며 호출 순서가 선언 순서이다. |
| 개체 변수        | `Var(name, sort)`. 이름과 종의 쌍으로 식별한다. 이름은 표시용이며, Elaborator가 de Bruijn 인덱스로 바꾼다.        |
| 양화사           | `ForAll(x, A)`, `Exists(x, A)`. 여러 변수는 `ForAll([x, y], A)`로 쓴다 (`ForAll(x, ForAll(y, A))`와 같다).        |
| 스키마 술어 변수 | `Prop.symbol(name, *sorts)`. 인자 종이 없으면 기존 L0 원자이다.                                                   |
| 명제의 `==`      | α-동치이다. 속박 변수 이름만 다른 두 명제는 같다.                                                                 |
| 정리 매개변수    | L1에서는 도입하지 않는다. 정리 선언 함수는 계속 매개변수 없이 닫힌 명제를 반환한다.                               |

README §4.2의 `Symbol(name, Real)` 표기는 비규범적 예시이다. L1은 스키마 변수인 `Prop.symbol`과의 혼동을 피하기 위해 개체 변수를 `Var`로 쓴다.

### 12.2. 종과 상수

```python
from axiomweave import Prop, Theory, Var, ForAll, Exists

thy = Theory("demo.fol")
U = thy.sort("U")                       # 정규 이름 "demo.fol.U"
a = thy.const("a", [], U)               # 개체 상수 a : U
f = thy.const("f", [U], U)              # 함수 기호 f : U → U
Even = thy.const("Even", [U], Prop)     # 술어 기호 Even : U → Prop
```

| API                             | 반환                        | 비고                                                         |
| ------------------------------- | --------------------------- | ------------------------------------------------------------ |
| `thy.sort(name)`                | `Sort`                      | 정규 이름은 `"<theory>.<name>"`                              |
| `thy.const(name, args, result)` | `Const`, 또는 `Term`/`Prop` | `args`는 `Sort`의 목록, `result`는 `Sort` 또는 `Prop` 클래스 |

- `args`가 비어 있으면 반환값은 그 상수를 나타내는 `Term`(결과가 종일 때) 또는 `Prop`(결과가 `Prop`일 때)이다. 인자가 있으면 호출 가능한 `Const`를 반환하며, `f(t)`는 `Term`, `Even(t)`는 `Prop`을 만든다.
- 인자의 수나 종이 맞지 않거나 인자가 `Term`이 아니면 `AxwTypeError`를 일으켜야 한다.
- 다른 Theory에 선언된 종과 상수는 그 Theory를 가져온(imports) 경우에만 사용할 수 있다. 환경에 없는 종이나 상수를 쓴 명제를 선언하면 `DeclarationError`를 일으켜야 한다.
- 선언 이름 규칙과 중복 검사는 [5.1](#51-생성)을 따른다. 종, 상수, 공리, 정리는 같은 이름 공간을 쓴다.

### 12.3. 변수, 항, 양화사

```python
x, y = Var("x", U), Var("y", U)

ForAll(x, Even(x) >> Even(f(f(x))))
Exists(x, Even(x) & ~Even(f(x)))
```

| API               | 의미                                                                |
| ----------------- | ------------------------------------------------------------------- |
| `Var(name, sort)` | 종이 `sort`인 개체 변수. 이름 구문은 [4.2](#42-원자와-상수)와 같다. |
| `ForAll(v, A)`    | $\forall v{:}S.\, A$. `v`는 `Var` 또는 `Var`의 비어 있지 않은 목록  |
| `Exists(v, A)`    | $\exists v{:}S.\, A$                                                |
| `t.sort`          | 항의 종                                                             |

- `Var` 객체는 `(name, sort)`로 식별한다. `ForAll(x, A)`는 `A` 안의 같은 이름·같은 종 변수를 모두 속박한다.
- 한 명제 안에서 같은 이름이 서로 다른 종의 변수로 쓰이면 `AxwTypeError`를 일으켜야 한다.
- 치환(`subst_var`, `instantiate`, `substitute`, 증명 전술의 인스턴스화)과 추상화(`abstract`)는 이 규칙 때문에 실패하지 않아야 한다. 치환 결과에서 한 이름이 두 종으로 쓰이게 되면 묶인 변수의 이름을 결정적 규칙(이름 끝의 숫자를 떼고 가장 작은 양의 정수를 붙임)으로 바꾼 뒤 치환한다 (대상의 묶인 변수를 먼저, 그래도 남으면 들어오는 식의 묶인 변수를). 그런 충돌이 없으면 이름은 바뀌지 않는다. `A.abstract(t, v)`는 `v`와 같은 이름의 묶인 변수를 먼저 바꾸어 `v`가 포획되지 않게 한다. 자유 변수끼리 이름이 같고 종이 다른 경우는 바꿀 수 없으므로 오류이다.
- 자유 변수를 포함한 `Prop`도 만들 수 있다. 그러나 정리와 공리의 명제는 닫혀 있어야 하며, 자유 변수가 있으면 `DeclarationError`를 일으켜야 한다.
- `Term`에는 `bool()` 변환, 산술·비교 연산자를 정의하지 않는다 (등식은 L2).
- `str(A)`는 `∀x:U, …`가 아니라 `∀x:U. …` 형식을 사용하며, 양화사의 범위는 가능한 한 오른쪽으로 확장된다. 표시는 `Var`의 이름을 사용하고, 충돌하면 결정적 규칙으로 이름을 바꾸어 표시한다.

### 12.4. 스키마 술어 변수

```python
P = Prop.symbol("P", U)        # P : U → Prop (스키마)
Q0 = Prop.symbol("Q")          # 기존 L0 원자

ForAll(x, P(x) >> P(x))
```

- `Prop.symbol(name, *sorts)`는 `sorts`가 비어 있으면 L0와 같은 `Prop`을, 아니면 호출 가능한 `PredicateSymbol`을 반환한다.
- 스키마 변수는 `(name, sorts)`로 식별한다. 정리나 공리의 명제 하나에서 같은 이름을 서로 다른 `sorts`로 쓰면 `DeclarationError`를 일으켜야 한다 (logic-spec §12.6의 이름 유일성).
- 술어 기호(`thy.const(..., Prop)`)와 달리 스키마 변수는 `ctx.thm`의 치환으로 바꿀 수 있다.

### 12.5. 증명 문맥의 확장

**문맥.** 목표의 문맥은 개체 변수 목록과 가정 목록으로 구성된다. 목표 표시는 변수를 먼저 쓴다.

```text
goal 1/1
  y : U
  h : ∀x:U. P(x) ∧ Q(x)
  ⊢ P(y)
```

**목표 전술 (추가·확장)**

| 전술                        | 현재 목표                            | 결과                                                                                        |
| --------------------------- | ------------------------------------ | ------------------------------------------------------------------------------------------- |
| `ctx.intro(name=None)`      | $\forall x{:}S.\, A$                 | 목표를 $\Delta, y : S \vdash A[y/x]$로 바꾸고 변수 $y$의 `Term`을 반환                      |
| `ctx.exists(t)`             | $\exists x{:}S.\, A$                 | `t`의 종이 $S$이면 목표를 $A[t/x]$로 바꿈                                                   |
| `ctx.obtain(f, names=None)` | 임의의 $C$, $f : \exists x{:}S.\, A$ | 목표를 $\Delta, y : S;\ \Gamma, h : A[y/x] \vdash C$로 바꾸고 (`Term` $y$, `Fact` $h$) 반환 |

- `intro`는 목표가 함의이면 기존과 같이 가정을, 전칭이면 변수를 도입한다.
- 변수 이름을 주지 않으면 바인더의 표시 이름을 쓰고, 그 이름이 이 증명에서 이미 쓰였거나 목표의 명제나 가정에서 다른 종의 변수 이름으로 쓰이고 있으면 결정적 규칙(이름 끝의 숫자를 떼고 가장 작은 양의 정수를 붙임)으로 신선한 이름을 만든다. 후자는 한 명제에서 같은 이름이 두 종으로 쓰이지 않게 하기 위한 것이다 ([12.3](#123-변수-항-양화사)). 한 증명 안에서 도입하는 변수 이름은 모두 달라야 한다 ([6.2](#62-가정-이름)과 같은 규칙). 변수와 가정은 서로 다른 이름 공간이다.
- `obtain`의 `names`는 `(변수 이름, 가정 이름)` 쌍이다.

**전방 추론 연산 (추가)**

| 연산                  | 인자                                                     | 결과                          |
| --------------------- | -------------------------------------------------------- | ----------------------------- |
| `ctx.spec(f, *terms)` | $f : \forall x_1 \ldots x_n.\, A$, 항 $t_1, \ldots, t_n$ | $A[t_1/x_1, \ldots, t_n/x_n]$ |

- 목표 전술과 전방 추론 연산에 주는 항과 명제(`exists`, `spec`, `have`, `or_inl`, `absurd` 등의 인자)는 현재 목표의 변수 문맥에서 적격해야 한다. 문맥에 없는 변수를 쓰면 `ScopeError`, 종이 맞지 않으면 `TacticError`를 일으켜야 한다.
- `Fact`와 `intro`/`obtain`이 반환한 변수 `Term`은 만들어진 문맥의 변수와 가정에 의존한다. [6.1](#61-개념)의 범위 규칙은 변수에도 적용된다.

**스키마 치환.** `ctx.thm(decl, subst)`의 `subst`는 L0의 형식에 더해, `PredicateSymbol`을 키로 하고 `(변수 목록, 명제)` 쌍을 값으로 가질 수 있다.

```python
ctx.thm(all_and_left, {P: ([z], Even(z)), Q: ([z], Falsehood)})
```

- 변수 목록의 길이와 종은 키의 `sorts`와 같아야 하며, 그렇지 않으면 `TacticError`를 일으켜야 한다. 명제는 현재 변수 문맥과 이 변수들에서 적격해야 한다.

### 12.6. Elaboration

[7.1](#71-대응-규칙)에 다음을 더한다.

| DSL 연산                 | 생성되는 규칙 적용                              |
| ------------------------ | ----------------------------------------------- |
| `intro` (전칭)           | $\forall\mathrm{I}$ (종)                        |
| `spec` ($n$개 항)        | $\forall\mathrm{E}$를 $n$번                     |
| `exists`                 | $\exists\mathrm{I}$ (술어, 증인)                |
| `obtain`                 | $\exists\mathrm{E}$ (가정 이름)                 |
| `thm` (술어 스키마 치환) | $\mathrm{Thm}$/$\mathrm{Ax}$ (`params` 객체 값) |

- Elaborator는 이름 기반 `Prop`을 kernel-spec §13의 de Bruijn 인코딩으로 변환한다. 같은 `Prop`은 항상 같은 인코딩으로 변환되어야 한다.
- 번들의 `fragment`는 환경에 종이나 상수 선언이 하나라도 있으면 `"L1"`, 아니면 `"L0"`이다. 양화사와 인자 있는 스키마 변수는 종을 필요로 하고, 인자 없는 상수(예: `thy.const("p", [], Prop)`)는 종 없이도 L1 구성 요소이므로, 이는 환경에 L1 구성 요소가 있는지와 같다. 따라서 L0만 쓰는 Theory의 인증서와 해시는 바뀌지 않는다.
- 종과 상수 선언은 `CheckReport.results`에 포함하지 않는다. 결과는 정리만 보고하며, 커널이 거부한 종·상수는 `CheckReport.rejected`에 보고한다 ([5.6](#56-검증)).

### 12.7. 예제

예제는 비규범적이다.

```python
from axiomweave import Exists, ForAll, Prop, Theory, Var

thy = Theory("demo.fol")
U = thy.sort("U")
a = thy.const("a", [], U)
Even = thy.const("Even", [U], Prop)
P, Q = Prop.symbol("P", U), Prop.symbol("Q", U)
x = Var("x", U)


@thy.theorem
def all_and_left() -> Prop:
    return ForAll(x, P(x) & Q(x)) >> ForAll(x, P(x))


@thy.proof(all_and_left)
def _(ctx):
    h = ctx.intro()
    y = ctx.intro()                       # y : U
    ctx.exact(ctx.and_left(ctx.spec(h, y)))


@thy.theorem
def even_witness() -> Prop:
    return Even(a) >> Exists(x, Even(x))


@thy.proof(even_witness)
def _(ctx):
    h = ctx.intro()
    ctx.exists(a)                         # 목표: Even(a)
    ctx.exact(h)


@thy.theorem
def ex_not_all_not() -> Prop:
    return Exists(x, P(x)) >> ~ForAll(x, ~P(x))


@thy.proof(ex_not_all_not)
def _(ctx):
    h1 = ctx.intro()
    h2 = ctx.intro()
    y, hy = ctx.obtain(h1)                # y : U, hy : P(y)
    ctx.exact(ctx.mp(ctx.spec(h2, y), hy))
```

| 오류 예                                                                   | 결과                                |
| ------------------------------------------------------------------------- | ----------------------------------- |
| `@thy.theorem`이 `Even(x)`를 반환 (자유 변수)                             | `DeclarationError`                  |
| `Even(Prop.symbol("R"))`                                                  | `AxwTypeError` (`Term`이 아닌 인자) |
| `split` 뒤 첫 번째 목표에서 `obtain`한 `y`나 `hy`를 두 번째 목표에서 사용 | `ScopeError`                        |
| 목표가 $\exists x{:}U.\, A$일 때 종이 다른 항으로 `ctx.exists(t)`         | `TacticError`                       |

## 13. 단편 L2 DSL

> **상태:** 확정 · 구현됨 (`axiomweave.core.expressions`, `axiomweave.language`). 이 절은 [logic-spec.md §13](logic-spec.md#13-단편-l2-등식)의 등식을 Python DSL로 표현하는 방법을 정의한다. 커널 인코딩은 [kernel-spec.md §14](kernel-spec.md#14-단편-l2-인코딩과-검사)를 따른다. 이 절에서 정하지 않은 사항은 §12를 따른다.

### 13.1. 설계 결정 요약

| 항목          | 결정                                                                                                                                               |
| ------------- | -------------------------------------------------------------------------------------------------------------------------------------------------- |
| 등식 생성     | `Eq(t, u)`. 두 인자는 같은 종의 `Term`이어야 한다.                                                                                                 |
| `Term`의 `==` | 구조적 동일성(`bool`)을 유지한다. 수학적 등식은 `Eq()`로만 만든다 (§2의 `Prop`의 `==`와 같은 원칙).                                                |
| 연산자        | `Term`에 `==`/`!=` 외의 비교 연산자를 정의하지 않는다. `Ne(t, u)`는 `~Eq(t, u)`의 축약이다.                                                        |
| 전술          | 목표 전술 `rfl`, `rewrite`와 전방 추론 연산 `refl`, `symm`, `trans`, `congr`, `subst`를 둔다.                                                      |
| 생성되는 규칙 | 모든 전술은 $=\mathrm{I}$와 $=\mathrm{E}$(그리고 기존 규칙)만 생성한다. 대칭 등은 [logic-spec.md §13.5](logic-spec.md#135-파생-규칙)처럼 전개한다. |
| 출현 위치     | `rewrite`, `subst`는 항 $t$의 모든 자유 출현을 바꾼다. 일부만 바꾸려면 `subst`에 동기를 직접 준다.                                                 |

### 13.2. 등식 명제

```python
from axiomweave import Eq, ForAll, Ne, Prop, Theory, Var

thy = Theory("demo.eq")
U = thy.sort("U")
f = thy.const("f", [U], U)
x, y = Var("x", U), Var("y", U)

ForAll([x, y], Eq(x, y) >> Eq(f(x), f(y)))
```

| API        | 의미                                           |
| ---------- | ---------------------------------------------- |
| `Eq(t, u)` | $t = u$. `t.sort != u.sort`이면 `AxwTypeError` |
| `Ne(t, u)` | $\lnot(t = u)$, 즉 $(t = u) \to \bot$          |

- `str(Eq(t, u))`는 `t = u`이다. `=`의 우선순위는 술어 적용과 같다 (괄호가 필요 없다).
- `Eq`의 인자가 `Term`이 아니면 (예: `Prop`) `AxwTypeError`를 일으켜야 한다.

### 13.3. 전술

**목표 전술**

| 전술                            | 현재 목표               | 결과                                                                                          |
| ------------------------------- | ----------------------- | --------------------------------------------------------------------------------------------- |
| `ctx.rfl()`                     | $t = t$                 | 목표를 닫음                                                                                   |
| `ctx.rewrite(f, reverse=False)` | 임의의 $G$, $f : t = u$ | $G$의 $t$의 자유 출현을 모두 $u$로 바꾼 목표 $G'$로 바꿈. `reverse=True`이면 $u$를 $t$로 바꿈 |

- `rewrite`할 항이 목표에 자유롭게 나타나지 않으면 `TacticError`를 일으켜야 한다.
- `rewrite`는 새 목표 $G'$의 증명으로부터 $G$를 얻으므로, 방향을 맞추기 위해 대칭을 한 번 전개한다 ([13.4](#134-elaboration)).

**전방 추론 연산**

| 연산                           | 인자                           | 결과                        |
| ------------------------------ | ------------------------------ | --------------------------- |
| `ctx.refl(t)`                  | 항 $t$                         | $t = t$                     |
| `ctx.symm(f)`                  | $f : t = u$                    | $u = t$                     |
| `ctx.trans(f, g)`              | $f : t = u$, $g : u = v$       | $t = v$                     |
| `ctx.congr(f, (x, s))`         | $f : t = u$, 변수 $x$와 항 $s$ | $s[t/x] = s[u/x]$           |
| `ctx.subst(f, g, motive=None)` | $f : t = u$, $g : A$           | $A$의 $t$를 $u$로 바꾼 명제 |

- `subst`에 `motive=(x, A)`를 주면 $g$는 $A[t/x]$를 증명해야 하며, 결과는 $A[u/x]$이다. 주지 않으면 $g$의 명제에서 $t$의 모든 자유 출현을 새 변수로 추상한 것을 동기로 쓴다.
- `trans`에서 $f$의 오른쪽과 $g$의 왼쪽이 같지 않으면, `congr`에서 `x`가 변수가 아니거나 `s`와 종이 맞지 않으면 `TacticError`를 일으켜야 한다.
- 인자 항과 동기는 [12.5](#125-증명-문맥의-확장)의 범위 규칙을 따른다.

**자유 출현.** 명제 $A$에서 항 $t$의 자유 출현은 $A$의 부분 항 중 $t$와 같고, 그 위치에서 $t$의 자유 변수가 어느 바인더에도 속박되지 않은 것이다. 추상은 그 위치들을 바인더에 속박되지 않는 새 변수로 바꾼다.

### 13.4. Elaboration

[12.6](#126-elaboration)에 다음을 더한다.

| DSL 연산      | 생성되는 규칙 적용                                                                       |
| ------------- | ---------------------------------------------------------------------------------------- |
| `rfl`, `refl` | $=\mathrm{I}$                                                                            |
| `symm`        | $=\mathrm{E}$ (동기 $\lambda z.\, z = t$, $f$, $=\mathrm{I}\ t$)                         |
| `trans`       | $=\mathrm{E}$ (동기 $\lambda z.\, t = z$, $g$, $f$)                                      |
| `congr`       | $=\mathrm{E}$ (동기 $\lambda z.\, s[t/x] = s[z/x]$, $f$, $=\mathrm{I}\ s[t/x]$)          |
| `subst`       | $=\mathrm{E}$ (동기, $f$, $g$)                                                           |
| `rewrite`     | $=\mathrm{E}$ (동기 $G$의 추상, `symm` $f$, 새 목표). `reverse=True`이면 `symm` 없이 $f$ |

- 번들의 `fragment`는 환경의 명제나 도출에 등식(`eq`, `eq_refl`, `eq_e`)이 하나라도 있으면 `"L2"`이고, 그렇지 않으면 [12.6](#126-elaboration)의 규칙을 따른다. 따라서 등식을 쓰지 않는 L1 Theory의 인증서는 바뀌지 않는다.

### 13.5. 예제

예제는 비규범적이다.

```python
from axiomweave import Eq, ForAll, Prop, Theory, Var

thy = Theory("demo.eq")
U = thy.sort("U")
f = thy.const("f", [U], U)
Even = thy.const("Even", [U], Prop)
x, y, z = Var("x", U), Var("y", U), Var("z", U)


@thy.theorem
def eq_symm() -> Prop:
    return ForAll([x, y], Eq(x, y) >> Eq(y, x))


@thy.proof(eq_symm)
def _(ctx):
    ctx.intro()
    ctx.intro()
    h = ctx.intro()
    ctx.exact(ctx.symm(h))


@thy.theorem
def even_congr() -> Prop:
    return ForAll([x, y], Eq(x, y) >> (Even(f(x)) >> Even(f(y))))


@thy.proof(even_congr)
def _(ctx):
    ctx.intro()
    ctx.intro()
    h = ctx.intro()
    he = ctx.intro()
    ctx.rewrite(h, reverse=True)     # 목표: Even(f(x))
    ctx.exact(he)


@thy.theorem
def eq_trans() -> Prop:
    return ForAll([x, y, z], Eq(x, y) >> (Eq(y, z) >> Eq(x, z)))


@thy.proof(eq_trans)
def _(ctx):
    ctx.intro(); ctx.intro(); ctx.intro()
    h1 = ctx.intro()
    h2 = ctx.intro()
    ctx.exact(ctx.trans(h1, h2))
```

| 오류 예                                  | 결과           |
| ---------------------------------------- | -------------- |
| 종이 다른 두 항으로 `Eq(a, b)`           | `AxwTypeError` |
| `Eq(Prop.symbol("P"), Prop.symbol("Q"))` | `AxwTypeError` |
| 목표가 $f(a) = a$일 때 `ctx.rfl()`       | `TacticError`  |
| 목표에 없는 항으로 `ctx.rewrite(h)`      | `TacticError`  |
| `ctx.trans(f, g)`에서 가운데 항이 다름   | `TacticError`  |

## 14. 단계 L3 DSL: 자연수

> **상태:** 확정 · 구현됨 (`axiomweave.lib.arithmetic.peano`, `ctx.induction`). 이 절은 [logic-spec.md §14](logic-spec.md#14-단계-l3-자연수와-귀납)의 표준 산술 Theory를 Python DSL로 제공하는 방법을 정의한다. 이 절에서 정하지 않은 사항은 §13을 따른다.

### 14.1. 설계 결정 요약

| 항목            | 결정                                                                                                     |
| --------------- | -------------------------------------------------------------------------------------------------------- |
| 제공 위치       | 표준 Theory `arith`를 `axiomweave.lib.arithmetic.peano` 모듈로 제공한다 (§10의 표준 Theory와 같은 방식). |
| 산술 표기       | 연산자를 오버로드하지 않는다. `add(m, n)`, `mul(m, n)`, `succ(n)`, `zero`를 쓴다.                        |
| 수 표기         | `numeral(k)`는 $S^k(0)$을 만든다. 커널에는 수 리터럴이 없다.                                             |
| 귀납 전술       | `ctx.induction()`은 `arith.induction` 공리의 인스턴스로 Elaboration된다. 새 커널 규칙을 만들지 않는다.   |
| 라이브러리 정리 | `arith`는 공리 외에 덧셈의 기본 정리를 증명하여 제공한다 ([14.3](#143-표준-theory-arith)).               |

### 14.2. 사용

```python
from axiomweave import Eq, ForAll, Prop, Theory, Var
from axiomweave.lib.arithmetic.peano import Nat, add, arith, numeral, succ, zero

thy = Theory("demo.nat", imports=[arith])
n = Var("n", Nat)


@thy.theorem
def zero_add_example() -> Prop:
    return ForAll(n, Eq(add(zero, n), n))
```

- 산술 공리와 정리를 쓰는 Theory는 `arith`를 가져와야 한다 ([12.2](#122-종과-상수)).
- `numeral(k)`는 `k`가 0 이상의 Python `int`일 때만 허용한다. 그 밖의 값은 `AxwTypeError`이다. `bool`은 허용하지 않는다.

### 14.3. 표준 Theory `arith`

```python
from axiomweave.lib.arithmetic.peano import arith, Nat, zero, succ, add, mul, numeral
```

| 핸들                                                                                                                                               | 종류      | 정규 이름                 | 내용                                                               |
| -------------------------------------------------------------------------------------------------------------------------------------------------- | --------- | ------------------------- | ------------------------------------------------------------------ |
| `Nat`                                                                                                                                              | `Sort`    | `arith.Nat`               |                                                                    |
| `zero`                                                                                                                                             | `Term`    | `arith.zero`              | $0$                                                                |
| `succ`                                                                                                                                             | `Const`   | `arith.succ`              | $S$                                                                |
| `add`, `mul`                                                                                                                                       | `Const`   | `arith.add`, `arith.mul`  | $+$, $\times$                                                      |
| `succ_ne_zero` 등 7개                                                                                                                              | `Axiom`   | `arith.succ_ne_zero` 등   | [logic-spec.md §14.3](logic-spec.md#143-표준-선언)의 공리          |
| `zero_add`                                                                                                                                         | `Theorem` | `arith.zero_add`          | $\forall n.\, 0 + n = n$                                           |
| `succ_add`                                                                                                                                         | `Theorem` | `arith.succ_add`          | $\forall m\, n.\, S(m) + n = S(m + n)$                             |
| `add_comm`                                                                                                                                         | `Theorem` | `arith.add_comm`          | $\forall m\, n.\, m + n = n + m$                                   |
| `add_assoc`                                                                                                                                        | `Theorem` | `arith.add_assoc`         | $\forall k\, m\, n.\, (k + m) + n = k + (m + n)$                   |
| `add_right_comm`, `succ_eq_add_one`, `zero_mul`, `mul_one`, `succ_mul`, `one_mul`, `mul_comm`, `mul_add`, `add_mul`, `mul_assoc`, `mul_right_comm` | `Theorem` | `arith.add_right_comm` 등 | 가환 반환 법칙 ([interop-spec.md §5.5](interop-spec.md#55-재구성)) |

- 선언 순서는 표의 순서(종, 상수, 공리, 정리)이다. 종, 상수, 공리의 이름과 명제는 kernel-spec §15의 표준 해시와 정확히 일치해야 한다.
- 정리는 일반 증명으로 검증되며, 의존 공리 집합에 사용한 `arith.*` 공리가 기록된다. 이 Theory의 정리는 `classical.em`에 의존해서는 안 된다.

### 14.4. 귀납 전술

| 전술                              | 현재 목표                                                                         | 결과                                                                                       |
| --------------------------------- | --------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------ |
| `ctx.induction()`                 | $\forall n{:}\mathit{Nat}.\, A$                                                   | 목표를 $A[0/n]$와 $\forall n{:}\mathit{Nat}.\, A \to A[S(n)/n]$ 두 개로 바꿈 (이 순서)     |
| `ctx.ring()`, `ctx.ring_eq(t, u)` | $t =_{\mathit{Nat}} u$ (다항식 항등식), 또는 `Int`·`Rat`·`Real`의 환 항등식 (§23), `using=h`이면 `h`가 말하는 가환 (반)환의 항등식 (§24.6) | 목표를 닫음 / $t = u$인 `Fact` ([interop-spec.md §5](interop-spec.md#5-sympy-산술-정규화)) |

- 목표가 종 `arith.Nat`에 대한 전칭이 아니면 `TacticError`를 일으켜야 한다.
- 전술은 공리를 정규 이름 `arith.induction`으로 현재 Theory의 환경에서 찾는다. 따라서 라이브러리 모듈이 어떤 경로로 로드되었든 환경에 있는 `arith`를 사용한다. 환경에 없으면 `DeclarationError`를 일으켜야 한다.
- Elaboration: `arith.induction`을 $P \mapsto \lambda n.\, A$로 인스턴스화하는 $\mathrm{Ax}$와 두 번의 $\to\mathrm{E}$이다. $A$에 현재 문맥의 변수가 있어도 된다.
- 귀납 단계 목표는 `intro`로 변수와 귀납 가정을 도입하여 증명한다.

### 14.5. 예제

예제는 비규범적이다.

```python
@arith.proof(zero_add)
def _(ctx):
    ctx.induction()
    with ctx.focus():                      # 0 + 0 = 0
        ctx.exact(ctx.spec(ctx.thm(add_zero), zero))
    with ctx.focus():                      # ∀n. 0 + n = n → 0 + S(n) = S(n)
        n = ctx.intro()
        ih = ctx.intro()
        step = ctx.spec(ctx.thm(add_succ), zero, n)   # 0 + S(n) = S(0 + n)
        ctx.rewrite(step)                  # 목표: S(0 + n) = S(n)
        ctx.rewrite(ih)                    # 목표: S(n) = S(n)
        ctx.rfl()
```

| 오류 예                                                                   | 결과                                      |
| ------------------------------------------------------------------------- | ----------------------------------------- |
| 목표가 $\forall x{:}U.\, A$ ($U \ne \mathit{Nat}$)일 때 `ctx.induction()` | `TacticError`                             |
| `arith`를 가져오지 않은 Theory에서 `ctx.induction()`                      | `DeclarationError` (증명 상태 `REJECTED`) |
| `numeral(-1)`, `numeral(True)`                                            | `AxwTypeError`                            |

### 14.6. 순서

자연수의 순서는 커널 밖의 **축약 표기**로 제공한다. 정의 선언(δ)이 없으므로([specification.md §9](specification.md#9-미결-사항)), 새 상수나 공리를 더하지 않고 파생 연결사([§4.4](#44-축약-표기))처럼 원시 명제를 만드는 함수로 둔다.

```python
from axiomweave.lib.arithmetic.order import order, le, lt, le_trans, le_antisymm
```

| 표기       | 원시 명제                               | 비고                                                                   |
| ---------- | --------------------------------------- | ---------------------------------------------------------------------- |
| `le(m, n)` | $\exists k{:}\mathit{Nat}.\, m + k = n$ | 바인더 이름은 `m`, `n`의 자유 변수와 겹치지 않게 고른다 (`k`, `k1`, …) |
| `lt(m, n)` | `le(S(m), n)`                           |                                                                        |

- 인자의 종이 `arith.Nat`이 아니면 `AxwTypeError`이다. 표시(`str`)와 인증서에는 원시 명제가 나타난다.
- 순서 정리는 Theory `arith.order`(`arith`를 가져옴)에 있다. 공리를 선언하지 않으며, 정리의 의존 공리는 표준 `arith.*` 공리뿐이다.

| 분류      | 핸들                                                  | 명제                                                              |
| --------- | ----------------------------------------------------- | ----------------------------------------------------------------- |
| 보조 산술 | `add_left_cancel`                                     | $a + m = a + n \to m = n$                                         |
|           | `add_eq_self`, `add_eq_zero_right`                    | $m + n = m \to n = 0$, $m + n = 0 \to n = 0$                      |
| 순서      | `le_refl`, `le_zero`, `le_succ`, `le_add`             | $n \le n$, $0 \le n$, $n \le S(n)$, $m \le m + n$                 |
|           | `le_trans`, `le_antisymm`                             | 추이, 반대칭                                                      |
|           | `succ_le_succ`, `le_of_succ_le_succ`, `le_succ_of_le` | $m \le n \leftrightarrow S(m) \le S(n)$, $m \le n \to m \le S(n)$ |
|           | `not_succ_le_zero`                                    | $\lnot\, S(n) \le 0$                                              |
| 엄격 순서 | `lt_irrefl`, `lt_succ`, `not_lt_zero`                 | $\lnot\, n < n$, $n < S(n)$, $\lnot\, n < 0$                      |
|           | `le_of_lt`, `lt_trans`                                | $m < n \to m \le n$, 추이                                         |
|           | `lt_of_lt_of_le`, `lt_of_le_of_lt`                    | $a < b \to b \le c \to a < c$, $a \le b \to b < c \to a < c$      |
| 덧셈      | `add_le_add_left`, `add_le_add_right`                 | $m \le n \to c + m \le c + n$, $m \le n \to m + c \le n + c$      |
| 전순서    | `le_total`                                            | $m \le n \lor n \le m$ (이중 귀납)                                |
|           | `le_lt_or_eq`, `lt_or_ge`                             | $m \le n \to m < n \lor m = n$, $m < n \lor n \le m$              |

- 예제 [examples/arithmetic/order.py](../examples/arithmetic/order.py)는 덧셈의 단조성, 삼분법과 `ctx.prove()`로 찾는 순서 명제를 보여 준다.
- 모든 정리는 직접 쓴 증명으로 검증된다. `le_refl`, `le_succ`처럼 증인(0, 1)이 목표에 나타나지 않는 정리는 자동화로 찾기 어렵다 ([ai-spec.md §6.3](ai-spec.md#63-규칙)의 항 세계).

### 14.7. 곱셈, 나누어떨어짐, 나눗셈

나누어떨어짐은 §14.6의 순서처럼 커널 밖의 **축약 표기**로 제공한다. 나눗셈은 함수 기호(`div`, `mod`)와 정의 공리를 더하지 않고, 몫과 나머지의 **존재와 유일성 정리**로 제공한다. 함수 기호를 쓰면 0으로 나누기의 규약이 필요하고 신뢰 기반(공리)이 늘어나기 때문이다.

```python
from axiomweave.lib.arithmetic.divisibility import divisibility, dvd, dvd_trans, exists_div_mod
```

| 표기        | 원시 명제                                   | 비고                                            |
| ----------- | ------------------------------------------- | ----------------------------------------------- |
| `dvd(m, n)` | $\exists k{:}\mathit{Nat}.\, m \cdot k = n$ | 바인더 이름은 `le`와 같이 고른다 (`k`, `k1`, …) |

- 인자의 종이 `arith.Nat`이 아니면 `AxwTypeError`이다. $0 \mid n$은 $n = 0$일 때만 성립하고, $m \mid 0$은 항상 성립한다.
- 정리는 Theory `arith.divisibility`(`arith.order`를 가져옴)에 있다. 공리를 선언하지 않으며, 정리의 의존 공리는 표준 `arith.*` 공리뿐이다. 증명은 `ring()`(선택 의존성 SymPy)을 쓰지 않는다.

| 분류         | 핸들                                              | 명제                                                                                     |
| ------------ | ------------------------------------------------- | ---------------------------------------------------------------------------------------- |
| 보조 산술    | `add_eq_zero_left`, `add_right_cancel`            | $m + n = 0 \to m = 0$, $m + a = n + a \to m = n$                                         |
|              | `mul_eq_zero`                                     | $m \cdot n = 0 \to m = 0 \lor n = 0$                                                     |
|              | `mul_left_cancel`                                 | $a \ne 0 \to a \cdot m = a \cdot n \to m = n$                                            |
|              | `eq_one_of_mul_eq_one`, `pos_of_ne_zero`          | $m \cdot n = 1 \to m = 1$, $n \ne 0 \to 0 < n$                                           |
| 곱셈과 순서  | `le_mul_succ`, `mul_le_mul_left`                  | $m \le m \cdot S(n)$, $m \le n \to c \cdot m \le c \cdot n$                              |
|              | `le_of_mul_le_mul_left`                           | $c \ne 0 \to c \cdot m \le c \cdot n \to m \le n$                                        |
| 나누어떨어짐 | `dvd_refl`, `dvd_zero`, `one_dvd`                 | $n \mid n$, $n \mid 0$, $1 \mid n$                                                       |
|              | `eq_zero_of_zero_dvd`                             | $0 \mid n \to n = 0$                                                                     |
|              | `dvd_mul_right`, `dvd_mul_left`, `dvd_mul_of_dvd` | $a \mid a \cdot b$, $a \mid b \cdot a$, $a \mid b \to a \mid b \cdot c$                  |
|              | `dvd_trans`, `dvd_antisymm`                       | 추이, 반대칭                                                                             |
|              | `dvd_add`, `dvd_add_right`                        | $a \mid m \to a \mid n \to a \mid m + n$, $a \mid m \to a \mid m + n \to a \mid n$       |
|              | `le_of_dvd`                                       | $n \ne 0 \to m \mid n \to m \le n$                                                       |
| 나눗셈       | `exists_div_mod`                                  | $d \ne 0 \to \exists q\, r.\, d \cdot q + r = n \land r < d$ (변수 순서 $\forall n\, d$) |
|              | `div_mod_unique`                                  | $r_1 < d \to r_2 < d \to d q_1 + r_1 = d q_2 + r_2 \to q_1 = q_2 \land r_1 = r_2$        |
|              | `quot_le_of_mul_add_eq`                           | $r_2 < d \to d q_1 + r_1 = d q_2 + r_2 \to q_1 \le q_2$ (유일성의 보조 정리)             |

- `dvd_add_right`, `dvd_antisymm`은 나누는 수가 0인 경우와 $S(x)$인 경우로 나누어(귀납을 경우 분석으로 사용) 증명한다. 0이 아닌 경우에는 곱셈 소거(`mul_left_cancel`, `le_of_mul_le_mul_left`)를 쓴다.
- 예제 [examples/arithmetic/divisibility.py](../examples/arithmetic/divisibility.py)는 일차 결합의 나누어떨어짐, $n \mid 1 \to n = 1$, 2로 나눈 몫과 나머지의 존재를 보여 준다.

### 14.8. 강한 귀납, 최대공약수, 소수

최대공약수와 소수도 **축약 표기**로 제공한다. 최대공약수는 함수 기호가 아닌 관계이며, 존재는 유클리드 호제법을 강한 귀납으로 증명한 정리이다.

```python
from axiomweave.lib.arithmetic.prime import prime_theory, is_gcd, prime, exists_gcd, prime_dvd_mul
```

| 표기              | 원시 명제                                                                         |
| ----------------- | --------------------------------------------------------------------------------- |
| `is_gcd(g, a, b)` | $g \mid a \land (g \mid b \land \forall d.\, d \mid a \to d \mid b \to d \mid g)$ |
| `prime(p)`        | $2 \le p \land \forall m.\, m \mid p \to m = 1 \lor m = p$                        |

- 바인더 이름은 인자의 자유 변수와 겹치지 않게 고른다 (`d`, `m`, …). 인자의 종이 `arith.Nat`이 아니면 `AxwTypeError`이다.
- 정리는 Theory `arith.prime`(`arith.divisibility`를 가져옴)에 있다. 공리를 선언하지 않으며, 정리의 의존 공리는 표준 `arith.*` 공리뿐이다.

| 분류        | 핸들                                           | 명제                                                                                                                                                             |
| ----------- | ---------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 강한 귀납   | `strong_induction`                             | $(\forall n.\, (\forall m.\, m < n \to P(m)) \to P(n)) \to \forall n.\, P(n)$ (술어 변수 $P$의 스키마, `ctx.thm(strong_induction, {P: ((x,), A)})`로 인스턴스화) |
| 결정 가능성 | `dvd_or_not_dvd`                               | $m \mid n \lor \lnot\, m \mid n$ (나머지로 결정, 배중률 없음)                                                                                                    |
|             | `exists_divisor_or_none`                       | $(\exists m.\, m < k \land 2 \le m \land m \mid n) \lor \forall m.\, m < k \to 2 \le m \to \lnot\, m \mid n$                                                     |
|             | `lt_two_cases`                                 | $m < 2 \to m = 0 \lor m = 1$                                                                                                                                     |
| 최대공약수  | `is_gcd_zero`, `is_gcd_comm`, `is_gcd_unique`  | $\gcd(a, 0) = a$, 대칭, 유일성                                                                                                                                   |
|             | `is_gcd_of_mul_add`, `is_gcd_rem`              | $b q + r = a$일 때 $\gcd(b, r) = g \leftrightarrow \gcd(a, b) = g$ (두 방향)                                                                                     |
|             | `exists_gcd`                                   | $\forall a\, b.\, \exists g.\, \mathrm{is\_gcd}(g, a, b)$                                                                                                        |
|             | `is_gcd_mul_right`                             | $\mathrm{is\_gcd}(g, a, b) \to \mathrm{is\_gcd}(g k, a k, b k)$                                                                                                  |
| 소수        | `not_prime_zero`, `not_prime_one`, `prime_two` | $0$과 $1$은 소수가 아니고 $2$는 소수이다                                                                                                                         |
|             | `exists_prime_dvd`                             | $2 \le n \to \exists p.\, \mathrm{prime}(p) \land p \mid n$                                                                                                      |
|             | `prime_dvd_mul`                                | 유클리드 보조정리: $\mathrm{prime}(p) \to p \mid a b \to p \mid a \lor p \mid b$                                                                                 |
| 무한성      | `exists_common_multiple`                       | $\exists k.\, k \ne 0 \land \forall m.\, 1 \le m \to m \le n \to m \mid k$ ($n!$ 대신)                                                                           |
|             | `exists_prime_gt`                              | $\forall n.\, \exists p.\, n < p \land \mathrm{prime}(p)$                                                                                                        |

- **배중률을 쓰지 않는다.** "n이 소수이거나 진약수가 있다"는 `dvd_or_not_dvd`와 유계 탐색 `exists_divisor_or_none`으로 결정한다.
- **유클리드 보조정리는 베주 항등식 없이 증명한다.** 자연수에는 뺄셈이 없어 베주 항등식이 $p x = a y + 1$ 또는 $a y = p x + 1$의 두 꼴로 갈라지므로, 대신 $\gcd(p, a)$가 $1$ 또는 $p$임과 `is_gcd_mul_right`($\gcd(p b, a b) = b$)를 쓴다.
- **소수의 무한성은 팩토리얼 없이 증명한다.** 곱셈 외의 함수 기호를 더하지 않으므로, $1..n$의 공배수 $k \ne 0$의 존재(`exists_common_multiple`, 귀납으로 $k \cdot S(n)$)를 쓴다. $k + 1$의 소인수 $p$가 $p \le n$이면 $p \mid k$와 $p \mid k + 1$에서 $p \mid 1$이 되어 $2 \le p$에 모순이다.
- 예제 [examples/arithmetic/prime.py](../examples/arithmetic/prime.py)는 $p \mid a^2 \to p \mid a$, $\gcd(12, 18)$의 존재, $\gcd(4, 6) \le 4$, 100보다 큰 소수의 존재를 보여 준다.

### 14.9. 계산 전술

닫힌 자연수 항의 값을 계산하여 증명하는 전술이다. 새 커널 규칙이나 공리 없이 기존 전술과 표준 `arith` 공리로 도출을 만들며, 커널이 모든 단계를 검사한다.

**닫힌 항과 값.** `arith.zero`, `arith.succ`, `arith.add`, `arith.mul`만으로 만든 항(변수 없음)을 닫힌 항이라 하고, 그 값 $v(t)$를 자연수로 계산한다. $\underline{n}$은 수사 $S^n(0)$이다 (`numeral(n)`).

**결정 가능 명제 $D$.** 다음 문법의 닫힌 명제이다. $t, u, a, b$는 닫힌 항이고 $k$는 묶인 `Nat` 변수이다.

$$D ::= \bot \mid t = u \mid D \land D \mid D \lor D \mid D \to D \mid \exists k.\, a + k = b \mid \exists k.\, a \cdot k = b$$

- $\lnot D$, $t \ne u$, $\top$은 $\to$의 경우이다. 마지막 두 꼴은 축약 표기 `le(a, b)`, `lt(a, b)`(§14.6)와 `dvd(a, b)`(§14.7)이다. 진릿값은 값으로 정한다: $a \le b$는 $v(a) \le v(b)$, $a \mid b$는 $v(b)$가 $v(a)$의 배수(0은 0만 나눈다)일 때 참이다.

| 전술                    | 동작                                                                                                              |
| ----------------------- | ----------------------------------------------------------------------------------------------------------------- |
| `ctx.eval_num(t)`       | 닫힌 항 $t$에 대해 $t = \underline{v(t)}$를 증명한 Fact를 돌려준다.                                               |
| `ctx.norm_num()`        | 목표 $t = u$ 또는 $t \ne u$($t, u$ 닫힌 항)가 참이면 닫는다.                                                      |
| `ctx.decide()`          | 목표가 $D$에 속하고 참이면 닫는다. 그렇지 않으면 문맥에서 $D$에 속하고 거짓인 가정을 찾아 그것을 반박하여 닫는다. |
| `ctx.interval_cases(h)` | 아래 참조.                                                                                                        |

- `norm_num`과 `decide`는 실패하면(거짓, $D$ 밖, 한도 초과) `TacticError`를 내며 증명 상태를 바꾸지 않는다.
- **값 한도:** 계산 중 나타나는 모든 값은 `MAX_NUMERAL` = 32 이하여야 한다. 도출의 크기와 깊이는 값에 따라 커진다. 값 63의 반박은 압축 JSON으로 약 0.3 MB, 중첩 깊이 약 200이었으나 들여쓴 JSON(M12b까지의 `thy.export`)으로는 약 20 MB였고, 32에서는 약 3 MB였다. 어느 경우나 커널의 중첩 깊이 한도([kernel-spec.md §8.5](kernel-spec.md#85-자원-제한), 512) 안에 있다.
- **도출:** 값 계산은 `add_zero`, `add_succ`, `mul_zero`, `mul_succ`로 $t = \underline{v(t)}$를 만들고, 값이 다른 두 수사의 등식은 `succ_inj`를 반복한 뒤 `succ_ne_zero`로 반박한다. $\underline{a} + k = \underline{b}$ ($a > b$)는 `arith`의 정리 `zero_add`, `succ_add`로 $S^a(k) = \underline{b}$로 바꿔 반박한다. $\underline{a} \cdot k = \underline{b}$ ($a \nmid b$)는 $\forall k.\, \lnot(\underline{a} \cdot k = \underline{b})$를 `induction`으로 증명하여 반박한다 ($b$에 대한 메타 수준의 재귀). 의존 공리는 표준 `arith.*` 공리뿐이다. 필요한 선언은 목표를 바꾸기 전에 모두 찾으므로, `arith`가 환경에 없으면 증명 상태를 바꾸지 않고 `TacticError`를 낸다.

**`ctx.interval_cases(h)`.** `h`가 `le(x, t)` 또는 `lt(x, t)`의 Fact이고 $x$가 현재 목표의 변수, $t$가 닫힌 항일 때, 현재 목표를 $x$의 가능한 값마다 하나씩 나눈다.

- `le`이면 $n = v(t)$에 대해 $x = 0, 1, \dots, n$의 $n + 1$개, `lt`이면 $x = 0, \dots, n - 1$의 $n$개 목표를 이 순서로 만든다. `lt`이고 $n = 0$이면 목표를 닫는다.
- $i$번째 목표에는 가정 $x = \underline{i}$가 더해지고, $x$를 담은 문맥의 가정마다 $x$를 $\underline{i}$로 바꾼 사본이 더해지며, 목표 명제의 $x$도 $\underline{i}$로 바뀐다. 원래 가정과 변수 $x$는 남는다.
- 경우의 분해는 `arith.order`의 `le_lt_or_eq`, `le_of_succ_le_succ`, `le_antisymm`, `le_zero`(`lt`이고 $n = 0$이면 `not_succ_le_zero`)로 증명한다. 이 정리들이 환경에 없으면 `TacticError`이다.
- 경우의 수는 `MAX_CASES` = 16 이하여야 한다. 분해의 증명은 경우의 수에 대해 세제곱으로 커진다.
- 분해에 쓴 중간 가정($x = 0 \lor \dots$ 꼴)도 문맥에 남으며, 이 가정들의 사본은 만들지 않는다.
- 반환값은 만든 목표의 수이다.

```python
@thy.proof(divisors_of_two)             # ∀m. m ∣ 2 → m = 1 ∨ m = 2
def _(ctx):
    m = ctx.intro()
    h = ctx.intro()
    two_ne_zero = ctx.have(Ne(two, zero))
    with ctx.focus():
        ctx.decide()
    bound = ctx.mp(ctx.mp(ctx.spec(ctx.thm(le_of_dvd), m, two), two_ne_zero), h)  # m ≤ 2
    for _ in range(ctx.interval_cases(bound)):   # m = 0, 1, 2
        with ctx.focus():
            ctx.decide()   # m = 0: h의 사본 0 ∣ 2가 거짓, m = 1, 2: 목표가 참
```

### 14.10. 재귀로 정의한 함수

Theory `arith.function`(`arith.prime`을 가져옴)은 §17의 원시 재귀 정의로 팩토리얼과 거듭제곱을 도입한다. 새 상수나 공리를 선언하지 않으며, 정리의 의존 공리는 표준 `arith.*` 공리뿐이다 (정의의 참조가 7개 모두에 의존한다, logic-spec §17.2).

```python
from axiomweave.lib.arithmetic.functions import function, fact, power, dvd_fact, exists_prime_gt_fact
```

| 정의                                           | 정의 등식                               |
| ---------------------------------------------- | --------------------------------------- |
| `fact(n)`                                      | $0! = 1$, $(n + 1)! = (n + 1) \cdot n!$ |
| `power(m, n)` (커널 이름 `arith.function.pow`) | $m^0 = 1$, $m^{n+1} = m^n \cdot m$      |

| 분류      | 핸들                                             | 명제                                                                                                                 |
| --------- | ------------------------------------------------ | -------------------------------------------------------------------------------------------------------------------- |
| 정의 등식 | `fact_zero`, `fact_succ`, `pow_zero`, `pow_succ` | 위 표의 등식을 정리로 다시 쓴 것                                                                                     |
| 팩토리얼  | `fact_ne_zero`                                   | $n! \ne 0$                                                                                                           |
|           | `dvd_fact`                                       | $1 \le m \to m \le n \to m \mid n!$                                                                                  |
|           | `exists_prime_gt_fact`                           | $\forall n.\, \exists p.\, n < p \land \mathrm{prime}(p)$ ($n! + 1$의 소인수, §14.8의 `exists_prime_gt`와 같은 명제) |
| 거듭제곱  | `pow_one`, `pow_add`                             | $m^1 = m$, $m^{a+b} = m^a \cdot m^b$                                                                                 |

- 예제 [examples/arithmetic/functions.py](../examples/arithmetic/functions.py)는 정의 등식으로 $3! = 6$과 $2^3 = 8$을 계산한다.

### 14.11. 뺄셈, 경우 함수, 나머지

Theory `arith.mod`(`arith.divisibility`를 가져옴)는 조건에 따라 값을 고르는 함수를 산술만으로 정의한다. 커널의 원시 재귀는 매개변수를 바꾸지 못하므로(logic-spec §17.1), 유클리드 호제법처럼 인자가 바뀌는 계산은 이 함수들로 경우를 나누고 유계 탐색으로 쓴다 (§14.12). 모든 정리의 의존 공리는 표준 `arith.*` 공리뿐이다.

```python
from axiomweave.lib.arithmetic.modular import mod_theory, sub, ite, mod, div, div_mod_spec
```

| 정의                       | 정의 등식                                                                               | 뜻                               |
| -------------------------- | --------------------------------------------------------------------------------------- | -------------------------------- |
| `pred(n)`                  | $\mathrm{pred}(0) = 0$, $\mathrm{pred}(S n) = n$                                        | 앞수                             |
| `sub(m, n)`                | $m \mathbin{\dot-} 0 = m$, $m \mathbin{\dot-} S n = \mathrm{pred}(m \mathbin{\dot-} n)$ | 절단 뺄셈 ($m < n$이면 0)        |
| `sg(n)`                    | $\mathrm{sg}(0) = 0$, $\mathrm{sg}(S n) = 1$                                            | 부호                             |
| `ite(c, x, y)`             | $\mathrm{sg}(c) \cdot x + (1 \mathbin{\dot-} \mathrm{sg}(c)) \cdot y$                   | $c \ne 0$이면 $x$, 아니면 $y$    |
| `dist(x, y)`               | $(x \mathbin{\dot-} y) + (y \mathbin{\dot-} x)$                                         | 거리                             |
| `eqb(x, y)`                | $1 \mathbin{\dot-} \mathrm{sg}(\mathrm{dist}(x, y))$                                    | 같으면 1, 다르면 0               |
| `modr(b, n)`, `divr(b, n)` | $n$에 대한 재귀: 나머지를 하나씩 늘리다 $b$에 닿으면 0으로 돌리고 몫을 하나 늘린다      | 보조 정의                        |
| `mod(n, b)`, `div(n, b)`   | `modr(b, n)`, `divr(b, n)` (인자 순서를 바꾼 명시 정의)                                 | 나머지, 몫 ($b = 0$이면 $n$과 0) |
| `dvdb(d, a)`               | $\mathrm{eqb}(a \bmod d, 0)$                                                            | $d \mid a$이면 1, 아니면 0       |

| 분류         | 핸들                                                                                                                       | 명제                                                                                                                                      |
| ------------ | -------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------- |
| 정의 등식    | `pred_zero`, `pred_succ`, `sub_zero`, `sub_succ`, `sg_zero`, `sg_succ`, `modr_zero`, `modr_succ`, `divr_zero`, `divr_succ` | 원시 재귀 정의의 등식                                                                                                                     |
| 뺄셈         | `zero_sub`, `succ_sub_succ`, `sub_self`, `add_sub_cancel`, `add_sub_cancel_left`, `sub_self_add`                           | $0 \mathbin{\dot-} n = 0$, $S m \mathbin{\dot-} S n = m \mathbin{\dot-} n$, $n \mathbin{\dot-} n = 0$, $(m + n) \mathbin{\dot-} n = m$ 등 |
|              | `sub_add_cancel`, `sub_eq_zero_of_le`, `le_of_sub_eq_zero`, `sub_le`                                                       | $n \le m \to (m \mathbin{\dot-} n) + n = m$, $m \le n \leftrightarrow m \mathbin{\dot-} n = 0$, $m \mathbin{\dot-} n \le m$               |
| 경우와 판정  | `ite_zero`, `ite_succ`, `ite_of_ne_zero`                                                                                   | $\mathrm{ite}(0, x, y) = y$, $c \ne 0 \to \mathrm{ite}(c, x, y) = x$                                                                      |
|              | `dist_self`, `eq_of_dist_eq_zero`, `eqb_self`, `eqb_of_eq`, `eqb_of_ne`                                                    | $x = y \to \mathrm{eqb}(x, y) = 1$, $x \ne y \to \mathrm{eqb}(x, y) = 0$                                                                  |
| 나머지와 몫  | `div_step`, `divr_modr_spec`                                                                                               | 나눗셈의 귀납 단계와 보조 정의의 성질                                                                                                     |
|              | `div_mod_spec`, `div_add_mod`, `mod_lt`                                                                                    | $b \ne 0 \to b \cdot (n \operatorname{div} b) + n \bmod b = n \land n \bmod b < b$                                                        |
|              | `mod_unique`                                                                                                               | $r < b \to b q + r = n \to n \bmod b = r \land n \operatorname{div} b = q$                                                                |
|              | `mod_zero_right`, `div_zero_right`, `mod_zero_left`, `mod_of_lt`, `mod_self`, `mod_add_mul`                                | $n \bmod 0 = n$, $n < b \to n \bmod b = n$, $(a + b k) \bmod b = a \bmod b$ 등                                                            |
|              | `eq_zero_or_pos`                                                                                                           | $n = 0 \lor 0 < n$                                                                                                                        |
| 나누어떨어짐 | `dvd_of_mod_eq_zero`, `mod_eq_zero_of_dvd`                                                                                 | $d \mid a \leftrightarrow a \bmod d = 0$ ($d = 0$ 포함)                                                                                   |
|              | `dvdb_of_dvd`, `dvdb_of_not_dvd`                                                                                           | $d \mid a \to \mathrm{dvdb}(d, a) = 1$, $\lnot\, d \mid a \to \mathrm{dvdb}(d, a) = 0$                                                    |

- 증명의 다항식 등식은 `ring`의 정규화기([interop-spec.md §5.5](interop-spec.md))를 직접 써서 닫는다. 정규화기는 SymPy를 쓰지 않으므로 라이브러리는 선택 의존성 없이 검증된다.

### 14.12. 함수로서의 최대공약수

Theory `arith.gcd`(`arith.mod`, `arith.prime`을 가져옴)는 최대공약수를 함수로 정의한다. 유클리드 호제법은 재귀 호출에서 인자가 바뀌므로 커널의 원시 재귀로 쓸 수 없어, **유계 탐색**으로 정의하고 호제법은 정리로 증명한다.

| 정의                        | 정의 등식                                                                                                                                                                                                           |
| --------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `gmax(a, b, n)`             | $\mathrm{gmax}(a, b, 0) = 0$, $\mathrm{gmax}(a, b, S n) = \mathrm{ite}(\mathrm{dvdb}(S n, a) \cdot \mathrm{dvdb}(S n, b),\ S n,\ \mathrm{gmax}(a, b, n))$ — $a$, $b$를 함께 나누는 $n$ 이하의 가장 큰 수 (없으면 0) |
| `gcd(a, b)`                 | $\mathrm{gmax}(a, b, a + b)$                                                                                                                                                                                        |
| `coprime(a, b)` (축약 표기) | $\gcd(a, b) = 1$                                                                                                                                                                                                    |

| 분류       | 핸들                                                                                                    | 명제                                                                                                                                              |
| ---------- | ------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------- |
| 탐색       | `gmax_zero`, `gmax_succ`, `gmax_succ_of_dvd`, `gmax_succ_of_not_dvd_left`, `gmax_succ_of_not_dvd_right` | 정의 등식과 두 경우의 값                                                                                                                          |
|            | `gmax_dvd`, `le_gmax`                                                                                   | $1 \le n \to \mathrm{gmax} \mid a \land \mathrm{gmax} \mid b$, 공약수 $1 \le d \le n$은 $d \le \mathrm{gmax}$                                     |
| 최대공약수 | `gcd_spec`                                                                                              | $\mathrm{is\_gcd}(\gcd(a, b), a, b)$ (§14.8의 관계와 일치)                                                                                        |
|            | `gcd_dvd_left`, `gcd_dvd_right`, `dvd_gcd`                                                              | $\gcd \mid a$, $\gcd \mid b$, $d \mid a \to d \mid b \to d \mid \gcd(a, b)$                                                                       |
|            | `gcd_comm`, `gcd_zero_right`, `gcd_zero_left`, `gcd_self`, `gcd_one_left`, `gcd_one_right`              | 대칭과 특수값                                                                                                                                     |
|            | `gcd_mul_right`, `gcd_rec`, `gcd_eq_zero`, `gcd_le_left`                                                | $\gcd(a k, b k) = \gcd(a, b) k$, $b \ne 0 \to \gcd(a, b) = \gcd(b, a \bmod b)$ (호제법), $\gcd = 0 \to a = b = 0$, $a \ne 0 \to \gcd(a, b) \le a$ |
| 서로소     | `coprime_comm`, `coprime_one_left`, `coprime_of_prime`                                                  | $\mathrm{prime}(p) \to \lnot\, p \mid a \to \gcd(p, a) = 1$                                                                                       |

- `gcd_spec`의 증명: $a + b = 0$이면 둘 다 0이다. 그렇지 않으면 `exists_gcd`의 $g$와 탐색 결과 $G$가 $G \mid g$이고(최대성), $g \le a + b$라서 $g \le G$이므로(탐색) $G = g$이다.
- 구체적인 값은 `gcd_rec`와 `mod_unique`로 계산한다 (예: $\gcd(12, 18) = \gcd(18, 12) = \gcd(12, 6) = \gcd(6, 0) = 6$).

### 14.13. 합동식

Theory `arith.congruence`(`arith.mod`, `arith.function`을 가져옴)는 합동을 축약 표기로 다룬다.

| 표기            | 원시 명제                                                           |
| --------------- | ------------------------------------------------------------------- |
| `cong(a, b, n)` | $a \bmod n = b \bmod n$ ($a \equiv b \pmod n$; $n = 0$이면 $a = b$) |

| 분류   | 핸들                                                                                        | 명제                                                                                |
| ------ | ------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------- |
| 나머지 | `div_add_mod_any`                                                                           | $n \cdot (a \operatorname{div} n) + a \bmod n = a$ (모든 $n$, $n = 0$ 포함)         |
|        | `mod_mod`, `mod_add_mod_left`, `mod_add_mod_right`, `mod_mul_mod_left`, `mod_mul_mod_right` | $(a \bmod n) \bmod n = a \bmod n$, $((a \bmod n) + b) \bmod n = (a + b) \bmod n$ 등 |
| 합동   | `cong_refl`, `cong_symm`, `cong_trans`                                                      | 동치 관계                                                                           |
|        | `cong_mod`, `cong_add_mul`                                                                  | $a \bmod n \equiv a$, $a + n k \equiv a$                                            |
|        | `cong_zero_of_dvd`, `dvd_of_cong_zero`                                                      | $n \mid a \leftrightarrow a \equiv 0 \pmod n$                                       |
|        | `cong_add`, `cong_mul`, `cong_add_right`, `cong_mul_right`, `cong_pow`                      | 덧셈, 곱셈, 거듭제곱과의 호환                                                       |

- `div_add_mod_any` 덕분에 모든 법칙이 $n$에 대한 경우 분석 없이 성립한다. 자연수에 뺄셈이 없으므로 덧셈의 소거($a + c \equiv b + c \to a \equiv b$)는 포함하지 않았다.

### 14.14. 유한합

Theory `arith.sum`(`arith.function`을 가져옴)은 §17.1의 `define_sum`으로 유한합을 정의하고, 닫힌 꼴을 뺄셈과 나눗셈 없이 증명한다. 리스트는 귀납적 자료형(L5)이 필요하므로 포함하지 않는다.

| 정의             | 합                    |
| ---------------- | --------------------- |
| `tri(n)`         | $\sum_{i<n} i$        |
| `odd_sum(n)`     | $\sum_{i<n} (2i + 1)$ |
| `square_sum(n)`  | $\sum_{i<n} i^2$      |
| `cube_sum(n)`    | $\sum_{i<n} i^3$      |
| `geom_sum(m, n)` | $\sum_{i<n} m^i$      |

| 핸들                                       | 명제                                                        |
| ------------------------------------------ | ----------------------------------------------------------- |
| `tri_zero`, `tri_succ`, …, `geom_sum_succ` | 각 합의 정의 등식 (10개)                                    |
| `gauss`                                    | $2 \sum_{i<n} i + n = n^2$                                  |
| `odd_sum_eq`                               | $\sum_{i<n} (2i + 1) = n^2$                                 |
| `square_sum_eq`                            | $6 \sum_{i<n} i^2 + 3n^2 = 2n^3 + n$                        |
| `cube_sum_eq`                              | $\sum_{i<n} i^3 = \left(\sum_{i<n} i\right)^2$ (니코마코스) |
| `geom_sum_eq`                              | $m \sum_{i<n} m^i + 1 = \sum_{i<n} m^i + m^n$               |
| `pow_two_sum`                              | $\sum_{i<n} 2^i + 1 = 2^n$                                  |

- 증명은 모두 $n$에 대한 귀납이며, 단계에서 귀납 가설을 `congr`로 넣고 나머지 다항식 등식을 `ring`의 정규화기로 닫는다. `cube_sum_eq`의 단계는 `gauss`를 함께 쓴다.

### 14.15. 베주 항등식, 가우스 보조정리, 최소공배수

Theory `arith.number`(`arith.gcd`, `arith.congruence`를 가져옴)는 베주 항등식과 그 결과를 다룬다. 자연수에는 뺄셈이 없으므로 베주 항등식은 두 부호를 선언으로 쓴다.

| 정의        | 정의 등식                                   |
| ----------- | ------------------------------------------- |
| `lcm(a, b)` | $(a \cdot b) \operatorname{div} \gcd(a, b)$ |

| 분류       | 핸들                                                         | 명제                                                                                                                       |
| ---------- | ------------------------------------------------------------ | -------------------------------------------------------------------------------------------------------------------------- |
| 나눗셈     | `div_zero_left`, `mul_div_of_dvd`, `dvd_of_mul_dvd_mul_left` | $0 \operatorname{div} b = 0$, $g \mid a \to g \cdot (a \operatorname{div} g) = a$, $g \ne 0 \to g a \mid g b \to a \mid b$ |
| 베주       | `bezout`                                                     | $\exists x\, y.\, a x = b y + \gcd(a, b) \lor b y = a x + \gcd(a, b)$                                                      |
| 가우스     | `gauss_lemma`                                                | $\gcd(a, b) = 1 \to a \mid b c \to a \mid c$                                                                               |
|            | `coprime_div_gcd`, `coprime_mul_dvd`                         | $\gcd(a / g, b / g) = 1$ ($g = \gcd(a, b) \ne 0$), 서로소인 $a$, $b$가 $n$을 나누면 $a b \mid n$                           |
| 최소공배수 | `gcd_mul_lcm`, `lcm_eq`, `lcm_comm`, `lcm_self`              | $\gcd(a, b) \cdot \mathrm{lcm}(a, b) = a b$, $\mathrm{lcm}(a, b) = a \cdot (b / \gcd(a, b))$ 등                            |
|            | `dvd_lcm_left`, `dvd_lcm_right`, `lcm_dvd`                   | $a \mid \mathrm{lcm}$, $b \mid \mathrm{lcm}$, $a \mid m \to b \mid m \to \mathrm{lcm}(a, b) \mid m$                        |

- `bezout`는 $b$에 대한 강한 귀납(`strong_induction`, §14.8)으로 `gcd_rec`를 따라 증명한다. $(b, a \bmod b)$의 항등식에 $a = b q + r$을 넣으면 부호가 바뀐 $(a, b)$의 항등식이 된다.
- `lcm_dvd`는 `coprime_div_gcd`와 `gauss_lemma`로 증명한다.

### 14.16. 소인수의 중복도

Theory `arith.factor`(`arith.number`를 가져옴)는 소인수 $p$의 중복도 $v_p(n)$(= $p^j \mid n$인 가장 큰 $j$)를 정의한다. 산술의 기본 정리의 **유일성**은 $v_p$가 곱에서 더해진다는 것(`val_mul`)과 $v_p$가 지수를 결정한다는 것(`val_unique`)이다. **존재**(소인수의 곱으로 나타냄)는 §14.17의 `arith.fta`에 있다.

| 정의            | 정의 등식                                                                                                                                                                 |
| --------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `vmax(p, n, k)` | $\mathrm{vmax}(p, n, 0) = 0$, $\mathrm{vmax}(p, n, S k) = \mathrm{ite}(\mathrm{dvdb}(p^{S k}, n),\ S k,\ \mathrm{vmax}(p, n, k))$ — $p^j \mid n$인 $k$ 이하의 가장 큰 $j$ |
| `val(p, n)`     | $\mathrm{vmax}(p, n, n)$ ($2 \le p$, $n \ne 0$이면 $j < p^j \le n$이므로 탐색 범위가 충분하다)                                                                            |

| 분류     | 핸들                                                                                            | 명제                                                                                                     |
| -------- | ----------------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------- |
| 거듭제곱 | `pow_dvd_pow`, `pow_ne_zero`, `lt_pow_self`                                                     | $a \le b \to m^a \mid m^b$, $m \ne 0 \to m^k \ne 0$, $2 \le p \to j < p^j$                               |
| 탐색     | `vmax_zero`, `vmax_succ`, `vmax_succ_of_dvd`, `vmax_succ_of_not_dvd`, `pow_vmax_dvd`, `le_vmax` | 정의 등식, $p^{\mathrm{vmax}} \mid n$, $j \le k \to p^j \mid n \to j \le \mathrm{vmax}(p, n, k)$         |
| 중복도   | `pow_val_dvd`, `le_val`, `not_pow_succ_val_dvd`                                                 | $p^{v_p(n)} \mid n$, $p^j \mid n \to j \le v_p(n)$, $\lnot\, p^{v_p(n)+1} \mid n$ ($n \ne 0$, $2 \le p$) |
|          | `val_unique`                                                                                    | $p^j \mid n \land \lnot\, p^{j+1} \mid n \to v_p(n) = j$                                                 |
|          | `dvd_of_val_pos`, `val_eq_zero_of_not_dvd`, `val_one`                                           | $0 < v_p(n) \to p \mid n$, $p \nmid n \to v_p(n) = 0$, $v_p(1) = 0$                                      |
| 가법성   | `val_mul`                                                                                       | $\mathrm{prime}(p) \to a \ne 0 \to b \ne 0 \to v_p(a b) = v_p(a) + v_p(b)$                               |

- `val_mul`의 증명: $a = p^i A$, $b = p^j B$($p \nmid A$, $p \nmid B$)로 쓰면 $a b = p^{i+j} A B$이다. $p^{i+j+1} \mid a b$이면 $p^{i+j}$를 소거하여 $p \mid A B$이고, 유클리드 보조정리 `prime_dvd_mul`로 모순이다. 따라서 `val_unique`로 $v_p(a b) = i + j$이다.

### 14.17. 산술의 기본 정리

Theory `arith.fta`(`arith.factor`를 가져옴)는 소수 판정 함수와 유계 곱으로 산술의 기본 정리를 진술하고 증명한다.

| 정의          | 정의 등식                                                                                                                                                             |
| ------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `nodiv(p, k)` | $\mathrm{nodiv}(p, 0) = 1$, $\mathrm{nodiv}(p, S k) = \mathrm{ite}(\mathrm{dvdb}(S(S k), p),\ 0,\ \mathrm{nodiv}(p, k))$ — $e < k$인 $S(S e)$가 $p$를 나누지 않으면 1 |
| `primeb(p)`   | $\mathrm{ite}(\mathrm{sg}(p \mathbin{\dot-} 1),\ \mathrm{nodiv}(p, p \mathbin{\dot-} 2),\ 0)$ — 소수이면 1, 아니면 0                                                  |
| `fac(n, i)`   | $\mathrm{ite}(\mathrm{primeb}(i),\ i^{v_i(n)},\ 1)$                                                                                                                   |
| `fprod(n, k)` | $\mathrm{fprod}(n, 0) = 1$, $\mathrm{fprod}(n, S k) = \mathrm{fprod}(n, k) \cdot \mathrm{fac}(n, k)$ — $\prod_{i<k} \mathrm{fac}(n, i)$                               |

| 분류      | 핸들                                                                                                   | 명제                                                                                                                                                                                     |
| --------- | ------------------------------------------------------------------------------------------------------ | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 소수 판정 | `nodiv_zero`, `nodiv_succ`, `nodiv_cases`, `primeb_zero`, `primeb_one`, `primeb_add_two`               | 정의 등식과 값                                                                                                                                                                           |
|           | `primeb_cases`, `primeb_of_prime`, `primeb_of_not_prime`                                               | $(\mathrm{primeb}(p) = 1 \land \mathrm{prime}(p)) \lor (\mathrm{primeb}(p) = 0 \land \lnot\mathrm{prime}(p))$ — 소수 판정의 결정 가능성                                                  |
| 인수      | `fac_of_prime`, `fac_of_not_prime`, `fac_mul_ne`, `fac_mul_self`, `fac_large`                          | 소수 $p$와 $m \ne 0$에 대해 $\mathrm{fac}(p m, k) = \mathrm{fac}(m, k)$($k \ne p$), $\mathrm{fac}(p m, p) = \mathrm{fac}(m, p) \cdot p$, $m < i \to \mathrm{fac}(m, i) = 1$              |
|           | `val_self`, `val_prime_ne`, `val_pow_self`                                                             | $v_p(p) = 1$, 다른 소수 $q$에 대해 $v_q(p) = 0$, $v_p(p^k) = k$                                                                                                                          |
| 곱        | `fprod_zero`, `fprod_succ`, `fprod_mul_le`, `fprod_mul_lt`, `fprod_extend`, `fprod_one`, `fprod_congr` | $k \le p \to \mathrm{fprod}(p m, k) = \mathrm{fprod}(m, k)$, $p < k \to \mathrm{fprod}(p m, k) = \mathrm{fprod}(m, k) \cdot p$, 범위를 $m$ 너머로 늘려도 같음, 중복도가 같으면 곱이 같음 |
| 존재      | `factorization`                                                                                        | $n \ne 0 \to \prod_{i \le n} \mathrm{fac}(n, i) = n$                                                                                                                                     |
| 유일성    | `eq_of_val_eq`                                                                                         | $a, b \ne 0$이고 모든 소수 $p$에 대해 $v_p(a) = v_p(b)$이면 $a = b$                                                                                                                      |

- `factorization`은 $n$에 대한 강한 귀납이다. $n \ge 2$이면 소인수 $p$로 $n = p m$이라 쓰고, 귀납 가설 $\mathrm{fprod}(m, S m) = m$, 범위를 늘리는 `fprod_extend`, $p$의 자리에서 인수 $p$가 하나 더해지는 `fprod_mul_lt`를 잇는다.
- 지수가 소수마다 정해진다는 형태의 유일성은 §14.16의 `val_unique`, `val_mul`이며, `eq_of_val_eq`는 그 결과로 수 자체가 결정됨을 보인다.

## 15. 단편 L2S DSL: 종 매개변수

> **상태:** 확정 · 구현됨. 이 절은 [logic-spec.md §15](logic-spec.md#15-단편-l2s-종-매개변수)의 종 매개변수를 DSL로 쓰는 방법을 정의한다. 이 절에서 정하지 않은 사항은 §13을 따른다.

### 15.1. 종 매개변수

```python
from axiomweave import SortParam, Var

A = SortParam("A")       # Theory에 선언하지 않는다
x, y = Var("x", A), Var("y", A)
```

- `SortParam(name)`은 `Sort`의 하위 클래스이며, 이름은 지역 이름(단일 식별자)이어야 한다 (`AxwTypeError`). 같은 이름의 `SortParam`은 같다.
- 명제에 `SortParam`이 나타나면 그 명제를 명제로 갖는 공리·정리는 종 매개변수를 가진다. 매개변수 목록은 명제에 처음 나타나는 순서이며, 선언의 `sort_params`로 기록된다 ([kernel-spec.md §16.2](kernel-spec.md#162-선언)).
- `SortParam`은 Theory의 가시성 검사를 받지 않는다. 단형 상수에 매개변수 종의 항을 주면 `AxwTypeError`이다.

### 15.2. 증명

종 매개변수를 가진 정리의 증명은 매개변수를 다른 종처럼 다룬다. `intro`, `auto`, 등식 전술 등 모든 전술을 그대로 쓸 수 있다.

### 15.3. 인스턴스화

```python
ctx.thm(eq_symm, sorts={A: U})                 # 매개변수 A를 종 U로
ctx.thm(lem, {Prop.symbol("P", U): ((u,), body)}, sorts={A: U})
```

| 항목                                         | 정의                                                                                                                    |
| -------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------- |
| `sorts`                                      | 참조하는 선언의 모든 종 매개변수를 정한다. 키는 `SortParam`이나 그 이름, 값은 `Sort`(또는 현재 정리의 `SortParam`)이다. |
| 매개변수를 빠뜨리거나 더함                   | `TacticError` (`… takes sort parameters: A; got [...]`)                                                                 |
| 값이 현재 정리의 매개변수가 아닌 `SortParam` | `TacticError`                                                                                                           |
| 치환                                         | 스키마 술어 변수의 키는 인스턴스화한 서명의 종으로 쓴다 (예: `Prop.symbol("P", U)`).                                    |

- Elaboration: 참조 노드에 `sorts`를 기록한다 ([kernel-spec.md §16.3](kernel-spec.md#163-참조-노드)). 명제는 먼저 종을 바꾸고(`Prop.rename_sorts`) 그다음 스키마 치환을 한다.

### 15.4. 단편 선택

번들의 선언 가운데 `sort_params`를 가진 것이나 `sorts`를 가진 참조 노드가 있으면 번들의 단편은 `L2S`이다. 그렇지 않으면 §13.4의 규칙(L2, L1, L0)을 따른다.

### 15.5. 자동화와의 관계

- `ctx.search()`는 맞추기에서 후보의 종 매개변수를 구멍으로 다루어 종 인자를 정한다 ([ai-spec.md §4.3](ai-spec.md#43-맞추기)).
- `ctx.prove()`는 종 매개변수를 가진 보조 정리를 목표에 나타나는 종으로 인스턴스화하여 쓴다 ([ai-spec.md §7.3](ai-spec.md#73-보조-정리-선택)).
- Lean 내보내기는 종 매개변수를 `(A : Type)` 인자로, 인스턴스화를 그 인자의 적용으로 옮긴다 ([interop-spec.md §3.5](interop-spec.md#35-선언과-증명)).

### 15.6. 종 인자 추론

종 인자는 커널에는 항상 명시적으로 기록되지만(§15.3), DSL은 다음 경우에 그것을 추론한다. 추론은 Elaboration의 편의일 뿐이며, 커널은 기록된 `sorts`를 그대로 검사한다.

| 경우                                                                 | 추론                                                                 |
| -------------------------------------------------------------------- | -------------------------------------------------------------------- |
| `ctx.thm(t, subst)`에서 스키마 술어 변수의 키가 모든 매개변수를 정함 | 키의 인자 종(예: `Prop.symbol("P", U)`)을 서명과 맞추어 정한다       |
| `ctx.thm(t)`로 정할 수 없음                                          | 보류 객체 `SchemaFact`를 돌려준다. 다음 전술만 이를 받아 종을 정한다 |
| `ctx.exact(schema)`                                                  | 명제를 현재 목표와 구조적으로 맞춘다                                 |
| `ctx.apply(schema)`                                                  | 함의를 펼친 결론을 가장 짧은 것부터 목표와 맞춘다                    |
| `ctx.spec(schema, t₁, …)`                                            | 앞쪽 $\forall$ 바인더의 종을 각 항의 종과 맞춘다                     |
| `ctx.mp(schema, g)`                                                  | 함의의 전건을 `g`의 명제와 맞춘다                                    |

- 맞추기는 종 매개변수를 구멍으로 두고 이름, 연결사, 상수, 변수의 종을 구조적으로 비교한다. 모든 매개변수가 정해져야 하며, 같은 매개변수가 서로 다른 종에 맞추어지면 실패이다 (`TacticError`).
- 그 밖의 연산(`ctx.auto(using=…)`, `ctx.symm` 등)에 `SchemaFact`를 주면 `TacticError: the sort parameters … cannot be determined here; give sorts={...} to ctx.thm`이다.
- `sorts=`를 주면 추론하지 않는다 (§15.3).

### 15.7. 예제

[examples/logic/polymorphism.py](../examples/logic/polymorphism.py)는 등식의 대칭을 한 번 증명하고 종 `U`에서는 명시적으로(`sorts={A: U}`), 종 `V`에서는 목표로부터 추론하여 쓴다.

## 16. 확장 시 유의 사항

이 절은 L4 이후 개정을 위한 비규범적 메모이다.

- 매개변수를 받는 정리 선언(README §4.3)은 L1–L3에 포함하지 않았다. 도입한다면 `def t(x: U)`의 매개변수를 전칭 양화로 해석하고, 정리의 적용 `t(a)`를 `ctx.spec`으로 Elaboration하는 방식을 검토한다. `@thy.definition`의 본문을 실행하지 않고 제한된 구문으로 변환하는 방식(proposal §5.5)도 함께 검토한다.
- `unfold` 등 전술과 자동화 전술은 해당 논리 단편이 도입된 뒤 이 문서에 추가한다. 자동화 전술도 이 문서의 전술과 마찬가지로 [7.1](#71-대응-규칙), [12.6](#126-elaboration), [13.4](#134-elaboration), [14.4](#144-귀납-전술)의 규칙 적용만 생성해야 한다.
- 정적 린트 도구는 [4.5](#45-연산자-우선순위와-괄호-규칙)의 괄호 규칙 위반을 Python AST에서 검출할 수 있다.

## 17. 단편 L2D DSL: 정의

> **상태:** 확정 · 구현됨. 이 절은 [logic-spec.md §17](logic-spec.md#17-단편-l2d-정의)의 정의를 Python DSL로 선언하는 방법을 정의한다. §16의 `@thy.definition` 검토는 아래의 함수 호출 형식으로 결정되었다. 본문 함수는 선언할 때 한 번 호출되어 항을 만들 뿐이며, 증명이나 계산에 Python 코드가 쓰이지 않는다.

### 17.1. 선언

```python
from axiomweave.lib.arithmetic.peano import Nat, add, arith, mul, numeral, succ

thy = Theory("demo.functions", imports=[arith])

double = thy.define("double", [Nat], Nat, lambda x: add(x, x))
fact = thy.define_rec("fact", [], Nat, zero=lambda: numeral(1),
                      succ=lambda n, rec: mul(succ(n), rec))
power = thy.define_rec("pow", [Nat], Nat, zero=lambda m: numeral(1),
                       succ=lambda m, n, rec: mul(rec, m))
```

| 메서드                                           | 정의                                                                                                                                                                                                                                                                      |
| ------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `thy.define(name, args, result, body)`           | 명시 정의. `body(x_1, …, x_k)`가 정의하는 항이다.                                                                                                                                                                                                                         |
| `thy.define_rec(name, args, result, zero, succ)` | 원시 재귀 정의. 서명은 `args` 뒤에 `Nat`을 더한 것이다. `zero(x_1, …, x_k)`는 $f(\bar{x}, 0)$의 값, `succ(x_1, …, x_k, n, rec)`는 $f(\bar{x}, S(n))$의 값이며, `rec`는 재귀 호출 $f(\bar{x}, n)$의 항이다.                                                                |
| `thy.define_sum(name, args, body)`               | 유한합 $s(\bar{x}, n) = \sum_{i<n} \mathrm{body}(\bar{x}, i)$. `define_rec`으로 $s(\bar{x}, 0) = 0$, $s(\bar{x}, S(n)) = s(\bar{x}, n) + \mathrm{body}(\bar{x}, n)$을 만든다. 결과 종은 `Nat`이다. 일차 정의는 합할 함수를 인자로 받을 수 없으므로, 합마다 따로 정의한다. |

- 변수의 이름은 본문 함수의 매개변수 이름이다. 매개변수의 수가 서명과 다르면 `DeclarationError`이다.
- 반환값은 `Definition` 핸들이다. 핸들은 상수처럼 호출하여 항을 만들고(`fact(n)`, `power(m, n)`), `ctx.thm(handle)`은 정의 명제 $D_f$의 `Fact`를 돌려준다. 인자가 없는 명시 정의는 상수와 같이 항 자체를 돌려주지 않고 핸들을 돌려주며, 항은 `handle()`로 만든다.
- 선언할 때 DSL은 커널과 같은 조건(logic-spec §17.1)을 검사하여 어긋나면 `DeclarationError`를 낸다. 예를 들어 `body`가 정의하는 기호 자체를 쓸 수는 없으며(핸들이 아직 없다), `succ`에서 `rec` 외의 재귀 호출을 만들 수 없다. 원시 재귀 정의는 Theory의 환경에 `arith`가 있어야 한다.
- 정의를 하나라도 담은 Theory의 인증서는 단편 `L2D`이다.

### 17.2. 정의 등식의 사용

```python
@thy.theorem
def fact_two() -> Prop:
    return Eq(fact(numeral(2)), numeral(2))

@thy.proof(fact_two)
def _(ctx):
    zero_eq, succ_eq = ctx.and_left(ctx.thm(fact)), ctx.and_right(ctx.thm(fact))
    ctx.rewrite(ctx.spec(succ_eq, numeral(1)))     # fact(2) = 2 · fact(1)
    ctx.rewrite(ctx.spec(succ_eq, zero))           # fact(1) = 1 · fact(0)
    ctx.rewrite(zero_eq)                           # fact(0) = 1
    ctx.norm_num()
```

- 원시 재귀 정의의 `ctx.thm(handle)`은 $(\forall \bar{x}.\, f(\bar{x}, 0) = g) \land (\forall \bar{x}\, \forall n.\, f(\bar{x}, S(n)) = h)$이고, 명시 정의는 $\forall \bar{x}.\, f(\bar{x}) = t$이다.
- 정의를 쓴 정리의 의존 공리에는, 원시 재귀 정의이면 표준 산술 공리 7개가 들어간다 (logic-spec §17.2).
- 계산 전술(§14.9), `ctx.search`, `ctx.prove`는 정의를 펼치지 않는다. 정의 등식은 사용자가 `ctx.thm`으로 준다.
- Lean 내보내기는 원시 재귀 정의를 `Nat.rec`로, 명시 정의를 `def`로 옮기고, 정의 명제는 `rfl`로 증명한다 ([interop-spec.md](interop-spec.md)).

## 18. 단편 L4 DSL: 고차 논리

> **상태:** 확정 · 구현됨 (`axiomweave.core.expressions`, `axiomweave.language`, `axiomweave.lib.hol`, M11). 이 절은 [logic-spec.md §18](logic-spec.md#18-단편-l4-고차-논리)의 L4를 Python DSL로 표현하는 방법을 정의한다. 커널 인코딩은 [kernel-spec.md §19](kernel-spec.md#19-단편-l4-고차-논리)를 따른다. 이 절에서 정하지 않은 사항은 §17을 따른다.

### 18.1. 설계 결정 요약

| 항목   | 결정                                                                                                                                               |
| ------ | -------------------------------------------------------------------------------------------------------------------------------------------------- |
| 타입   | `Sort`, `Prop` 클래스, `SortParam`에 함수 타입 `Fun(τ₁, …, σ)`를 더한다.                                                                           |
| 변수   | `Var(name, type)`의 `type`이 모든 단순 타입이 된다. 타입이 `Prop`인 변수는 `Prop`, 함수 타입인 변수는 호출 가능한 `Term`이다.                      |
| 람다   | `Lam(v, body)`. 적용은 Python 호출이다. DSL은 항을 만들 때 β-정규화하므로 `Prop`과 `Term`은 언제나 β-정규형이다. η-변환은 하지 않는다.             |
| 상수   | 계속 일차이며 모든 인자에 적용해야 한다. 함수로 넘기려면 `Lam(x, succ(x))`로 쓴다.                                                                 |
| 다형성 | 새 기능 없이 `SortParam`을 쓴다. L4에서는 `sorts=`의 값으로 모든 타입을 줄 수 있다. 함수 합성 같은 일반 연산은 Python 함수(메타 수준 축약)로 둔다. |
| 외연성 | 표준 Theory `hol`의 공리 `hol.funext`, `hol.propext`와 이를 쓰는 전술 `ctx.funext`, `ctx.propext`.                                                 |
| 정책   | `Theory.check()`의 기본 정책은 계속 최소 정책(`STANDARD_AXIOMS`)이다. 외연성을 쓰는 Theory는 `allowed_axioms=EXTENSIONAL_AXIOMS`로 검증한다.       |
| 자동화 | 고차 단일화는 하지 않는다. 명시적 인스턴스화(`ctx.spec`, `ctx.thm`)와 `ctx.apply`의 고차 패턴 맞추기만 지원한다 (18.6).                            |

### 18.2. 타입

```python
from axiomweave import Fun, Prop, SortParam

Fun(Nat, Nat)              # Nat → Nat
Fun(Nat, Nat, Prop)        # Nat → Nat → Prop (오른쪽 결합)
Fun(Fun(Nat, Prop), Prop)  # (Nat → Prop) → Prop
```

- `Fun(*types)`는 인자가 둘 이상이어야 한다 (`AxwTypeError`). `Fun(a, b, c)`는 `Fun(a, Fun(b, c))`와 같다.
- 타입은 불변 값이며 `==`는 구조적 같음이다. `str(Fun(Nat, Prop))`은 `Nat → Prop`이다.
- `t.type`은 항의 타입이다. 종 타입인 항의 `t.sort`는 그대로 둔다.

### 18.3. 변수, 람다, 적용

```python
P = Var("P", Fun(Nat, Prop))     # 호출 가능한 Term
A = Var("A", Prop)               # Prop
f = Var("f", Fun(Nat, Nat))
n = Var("n", Nat)

P(n)                             # Prop
Lam(n, add(n, n))                # Term, 타입 Nat → Nat
Lam(n, P(succ(n)))               # Term, 타입 Nat → Prop
Lam(n, add(n, n))(zero)          # β-정규화: add(zero, zero)
```

| API               | 의미                                                                                                            |
| ----------------- | --------------------------------------------------------------------------------------------------------------- |
| `Var(name, type)` | 바인더 변수. 이름과 타입의 쌍으로 식별한다 (§12.3). 타입이 `Prop`이면 `Prop`을, 그 밖에는 `Term`을 돌려준다.    |
| `Lam(v, body)`    | $\lambda v.\, \mathrm{body}$. `v`는 `Var`나 `Var`의 목록. `body`는 `Term` 또는 `Prop`이다.                      |
| `t(u₁, …)`        | 함수 타입 항의 적용. 인자의 수는 타입이 허용하는 만큼이며 부분 적용할 수 있다. 머리가 람다이면 즉시 β-축약한다. |

- 인자의 타입이 맞지 않거나 함수 타입이 아닌 항을 호출하면 `AxwTypeError`이다.
- `Prop`은 타입이 `Prop`인 항이다. 따라서 `Prop`은 `Eq`의 인자, 고차 변수의 인자, `Lam`의 본문이 될 수 있다.
- 스키마 술어 변수 `Prop.symbol(name, *types)`의 인자 타입도 모든 타입이 된다. 스키마 변수와 바인더 변수의 차이는 §12.4와 같다.
- 표시: `λn:Nat. P(succ(n))`, 변수의 적용은 상수와 같이 `f(n)`이다.

### 18.4. 등식과 양화

- `Eq(a, b)`는 두 항의 타입이 같으면 어떤 타입에서든 쓸 수 있다: `Eq(f, g)`(함수 등식), `Eq(A, B)`(명제 등식).
- `ForAll(v, A)`, `Exists(v, A)`의 `v`는 모든 타입의 `Var`이다: `ForAll(P, P(zero) >> Exists(n, P(n)))`.
- 명제의 `==`는 계속 α-동치이다. DSL이 β-정규화하므로 β-동치이기도 하다. η-동치는 아니다: `Lam(n, f(n)) == f`는 `False`이다.

### 18.5. 표준 Theory `hol`과 공리 정책

```python
from axiomweave.lib.hol import hol, funext, propext
from axiomweave import EXTENSIONAL_AXIOMS

thy = Theory("demo.sets", imports=[hol])
...
thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)
```

- `hol` Theory는 kernel-spec §19.10의 두 공리를 정확히 그 이름, 종 매개변수, 명제로 선언한다.
- `EXTENSIONAL_AXIOMS`는 외연 정책의 공리 이름 집합이다. `Theory.check(allowed_axioms=…)`의 이름 해석(§9.3의 규칙)은 이 두 이름을 표준 해시로 대응시킨다.
- 정책은 번들 단위이다 (kernel-spec §8.2의 5단계). `hol`을 가져온 Theory의 번들은 `hol.*` 공리를 선언하므로, 기본 정책(`allowed_axioms=None`)에서는 그 Theory의 모든 정리가 `REJECTED`이다. 진단은 `EXTENSIONAL_AXIOMS`를 안내한다. 외연 정책에서 검증하면 각 정리의 의존 공리가 외연성을 쓰는지 보여 준다.
- 명령행: `axw check`, `axw axioms`, `axw prove`는 `--policy extensional`로 `Theory.check(allowed_axioms=EXTENSIONAL_AXIOMS)`를, `axw verify`, `axw export-lean`, `axw graph`는 같은 옵션으로 커널의 외연 정책을 쓴다 (kernel-spec §19.10).

### 18.6. 증명 문맥

| 연산                            | 확장                                                                                                                                                   |
| ------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `ctx.intro(name=None)`          | 목표가 고차 바인더 $\forall x{:}\tau.\, A$이면 변수를 도입하고 그 변수(`Term` 또는 `Prop`)를 돌려준다.                                                 |
| `ctx.spec(f, *terms)`           | 항은 모든 타입이다 (`Lam`, `Prop`, 고차 변수 포함). 결과는 β-정규화된다.                                                                               |
| `ctx.exists(t)`                 | 증인은 모든 타입이다.                                                                                                                                  |
| `ctx.thm(decl, subst, sorts=…)` | `subst`의 값과 `sorts`의 값(모든 타입)이 넓어진다. 값은 현재 문맥의 고차 변수를 담을 수 있다.                                                          |
| `ctx.funext(name=None)` (새)    | 목표 $f =_{\tau \to \sigma} g$를 $\forall x{:}\tau.\, f\ x = g\ x$로 바꾸고 $x$를 도입하여 돌려준다 (`name`은 그 이름). `hol.funext`를 인스턴스화한다. |
| `ctx.propext()` (새)            | 목표 $A =_{\mathsf{Prop}} B$를 두 목표 $A \to B$, $B \to A$로 나눈다. `hol.propext`를 쓴다.                                                            |
| `ctx.apply(f)`                  | 아래의 고차 패턴 맞추기로 $f$의 앞쪽 고차 바인더를 정한다.                                                                                             |

**고차 패턴 맞추기.** `ctx.apply(f)`에서 $f$의 명제가 $\forall \bar{P}.\, H_1 \to \cdots \to C$이면, $\bar P$를 메타변수로 두고 $C$를 현재 목표에 맞춘다.

- 메타변수의 출현이 $?P\ x_1 \cdots x_k$이고 $x_i$가 $C$ 안에서 속박된 서로 다른 변수이면 (Miller 패턴), 대응하는 목표의 부분 항 $t$에서 $?P := \lambda x_1 \ldots x_k.\, t$로 정한다. $t$는 $x_i$ 외의 $C$ 내부 바인더 변수를 담을 수 없다.
- 패턴이 아닌 출현(예: $?P\ (S\ n)$)은 다른 출현에서 정한 값을 대입하고 β-정규화한 뒤 목표와 비교만 한다.
- 정해지지 않은 메타변수가 남거나 비교가 실패하면 `TacticError`이다. 메시지는 `ctx.spec`으로 명시하도록 안내한다. 일반 고차 단일화나 여러 해의 탐색은 하지 않는다.
- 패턴 맞추기는 앞쪽 바인더 가운데 함수 타입이나 `Prop` 타입이 하나라도 있을 때만 한다. 그 밖의 사실에 대한 `apply`의 동작은 바뀌지 않는다. 결론은 함의를 펼치지 않은 것부터 하나씩 펼치며 차례로 시도한다.
- 예: `ctx.apply(ctx.thm(nat_induction))`은 목표 $\forall n.\, 0 + n = n$에서 $?P := \lambda n.\, 0 + n = n$으로 정하고, 목표 $0 + 0 = 0$과 $\forall n.\, 0 + n = n \to 0 + S(n) = S(n)$을 남긴다.

등식 전술(`ctx.rewrite`, `ctx.subst` 등)은 등식의 타입과 관계없이 쓸 수 있다. 다만 다시 쓰기는 목표 안의 바인더(`ForAll`, `Exists`, `Lam`) 변수를 담은 부분 항을 바꾸지 않는다. 그런 위치는 `ctx.subst`의 동기로 명시한다.

### 18.7. Elaboration과 단편 선택

| DSL                                                   | 커널 인코딩                                                                                 |
| ----------------------------------------------------- | ------------------------------------------------------------------------------------------- |
| `Fun(τ, σ)`, `Prop` 타입                              | `["fun", τ, σ]`, `"prop"`                                                                   |
| `Lam(v, body)`                                        | `["lam", τ, body]`                                                                          |
| 고차 변수의 적용 `f(t₁, …)`                           | `["call", i, [t1, …]]`                                                                      |
| 고차 바인더의 `intro`, `spec`, `exists`, `obtain`     | `all_i`(타입), `all_e`, `ex_i`, `ex_e`                                                      |
| `ctx.funext`, `ctx.propext`, `ctx.apply`(패턴 맞추기) | `ax hol.funext`/`hol.propext`와 `all_e`·`imp_e`의 조합, `thm`과 `all_e` (새 커널 규칙 없음) |

- 번들에 L4 구성(함수 타입이나 `"prop"` 타입, `lam`, `call`, 종이 아닌 타입의 `sorts` 값)이 하나라도 있으면 단편은 `L4`이다. 아니면 기존 규칙(§17, §15.4, §13.4)을 따른다. 따라서 L4를 쓰지 않는 Theory의 인증서와 해시는 바뀌지 않는다.
- DSL은 β-정규형만 만들므로 Elaborator는 정규화를 하지 않는다. 커널은 대입 결과를 스스로 정규화하여 비교한다.

### 18.8. 자동화와 외부 연계

**자동화.** M11은 증명 탐색을 고차로 넓히지 않는다. 검증 기능(커널과 위의 전술)과 탐색 기능을 분리한다.

- `ctx.auto`, `ctx.search`, `ctx.prove`는 L4 구성을 담은 목표와 가정에서도 오류 없이 동작해야 한다. 고차 바인더와 람다는 열 수 없는 원자처럼 다루며, 해당 부분이 필요한 목표는 실패할 수 있다.
- `ctx.prove`의 Z3 사전 반례 검사([ai-spec.md §8.4](ai-spec.md#84-거짓-목표의-조기-반박))는 목표나 사용할 가정에 L4 구성이 있으면 하지 않는다. `ctx.counterexample()`은 그런 목표에 `status = "unknown"`과 이유(`higher-order goal`)를 돌려준다 ([interop-spec.md §4](interop-spec.md#4-smt-반례-탐색)).
- 계산 전술(§14.9)과 SymPy 정규화는 바뀌지 않는다.

**Lean 4 내보내기** ([interop-spec.md §3](interop-spec.md#3-lean-4-내보내기)에 구현할 때 반영한다).

| AxiomWeave                                           | Lean 4                                                                       |
| ---------------------------------------------------- | ---------------------------------------------------------------------------- |
| 타입 $\mathsf{Prop}$, $\tau \to \sigma$              | `Prop`, `(τ → σ)`                                                            |
| 종 매개변수 (모든 타입으로 인스턴스화)               | `(A : Type)` 인자. `Prop`과 함수 타입도 `Type`의 원소이므로 그대로 적용한다. |
| $\lambda x{:}\tau.\, t$, $x\ t_1 \cdots$             | `(fun (xd : τ) => t)`, `(xd t₁ …)`                                           |
| $\forall x{:}\tau$, $\exists x{:}\tau$, $t =_\tau u$ | `(∀ (xd : τ), A)`, `(∃ (xd : τ), A)`, `(@Eq τ t u)`                          |
| `hol.funext`                                         | `theorem` (`_root_.funext`로 증명)                                           |
| `hol.propext`                                        | `theorem` (`_root_.propext`로 증명)                                          |

- **공리 의존성 확인:** 내보낸 파일의 끝에 정리마다 `#print axioms`를 쓰고, `--check`는 그 결과가 AxiomWeave 의존 공리의 대응 집합에 포함되는지 검사한다. 대응: `hol.propext` ↦ `propext`, `hol.funext` ↦ `Quot.sound`(Lean의 `funext`가 의존), `classical.em` ↦ `Classical.choice`, `propext`, `Quot.sound`(Lean의 `Classical.em`이 의존), `arith.succ_ne_zero` ↦ `propext`(Lean 4.36의 `Nat.succ_ne_zero`가 의존), 나머지 `arith.*` ↦ 없음, Lean `axiom`으로 쓴 종과 상수 ↦ 그 이름. 사용자 공리는 Lean `axiom`으로 쓰지만 커널의 의존 공리에 있을 때만 그 이름이 허용된다 (커널이 쓰지 않았다고 한 사용자 공리에 Lean이 의존하면 실패). 표준 공리는 정책이 아니라 표준 해시(`EXTENSIONAL_AXIOMS`)와 같을 때만 Lean 증명으로 옮긴다. 포함되지 않거나 결과가 없으면 교차 검증 실패(종료 코드 1)이다. 증명에 `sorry`가 있으면 Lean은 경고만 내지만 `sorryAx`가 대응 집합에 없으므로 이 검사가 실패로 보고한다.
- Lean의 논리가 더 강하므로(선택 원리 등) 이 검사는 AxiomWeave가 의존을 숨기지 않았는지를 확인할 뿐, 의존 집합이 최소임을 보이지는 않는다.

### 18.9. 라이브러리

M11의 라이브러리는 `axiomweave.lib.hol`에 둔다. 함수와 집합의 연산은 커널 정의가 아니라 Python 함수(메타 수준 축약, §4.4와 같은 지위)이며, 정리는 종 매개변수를 가진다.

| Theory         | 내용                                                                                                                                                                                                                                                                                                                                                                |
| -------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `hol`          | 공리 `funext`, `propext`. 정리 `congr_fun`(공리 없음), `eta`(funext), `iff_of_eq`(공리 없음), `eq_of_iff`(propext).                                                                                                                                                                                                                                                 |
| `hol.function` | 축약 `id_(A)`, `comp(g, f)`, `injective(f)`, `surjective(f)`, `bijective(f)`. 정리: `comp_assoc`(반사, 공리 없음), `id_comp`·`comp_id`(funext), 단사·전사·전단사의 합성 닫힘, 왼쪽·오른쪽 역함수에서 단사·전사, 양쪽 역함수에서 전단사. 전단사에서 역함수의 존재는 선택 원리가 필요하므로 두지 않는다 (logic-spec §18.11).                                          |
| `hol.set`      | `Set(A) = Fun(A, Prop)`. 축약 `mem`, `subset`, `union`, `inter`, `compl`, `empty`, `univ`, `image`, `preimage`. 정리: 포함의 반사·추이(공리 없음), `set_ext`, `subset_antisymm`, 합집합·교집합의 교환·결합, 분배, 드모르간의 직관주의 방향 `compl_union`, `union_empty`, `inter_univ`(funext, propext), `preimage_inter`(반사, 공리 없음), `image_mono`(공리 없음). |
| `hol.nat`      | 고차 귀납 원리 `induction`(logic-spec §18.8, 의존 공리 `arith.induction`)과 `arith.prime.strong_induction`에서 같은 방법으로 얻는 고차 강한 귀납 `strong_induction`.                                                                                                                                                                                                |

- 외연성이 필요한 정리만 `hol.*` 공리에 의존한다. 나머지는 최소 정책에서 검증된다. 각 Theory는 검증에 필요한 정책을 문서에 밝힌다.

### 18.10. 예제

예제는 비규범적이다.

```python
from axiomweave import ForAll, Fun, Lam, Prop, Theory, Var
from axiomweave.lib.arithmetic.peano import Nat, arith, succ, zero
from axiomweave.lib.arithmetic.peano import induction as arith_induction

thy = Theory("hol.nat", imports=[arith])
P = Var("P", Fun(Nat, Prop))
n = Var("n", Nat)

@thy.theorem
def induction() -> Prop:
    return ForAll(P, P(zero) >> (ForAll(n, P(n) >> P(succ(n))) >> ForAll(n, P(n))))

@thy.proof(induction)
def _(ctx):
    p = ctx.intro()                                  # p : Nat → Prop
    m = Var("m", Nat)
    ctx.exact(ctx.thm(arith_induction, {Prop.symbol("P", Nat): ([m], p(m))}))
```

생성되는 증명은 kernel-spec §19.9의 `all_i`와 `ax` 두 노드이다. [examples/logic/higher_order.py](../examples/logic/higher_order.py)는 고차 귀납을 `ctx.apply`의 패턴 맞추기로 쓰고, `Prop`에 대한 양화, 집합 외연성, 람다를 증인으로 쓰는 예를 보인다 (`uv run axw check examples/logic/higher_order.py --policy extensional`).

## 19. 단편 L4T DSL

> **상태:** 확정 · 구현됨 (`axiomweave.language.typedef`, M12b). 예제: [examples/logic/type_definitions.py](../examples/logic/type_definitions.py). 이 절은 [logic-spec.md §19](logic-spec.md#19-단편-l4t-타입-정의와-상수-명세-m12a)의 L4T를 DSL로 쓰는 방법을 정의한다.

### 19.1. 타입 정의

```python
from axiomweave import Eq, Exists, ForAll, Fun, Iff, Lam, Prop, Theory, Var
from axiomweave.lib.hol.hol import hol
from axiomweave.lib.arithmetic.peano import Nat, add

num = Theory("num", imports=[hol, ...])
C = Var("C", Fun(Nat, Nat, Prop))
x, y, u, v = (Var(n, Nat) for n in "xyuv")

Int = num.typedef("Int", Fun(Nat, Nat, Prop),
                  Lam(C, Exists([x, y], ForAll([u, v], Iff(C(u, v), Eq(add(x, v), add(u, y)))))))
i = Var("i", Int)              # Int은 종(Sort)이다
Int.rep(i)                     # 타입 Nat → Nat → Prop의 항 (λu v. rep(i, u, v))
Int.rep(i)(u, v)               # 명제 rep(i, u, v)
```

| API                                         | 의미                                                                                                                                                                                                                                                          |
| ------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `thy.typedef(name, over, pred)`             | 종 `TypeDef`(=`Sort`의 하위 클래스)를 돌려준다. `over`는 `Fun(S1, …, ρ)` 또는 종, `pred`는 닫힌 `Lam`이다. DSL은 커널과 같은 조건(logic-spec §19.3)을 검사하여 어긋나면 `DeclarationError`이다.                                                               |
| `T.rep(t)`                                  | $\hat t$ (`over`가 함수 타입이면 λ로 감싼 항)                                                                                                                                                                                                                 |
| `ctx.thm(T.pred_law)`, `ctx.thm(T.inj_law)` | T1, T2                                                                                                                                                                                                                                                        |
| `ctx.lift(T, F)`                            | T4: `F`는 결과 타입이 `over`인 함수 항 (`Lam`), 항수와 $\sigma_i$는 `F`의 타입에서 정한다 (`F`의 타입에서 `over`가 남을 때까지 인자를 떼어 낸다. `F`의 타입이 `over`이면 $k = 0$). 결과는 $(\forall \bar s.\, P(F\,\bar s)) \to \exists g.\, \ldots$의 `Fact` |
| `T.rep_const`, `T.over`, `T.pred`           | 상수 `rep`(이름 `T.name + ".rep"`), 기반 타입, 술어                                                                                                                                                                                                           |
| `T.literal`, `T(…)`                         | 라이브러리가 `T.literal`에 함수를 두면 `T(…)`가 그 함수로 리터럴 항을 만든다 (예: `Int(3)`, §20). 없으면 `DeclarationError`                                                                                                                                   |

### 19.2. 상수 명세

```python
add_exists = num.theorem(...)         # ∃g:Int → Int → Int. ∀i j. rep(g i j) = sum(rep i, rep j)
int_add = num.specify("add", add_exists)
int_add(i, j)                          # 일차 상수처럼 쓴다
ctx.thm(int_add)                       # 법칙 ∀i j. rep(add(i, j)) = sum(rep i, rep j)
```

- `thy.specify(name, theorem)`은 정리의 명제가 닫힌 $\exists y.\, Q\,y$이고 종 매개변수가 없을 때만 허용한다 (logic-spec §19.4). 핸들은 L2D의 `Definition`과 같이 호출하여 항을 만들고, `ctx.thm(handle)`이 법칙을 준다.
- 정리가 아직 `VERIFIED`가 아니면 상수 명세도 검증되지 않는다 (커널이 선언 순서대로 검사한다). 정리의 증명이 없거나 정교화에 실패하면 명세는 인증서에 들어가지 않고, 그 상수를 쓰는 증명은 정교화 단계에서 거부된다.
- 법칙은 `handle.law`(= `handle.statement`)로도 볼 수 있다.

### 19.3. 단편 선택과 정책

- 번들에 `typedef` 또는 `spec`이 있으면 단편은 `L4T`이다.
- `typedef`를 담은 Theory는 `hol`을 가져와야 하며, 외연 정책(`EXTENSIONAL_AXIOMS`)으로 검증한다 (logic-spec §19.3).
- 표현의 연산(동치류의 합 등)은 커널 정의가 아니라 Python 함수(메타 수준 축약)로 쓴다 ([experiments/m12a/classes.py](../experiments/m12a/classes.py)의 `int_sum`).
- DSL은 커널 검사 가운데 선언 시점에 알 수 있는 것(기반 타입의 꼴, 술어의 타입·자유 변수·스키마 변수·종 매개변수, `hol`의 존재, 존재 정리의 꼴, `ctx.lift`의 종 매개변수)을 미리 검사한다. D8–D11과 선언 순서(D11의 "뒤에 정의된 종")는 커널이 검사한다.
- Z3 반례 탐색(interop-spec §4)은 `typedef` 종이나 명세 상수를 담은 목표에서 `unknown`을 낸다. Z3는 그 기호를 자유롭게 해석하여 T1, T2, T4와 명세 법칙을 무시하기 때문이다.

## 20. 정수와 유리수 라이브러리 (M12c)

> **상태:** 확정 · 구현됨 (`axiomweave.lib.numbers`, M12c). 예제: [examples/numbers/rationals.py](../examples/numbers/rationals.py). 구성 경로는 [logic-spec.md §19.8](logic-spec.md#198-수-체계의-구성-경로)을 따른다. 두 Theory 모두 단편 `L4T`이며 외연 정책(`--policy extensional`)으로 검증한다.

### 20.1. 구성

| Theory (모듈)                      | 타입  | 기반 타입과 동치류                                                                                                             | 생성 함수                |
| ---------------------------------- | ----- | ------------------------------------------------------------------------------------------------------------------------------ | ------------------------ |
| `num.int` (`lib.numbers.integer`)  | `Int` | $\mathit{Nat} \to \mathit{Nat} \to \mathsf{Prop}$, $(x, y)$의 동치류 $\{(u, v) \mid x + v = u + y\}$                           | `mk(x, y)` $= x - y$     |
| `num.rat` (`lib.numbers.rational`) | `Rat` | $\mathit{Int} \to \mathit{Int} \to \mathsf{Prop}$, 분모가 양수인 분수 $p/q$의 동치류 $\{(a, b) \mid 0 < b \land a\,q = p\,b\}$ | `mk(p, n)` $= p/(n + 1)$ |

- 새 공리는 없다. 타입은 `typedef`, `mk`와 연산은 T4와 상수 명세로 도입하므로 모든 정리는 `arith`의 공리, `hol.funext`, `hol.propext`에만 의존한다. `classical.em`과 선택 원리는 쓰지 않는다.
- `Rat`의 `mk`는 분모를 자연수 $n$으로 받아 $n + 1$로 쓴다. 분모가 구성상 양수이므로 연산과 순서의 보조 정리에 양수 조건이 붙지 않는다. 일반 분모는 나눗셈(`div`)으로 쓴다.
- 연산의 정의 방법(검토 결과): 연산 `f`의 결과 동치류를 "인자의 대표 $\bar w$가 있어 $x = \mathrm{mk}\,\bar w$이고 결과가 $\mathrm{mk}(f\,\bar w)$의 동치류"라는 존재 양화로 쓰고, 대표자 독립성 정리 `<op>_respects`로 그 동치류가 $\mathrm{mk}(f\,\bar r)$의 동치류와 같음(`<op>_class`)을 보인 뒤 T4와 상수 명세로 상수를 도입한다. 그 결과가 계산 법칙 `<op>_mk`이다 (예: `add(mk a b, mk c d) = mk(a + c, b + d)`). 이 절차는 `lib.numbers.quotient.Quotient.lift`가 연산마다 같은 모양의 증명으로 만든다.
- 역수 `inv`는 대표자에 대해 부호가 갈리므로 `lift`를 쓰지 않는다. 결과 동치류를 "$x$의 모든 대표 $a/b$에 대해 $a \ne 0$이면 $c\,a = b\,d$, $a = 0$이면 $c = 0$"으로 쓰고, 분자의 부호(`Int.sign_cases`)마다 동치류를 계산하여(`inv_class_pos`, `inv_class_zero`, `inv_class_neg`) 닫힘을 보인다.

### 20.2. API

| 이름               | `num.int`                                                               | `num.rat`                                                                                   |
| ------------------ | ----------------------------------------------------------------------- | ------------------------------------------------------------------------------------------- |
| 연산 (명세 상수)   | `add`, `neg`, `mul`                                                     | `add`, `neg`, `mul`, `inv`                                                                  |
| 축약 (Python 함수) | `sub(i, j) = i + (−j)`, `of_nat(n) = mk(n, 0)`, `zero`, `one`           | `sub`, `div(x, y) = x · inv(y)`, `of_int(i) = mk(i, 0)`, `of_nat(n)`, `zero`, `one`         |
| 순서 (축약)        | `le(i, j)` $:= \exists n.\ i + \mathrm{of\_nat}(n) = j$, `lt`는 $n + 1$ | `le(x, y)` $:= \exists m\, n.\ x + \mathrm{mk}(m, n) = y$, `lt`는 $m + 1$                   |
| 리터럴             | `Int(3)` = `mk(3, 0)`, `Int(-2)` = `neg(mk(2, 0))`                      | `Rat(1, 2)` = `mk(Int(1), 1)`, `Rat(1, -2)` = `mk(Int(-1), 1)`, `Rat(3)` = `of_int(Int(3))` |
| 항등식             | `ring_eq(ctx, t, u)`                                                    | `ring_eq(ctx, t, u)`                                                                        |

- 순서는 Nat의 `le`처럼 정의가 아닌 축약이다 (새 상수 없음). 고차 명시 정의를 두지 않는다는 M12a의 결정(D3)과도 맞는다.
- **역수의 0 입력 규약:** `inv(0) = 0`(정리 `inv_zero`), 따라서 $x / 0 = 0$이다. 체 법칙은 `mul_inv`: $x \ne 0 \to x \cdot \mathrm{inv}\,x = 1$이다. Lean, Isabelle/HOL과 같은 규약이다.
- **리터럴:** `TypeDef`는 라이브러리가 `T.literal`에 함수를 두면 `T(…)`로 호출할 수 있다. 리터럴 함수가 없는 타입을 호출하면 `DeclarationError`이다. `Rat(p, 0)`은 `AxwTypeError`로 거부하며, 정수가 아닌 인자도 `AxwTypeError`이다. 음의 분모는 부호를 분자로 옮긴다.
- **정수 나눗셈**(몫·나머지)은 M12c에서 제공하지 않는다. 체의 나눗셈 `div`와 구분하며, 필요해지면 별도로 명세한다.
- 연산자 표기(`+`, `*`, `≤`)는 M12f(표기와 자동화)에서 다룬다.

### 20.3. 항등식 증명 `ring_eq`

- `num.int.ring_eq(ctx, t, u)`는 정수 항의 가환환 항등식을 증명한다. 항을 $t = t^{+} + (-t^{-})$(뺄셈 없는 두 항)로 분해하고(`dec_atom`, `dec_add`, `dec_mul`, `dec_neg`), 반환 항등식 $t^{+} + u^{-} = u^{+} + t^{-}$를 `language.ring`의 정규화기로 증명한 뒤 `dec_eq`로 되돌린다. `of_nat(n)` 꼴의 항은 자연수 다항식으로 펼친다. 이때 $\mathrm{of\_nat}(S(m\,n + m + n))$은 $\mathrm{of\_nat}(S\,m) \cdot \mathrm{of\_nat}(S\,n)$으로 인수분해한 꼴을 먼저 시도한다 (`succ_prod`, `Rat`의 분모가 곱으로 남아 다항식이 작다). 실패하면 완전히 펼친 꼴로 다시 시도한다.
- 음수가 없는 부분항은 분해하지 않는다 ($t^{-}$가 없음). 양쪽 모두 음수가 없으면 $t = u$를 반환 항등식으로 바로 증명한다. 가설을 쓰는 등식 `linear(ctx, lhs, rhs, [(사실, 계수), …])`(lhs − rhs = Σ계수·(sₖ − tₖ))는 음수를 만들지 않도록 lhs + Σcₖtₖ = rhs + Σcₖsₖ를 증명한 뒤 `add_right_cancel`로 소거한다.
- `num.rat.ring_eq`는 같은 방법을 유리수 원자에 대해 먼저 쓰고, 실패하면 대표로 내려가(`Quotient.reduce_eq`) 분모를 곱한 정수 항등식으로 증명한다. 뒤의 방법은 `1/2 + 1/3 = 5/6` 같은 분수 계산을 처리하며, 원자마다 현재 목표에 대표를 추가한다.
- `language.ring`의 정규화기는 `Algebra`(상수와 보조 정리 이름의 묶음)를 받아 Nat 밖의 가환 반환에도 쓸 수 있다. 자연수에 대한 동작과 증명은 바뀌지 않는다. 정수에서는 인수분해한 분모가 원자 곱이 되므로 차수 한도를 16으로 둔다 (단위 단항식 한도 40은 같다).
- 크기 한도를 넘는 항등식은 `TacticError`이다. `ctx.ring`은 M12f에서 정수·유리수·실수로 확장하였고(§23), 일반 가환환의 `ctx.ring(using=h)`는 M13에서 더하였다(§24.6).

### 20.4. 정리 목록

| 분류        | `num.int`                                                                                                                                                                                                 | `num.rat`                                                                                                                     |
| ----------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------- |
| 표현        | `mk_eq`, `mk_surj`, `<op>_respects`, `<op>_mk`                                                                                                                                                            | 같음, `mk_zero`, `inv_mk_pos`·`inv_mk_zero`·`inv_mk_neg`                                                                      |
| 환·체 법칙  | `add_zero`, `zero_add`, `add_comm`, `add_assoc`, `add_neg`, `neg_neg`, `mul_one`, `one_mul`, `mul_comm`, `mul_assoc`, `mul_add`, `add_mul`, `mul_zero`, `zero_mul`, `add_left_cancel`, `add_right_cancel` | 같음 및 `mul_inv`, `inv_zero`, `zero_ne_one`, `neg_add`, `neg_mul`, `mul_neg`, `neg_mul_neg`                                  |
| 순서        | `le_refl`, `le_trans`, `le_antisymm`, `le_total`, `add_le_add_left`, `mul_nonneg`, `mul_pos`, `zero_lt_one`, `lt_irrefl`, `lt_iff_le_ne`, `of_nat_succ_pos`, `pos_ne_zero`                                | `le_refl`, `le_trans`, `le_antisymm`, `le_total`, `add_le_add_left`, `mul_nonneg`, `zero_lt_one`, `lt_irrefl`, `lt_iff_le_ne` |
| 결정 가능성 | `eq_dec`, `le_dec`, `lt_dec`, `sign_cases`                                                                                                                                                                | `eq_dec`, `le_dec`, `lt_dec`                                                                                                  |
| 정역·소거   | `mul_eq_zero`, `mul_right_cancel`, `mul_succ_cancel`, `of_nat_ne_neg`                                                                                                                                     | —                                                                                                                             |
| 매장        | `of_nat_inj`, `of_nat_add`, `of_nat_mul`, `of_nat_le`, `of_nat_lt`                                                                                                                                        | `of_int_inj`, `of_int_add`, `of_int_mul`, `of_int_neg`, `of_int_le`, `of_nat_inj`, `of_nat_add`, `of_nat_mul`, `of_nat_le`    |

결정 가능성 정리는 `classical.em` 없이 증명된다: 정수는 대표의 자연수 비교(`sign_cases`)로, 유리수는 $y - x$의 분자의 부호로 갈린다.

### 20.5. 결과

이 절은 비규범적이다 (2026-12-01).

| 항목                                   | `num.int`                                      | `num.rat` (가져온 `num.int` 포함)   | 예제 (`examples.numbers`) |
| -------------------------------------- | ---------------------------------------------- | ----------------------------------- | ------------------------- |
| 이 Theory의 선언                       | 73 (`typedef` 1, `spec` 4, 정리 68)            | 81 (`typedef` 1, `spec` 5, 정리 75) | 16                        |
| 검사 시간 (`check()`)                  | 약 1.5초                                       | 약 3초                              | 약 4초 (`axw check`)      |
| 인증서 (압축 JSON, 가져온 Theory 포함) | 약 2.1 MB                                      | 약 5.1 MB                           | 약 7.0 MB                 |
| 공리 의존                              | `arith` 공리 일부, `hol.funext`, `hol.propext` | 같음                                | 같음                      |

- **Lean 교차 검증** (Lean 4.36.0): 예제 인증서 전체(`num.int`, `num.rat`, 예제)를 내보낸 11 MB의 Lean 파일이 약 13초에 검사된다. 정리 227개의 `#print axioms`가 커널의 공리 의존과 일치하며(`propext`, `Quot.sound`. 후자는 Lean에서 `funext`의 근거이다), `Classical.choice`는 나타나지 않는다.
- **인증서 크기:** `thy.export`는 M12c부터 압축 JSON을 쓴다 (§8). 들여쓴 JSON으로는 `num.rat`의 인증서가 약 340 MB로 `axw verify`의 한도 64 MiB를 넘는다. M12d를 시작하며 증명 크기를 줄였다: 분모가 같은 분수는 분자만 비교하고(`Quotient`의 `direct`), `ring_eq`가 음수 없는 부분항을 분해하지 않으며, `linear`가 음수를 만들지 않는다. `num.rat`의 인증서가 약 19 MB에서 5.1 MB로, 검사 시간이 약 9초에서 3초로 줄었다.

## 21. 실수 라이브러리 (M12d)

> **상태:** 구현됨 (`axiomweave.lib.numbers.real`, M12d): 타입, 순서, 덧셈과 부호, 곱셈과 역수, 순서체 법칙, 유리수 매장과 조밀성, 아르키메데스 성질, 최소 상계, 음이 아닌 제곱근. 예제: [examples/numbers/reals.py](../examples/numbers/reals.py). 구성 경로는 [logic-spec.md §19.8](logic-spec.md#198-수-체계의-구성-경로)을 따른다. 단편 `L4T`, 외연 정책(`--policy extensional`, `classical.em` 포함)으로 검증한다.

### 21.1. 구성

- `num.real`의 `Real`은 $\mathit{Rat} \to \mathsf{Prop}$ 위의 `typedef`이며, 술어는 데데킨트 하절단의 네 조건이다: 비어 있지 않음 $\exists q.\, C\,q$, 진부분집합 $\exists q.\, \neg C\,q$, 아래로 닫힘 $\forall q\, r.\ C\,r \to q < r \to C\,q$, 최대 원소 없음 $\forall q.\ C\,q \to \exists r.\ C\,r \land q < r$.
- 원소가 곧 절단이므로 정수·유리수와 달리 대표와 대표자 독립성 정리가 없다. 연산은 결과 절단을 직접 쓰고, 그것이 절단임(닫힘)을 보인 뒤 T4와 상수 명세로 도입한다. 각 연산의 소속 정리 `mem_<op>`가 $q \in \mathrm{op}(\bar x) \leftrightarrow \ldots$를 준다.

| 연산         | 결과 절단                                                                                                                    |
| ------------ | ---------------------------------------------------------------------------------------------------------------------------- |
| `of_rat(a)`  | $\{q \mid q < a\}$                                                                                                           |
| `add(x, y)`  | $\{q \mid \exists a\, b.\ a \in x \land b \in y \land q < a + b\}$                                                           |
| `neg(x)`     | $\{q \mid \exists r.\ 0 < r \land -q - r \notin x\}$                                                                         |
| `pmul(x, y)` | $\{q \mid q < 0 \lor \exists a\, b.\ 0 < a \in x \land 0 < b \in y \land q < a b\}$ (양의 부분끼리의 곱)                     |
| `pinv(x)`    | $\{q \mid q < 0 \lor (\exists p.\ 0 < p \in x) \land \exists u.\ 0 < u \land u \notin x \land q u < 1\}$ ($x > 0$이면 $1/x$) |
| `sqrt(x)`    | $\{q \mid q < 0 \lor q^2 \in x\}$ ($x \ge 0$이면 $\sqrt{x}$)                                                                 |

- 같은 절단의 실수는 같다 (`ext`, T2와 `hol.funext`, `hol.propext`).
- **곱셈 (차의 표현):** `pmul`은 두 수의 양의 부분만 곱하므로 모든 실수에 대해 절단이며, 음이 아닌 실수 위에서 가환·결합·분배 법칙을 만족한다(`pmul_comm`, `pmul_assoc`, `pmul_add`, `pmul_one`). 모든 실수는 음이 아닌 두 수의 차 $x = x^+ - x^-$이고($x^+ = \mathrm{pmul}(x, 1)$, $x^- = \mathrm{pmul}(-x, 1)$, `decompose`), 곱은 상수 명세로 $x y = (\mathrm{pmul}(x, y) + \mathrm{pmul}(-x, -y)) - (\mathrm{pmul}(x, -y) + \mathrm{pmul}(-x, y))$이다. 핵심 정리 `mul_rep`은 $a, b, c, d \ge 0$에서 $(a - b)(c - d) = (\mathrm{pmul}(a, c) + \mathrm{pmul}(b, d)) - (\mathrm{pmul}(a, d) + \mathrm{pmul}(b, c))$이며, 체 법칙은 정수를 자연수 쌍에서 만들 때처럼 이것과 `pmul`의 반환 법칙에서 나온다. 부호에 따른 경우 나눔은 `decompose`(그리고 `pmul_plus_part`)에서만 쓴다.
- **역수:** `inv(x) = pinv(x) − pinv(−x)`(상수 명세)이다. $x \le 0$이면 `pinv(x) = 0`이므로 `inv(0) = 0`이고, `div(x, y) = x · inv(y)`이다 (유리수의 규약과 같다).
- **고전 논리:** Theory는 `classical`을 가져온다. 순서의 전순서성(`le_total`), `lt_iff_le_ne`의 ← 방향, 절단의 경계 근방에 유리수가 있음(`approx`), $x + (-x) = 0$(`add_neg`)이 `classical.em`에 의존하고, 이를 쓰는 정리(덧셈군·체 법칙, `decompose`, 역수와 제곱근)가 의존을 물려받는다. `pinv`의 절단은 "양의 원소가 있는가"로 경우를 나누므로 `pinv_exists`도 `classical.em`을 쓴다. `pmul`의 법칙, 완비성, 절단 보조 정리, `of_rat_pmul`에는 `classical.em`이 없다. 선택 원리는 쓰지 않는다.

### 21.2. API

| 이름                                                                                  | 의미                                                                                |
| ------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------- |
| `mem(x, q)`                                                                           | $q$가 $x$의 절단에 속함 ($q < x$)                                                   |
| `le(x, y)` (축약)                                                                     | $\forall q.\ \mathrm{mem}(x, q) \to \mathrm{mem}(y, q)$                             |
| `lt(x, y)` (축약)                                                                     | $\exists q.\ \mathrm{mem}(y, q) \land \neg\mathrm{mem}(x, q)$                       |
| `of_rat`, `add`, `neg`, `mul`, `inv`, `sqrt` (명세 상수), `sub`, `div`, `zero`, `one` | 위의 연산, $x - y = x + (-y)$, $x / y = x \cdot y^{-1}$, `of_rat(0)`, `of_rat(1)`   |
| `pmul`, `pinv` (명세 상수), `plus_part`, `minus_part`                                 | 양의 부분의 곱과 역수, $x^+$, $x^-$                                                 |
| `is_upper(S, u)`                                                                      | $u$가 집합 $S : \mathit{Real} \to \mathsf{Prop}$의 상계                             |
| `ring_eq(ctx, t, u)`, `linear(ctx, lhs, rhs, facts)`                                  | 실수 원자 위의 가환환 항등식, 가설의 일차 결합으로 등식 (`num.rat`과 같은 정규화기) |
| `group_eq(ctx, t, u)`                                                                 | 덧셈군 항등식 (곱은 원자)                                                           |

**완비성**은 정리 `lub_exists`로만 제공한다: 비어 있지 않고 위로 유계인 집합 $S$에 최소 상계가 있다. 상한은 절단들의 합집합 $\{q \mid \exists x.\ S\,x \land q \in x\}$이며, 이를 $k = 0$인 T4로 실수로 만든다. 선택과 `classical.em`을 쓰지 않는다. 전체 함수 `sup`은 두지 않는다 (필요하면 M12e에서 규약과 함께 명세한다).

### 21.3. 정리 목록

| 분류           | 정리                                                                                                                                                                                                                                         |
| -------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 절단           | `cut_nonempty`, `cut_proper`, `cut_down`, `cut_open`, `below_of_out`, `out_pos`, `ext`                                                                                                                                                       |
| 순서           | `le_refl`, `le_trans`, `le_antisymm`, `le_total`, `lt_irrefl`, `le_of_lt`, `lt_iff_le_ne`, `add_le_add_left`, `add_nonneg`, `le_add_of_nonneg`, `neg_nonpos`, `neg_nonneg`, `zero_lt_one`, `zero_ne_one`                                     |
| 덧셈군         | `add_comm`, `add_assoc`, `add_zero`, `zero_add`, `add_right_comm`, `add_neg`, `approx`, `neg_unique`, `neg_neg`, `neg_zero`, `neg_add`, `add_right_cancel`                                                                                   |
| 양의 부분의 곱 | `pmul_comm`, `pmul_assoc`, `pmul_add`, `pmul_add_left`, `pmul_one`, `pmul_zero` ($x \le 0$이면 0), `pmul_nonneg`, `pmul_mono`, `pmul_of_lt`, `pmul_plus_part`, `decompose`                                                                   |
| 곱셈           | `mul_rep`, `mul_comm`, `mul_assoc`, `mul_add`, `add_mul`, `mul_one`, `one_mul`, `mul_zero`, `zero_mul`, `mul_right_comm`, `mul_neg`, `neg_mul`, `neg_mul_neg`, `mul_of_nonneg`                                                               |
| 순서체         | `mul_pos`, `mul_nonneg`, `mul_inv` ($x \ne 0 \to x \cdot x^{-1} = 1$), `inv_zero`, `pmul_pinv`, `pinv_zero`, `pinv_nonneg`                                                                                                                   |
| 유리수         | `of_rat_lt` ($a < b \leftrightarrow$ `of_rat` a < `of_rat` b), `of_rat_inj`, `of_rat_add`, `of_rat_neg`, `of_rat_mul`, `of_rat_nonneg`, `of_rat_pmul`, `rat_dense` (두 실수 사이의 유리수), `archimedean` (모든 실수는 어떤 자연수보다 작다) |
| 완비성         | `lub_exists`                                                                                                                                                                                                                                 |
| 제곱근         | `sqrt_nonneg`, `sqrt_mul_self` ($x \ge 0 \to \sqrt{x}\sqrt{x} = x$), `sqrt_unique` ($y \ge 0 \land y y = x \to y = \sqrt{x}$)                                                                                                                |

`num.rat`에 순서 보조 정리를 더하였다. 1단계: `lt_trans`, `lt_of_lt_of_le`, `lt_of_le_of_lt`, `lt_or_le`, `le_lt_or_eq`, `not_lt_of_le`, `add_lt_add_left`, `add_lt_add`, `add_pos`, `lt_add_pos`, `sub_pos`, `sub_lt_self`, `neg_lt_neg`, `mid_gt`·`mid_lt`(중점 `mid(a, b)` = (a + b)/2), `half_pos`, `half_add_half`, `mul_lt_mul_pos`, `archimedean`, `of_nat_succ`, `add_right_cancel`과 `linear`(가설의 일차 결합으로 등식을 증명). 2단계: `mul_pos`, `add_pos_of_nonneg`, `inv_pos`, `mul_lt_mul`, `sq_lt`, `lt_mul_of_le`, `mul_approx`, `nonneg_split`, 그리고 역수와 제곱근의 추정 `fraction_exists`, `sq_open`, `inv_step`, `inv_approx`, `sq_step`, `sq_approx`.

### 21.4. 결과

이 절은 비규범적이다 (2026-12-01).

- `num.real`의 선언 110개(`typedef` 1, `spec` 8, 정리 101), 가져온 Theory를 포함한 검사 약 10초, 인증서(압축 JSON) 약 18 MB. 그중 `num.real`은 약 5.8 MB, `num.rat`은 약 10 MB이다.
- **Lean 교차 검증** (Lean 4.36.0): `num.real` 인증서 전체가 약 1분에 검사되고 `#print axioms`가 커널과 일치한다. `Classical.choice`는 `classical.em`을 쓰는 정리와 `classical.dne`, `classical.peirce`에만 나타난다. Lean은 `Classical.em`을 `Classical.choice`로 증명하기 때문이며(interop-spec §3.6의 대응), AxiomWeave의 공리 의존에는 선택 원리가 없다. 예외로 `mem_pinv`, `pinv_nonneg`, `pinv_zero`는 커널에서는 `classical.em`에 의존하지만 Lean에서는 `Classical.choice`가 없다: 명세 상수는 Lean에서 법칙과 함께 매개변수가 되므로(logic-spec §19.6), 법칙만 쓰는 정리는 존재 정리의 공리를 물려받지 않는다. 커널의 의존 집합이 더 보수적이다.
- **증명 크기:** 실수 증명에 필요한 유리수 항등식은 원자에 대한 ∀-보조 정리로 한 번 증명하고 인스턴스로 쓴다 (`gap_two`, `gap_neg`, `two_quarters`, `half_quarter`). 역수와 제곱근의 ε 추정도 ε을 존재 정리 뒤에 감춘 유리수 보조 정리(`inv_approx`, `sq_approx`)로 둔다. 중점이나 ε 같은 합성 항을 그대로 두면 정규화기가 리터럴 1/2를 원자로 다루다가 대표에 의한 증명으로 물러나, 한 정리가 2 GB를 넘었다. 이런 값은 존재 명제에서 새 변수로 얻고 필요한 성질만 가설로 남긴다.
- 덧셈군 정규화기(`group_eq`)는 `num.rat`의 정규화기를 곱셈 없이 쓰며, 곱셈 법칙을 증명한 뒤 같은 정규화기로 실수의 `ring_eq`를 만든다 (`dec_*` 보조 정리).

## 22. 기초 해석학 라이브러리 (M12e)

> **상태:** 구현됨 (`axiomweave.lib.numbers.analysis`, M12e): 절댓값, 수열의 수렴, 극한의 유일성과 사칙 연산 법칙, 코시 완비성, 연속성과 그 연산·합성 법칙, 닫힌 구간의 중간값 정리. 최댓값 정리는 선택 과제로 남긴다. 예제: [examples/numbers/analysis.py](../examples/numbers/analysis.py). 단편 `L4T`, 외연 정책(`--policy extensional`)으로 검증한다.

### 22.1. 정의

- `num.analysis`는 `num.real`을 가져온다. 수열은 함수 $\mathit{Nat} \to \mathit{Real}$(`Seq`)이다.
- **절댓값** `abs`는 상수 명세이며 법칙은 $|x| = x^+ + x^-$이다 (`plus_part`, `minus_part`). 새 상수는 이것 하나이다.
- **수렴**은 Nat의 `le`처럼 커널 밖의 약어이다 (M12a 결정 D3에 따라 고차 명시 정의는 없다). `tends(s, l)`은 다음 명제를 만든다.

  $$\forall e.\ 0 < e \to \exists N.\ \forall n.\ N \le n \to |s\,n - l| < e$$

  **코시 수열** `cauchy(s)`도 약어이다: $\forall e.\ 0 < e \to \exists N.\ \forall m.\ N \le m \to \forall n.\ N \le n \to |s\,m - s\,n| < e$.

  `eventually(p)`($p : \mathit{Nat} \to \mathsf{Prop}$)는 $\exists N.\ \forall n.\ N \le n \to p\,n$이고, $N \le n$은 `arith.order`와 같이 $\exists k.\ N + k = n$이다. 두 약어는 인자의 정렬을 검사하며, 묶는 변수의 이름은 인자의 자유 변수를 피한다.
- **연속성**도 약어이다. `continuous_at(f, x)`는 $\forall e.\ 0 < e \to \exists d.\ 0 < d \land \forall y.\ |y - x| < d \to |f\,y - f\,x| < e$, `continuous_on(f, a, b)`는 구간 안으로 제한한 연속성 $\forall x \in [a, b].\ \forall e > 0.\ \exists d > 0.\ \forall y \in [a, b].\ |y - x| < d \to |f\,y - f\,x| < e$이다. `near(x, p)`($p : \mathit{Real} \to \mathsf{Prop}$)는 $\exists d.\ 0 < d \land \forall y.\ |y - x| < d \to p\,y$이다. 함수는 $\mathit{Real} \to \mathit{Real}$ 항이며 함수 연산도 람다 항으로 쓴다: `Lam(y, mul(f(y), g(y)))`.
- 수열 연산은 람다 항으로 쓴다: `Lam(n, add(s(n), t(n)))`. 항은 늘 β-정규형이므로 정리를 람다 항으로 인스턴스화한 결과가 약어로 만든 명제와 α 동치이다.
- **고전 논리:** 부호에 따른 경우 나눔(`le_total`, `lt_or_le`)과 `num.real`의 체 법칙이 `classical.em`을 쓴다. 절단에서 직접 증명한 순서 정리(`lt_trans`, `lt_of_lt_of_le`, `lt_of_le_of_lt`), `abs_exists`, `eventually_and`, 그리고 ε과 δ만 전달하는 `continuous_id`, `continuous_comp`, `tends_comp`, `continuous_on_of_at`에는 `classical.em`이 없다. 선택 원리는 쓰지 않는다.

### 22.2. API

| 이름                                                                 | 의미                                                                                    |
| -------------------------------------------------------------------- | --------------------------------------------------------------------------------------- |
| `Seq`                                                                | 정렬 $\mathit{Nat} \to \mathit{Real}$                                                   |
| `abs_(x)`                                                            | $\lvert x \rvert$ (명세 상수 `abs`)                                                     |
| `tends(s, l)` (축약)                                                 | $s \to l$                                                                               |
| `cauchy(s)` (축약)                                                   | $s$는 코시 수열                                                                         |
| `Fn`                                                                 | 정렬 $\mathit{Real} \to \mathit{Real}$                                                  |
| `continuous_at(f, x)`, `continuous_on(f, a, b)`, `near(x, p)` (축약) | 점에서의 연속, 구간에서의 (상대) 연속, $x$의 근방에서 $p$                               |
| `eventually(p)` (축약)                                               | 충분히 큰 모든 $n$에서 $p\,n$                                                           |
| `lt_by(ctx, lo, hi, gap, pos, facts=())`, `le_by(…)`                 | $0 < \mathit{gap}$(또는 $0 \le$)과 환 항등식 $lo + gap = hi$에서 $lo < hi$($lo \le hi$) |
| `gap_pos`, `gap_nonneg`                                              | $lo < hi$에서 $0 < hi - lo$ (≤도 같음)                                                  |
| `half(ctx, t, pos)`                                                  | $0 < t$에서 새 변수 $d$와 $0 < d$, $d + d = t$                                          |
| `both(ctx, (f₁, p₁), (f₂, p₂))`                                      | `eventually(p₁)`, `eventually(p₂)`에서 `eventually(λn. p₁ n ∧ p₂ n)`                    |
| `close(ctx, fact, s, l, e, pos)`                                     | `tends(s, l)`과 $0 < e$에서 `eventually(λn.                                             | s n − l | < e)` |

### 22.3. 정리 목록

| 분류        | 정리                                                                                                                                                                                                                                                                                                   |
| ----------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| 순서        | `lt_trans`, `lt_of_lt_of_le`, `lt_of_le_of_lt`, `lt_or_le`, `add_lt_add_left`, `lt_add_pos`, `sub_pos`, `sub_nonneg`, `add_pos`, `add_pos_of_nonneg`, `add_lt_add`, `add_lt_add_of_lt_of_le`, `add_le_add`                                                                                             |
| 곱과 순서   | `mul_le_mul_right`, `mul_le_mul` ($0 \le x \le y$, $0 \le u \le v$에서 $xu \le yv$), `mul_lt_mul`, `inv_pos`, `scale_exists` ($0 < k$, $0 < e$이면 $d k = e$인 $d > 0$)                                                                                                                                |
| 절댓값      | `abs_of_nonneg`, `abs_of_nonpos`, `abs_nonneg`, `le_abs`, `neg_le_abs`, `abs_lt`, `abs_le`, `abs_zero`, `abs_neg`, `abs_sub_comm`, `abs_add` (삼각 부등식), `abs_add_lt`, `abs_mul`, `abs_pos`, `ne_zero_of_abs_pos`, `zero_of_small` (모든 $e > 0$에 대해 $\lvert x \rvert < e$이면 $x = 0$)          |
| 수열        | `eventually_and`, `tends_unique`, `tends_const`, `tends_add`, `tends_neg`, `tends_sub`, `tends_bounded` (수렴하는 수열은 결국 유계), `tends_mul`, `tends_inv` ($L \ne 0$), `tends_div` ($M \ne 0$)                                                                                                     |
| 완비성      | `abs_sub_lt`, `abs_sub_le_of`, `tends_cauchy` (수렴하면 코시), `cauchy_tends` (코시이면 수렴), `cauchy_iff_tends`                                                                                                                                                                                      |
| 추정        | `abs_sub_lt_of`, `abs_abs_sub_le` (역삼각 부등식), `min_exists`, `mul_close`, `inv_close` (곱과 역수의 균등 추정)                                                                                                                                                                                      |
| 연속성      | `near_and`, `continuous_const`, `continuous_id`, `continuous_abs`, `continuous_add`, `continuous_neg`, `continuous_sub`, `continuous_mul`, `continuous_inv` ($f\,x \ne 0$), `continuous_div` ($g\,x \ne 0$), `continuous_comp`, `tends_comp` ($s \to x$이면 $f(s\,n) \to f\,x$), `continuous_on_of_at` |
| 중간값 정리 | `intermediate_value`: $a \le b$, $f$가 $[a, b]$에서 연속, $f\,a \le v \le f\,b$이면 $f\,c = v$인 $c \in [a, b]$가 있다                                                                                                                                                                                 |

**코시 완비성의 구성:** 코시 수열 $s$의 극한은 결국 하계인 실수들의 집합 $S = \{x \mid \text{결국 } x \le s\,n\}$의 최소 상계(하극한)이다. 코시 조건을 $e = 1$에 적용한 $N_0$에서 $s\,N_0 - 1 \in S$이고 $s\,N_0 + 1$은 $S$의 상계이므로 `lub_exists`가 상한 $L$을 준다 (존재 명제를 풀 뿐 선택은 쓰지 않는다). $e/2$의 코시 조건을 만족하는 $N$에서 $s\,N - e/2 \le L \le s\,N + e/2$이고, 삼각 부등식으로 $n \ge N$이면 $|s\,n - L| < e$이다. 로드맵은 상극한을 적었으나 대칭인 하극한을 쓴다.

**중간값 정리의 구성:** $c$는 $\{x \in [a, b] \mid f\,x \le v\}$의 최소 상계이다 (`lub_exists`, 선택 없음). $f\,c < v$이면 $c$의 근방에서 $f < v$이므로 $c$보다 큰 원소가 있고, $f\,c > v$이면 $c - d/2$가 더 작은 상계가 되어 모순이다. 두 경우를 `lt_or_le`로 배제한다.

### 22.4. 결과

이 절은 비규범적이다 (2026-12-02).

- 1단계: `num.analysis`의 선언 46개(`spec` 1, 정리 45), 가져온 Theory를 포함한 검사 약 10초, 인증서 약 19.6 MB(그중 `num.analysis`는 약 1.7 MB).
- **Lean 교차 검증:** 인증서 전체가 약 1분에 검사되고 `#print axioms`가 커널과 일치한다. `Classical.choice`는 커널에서 `classical.em`에 의존하는 정리에 정확히 나타난다.
- 2단계: 선언 51개(`spec` 1, 정리 50), 인증서 약 20.0 MB(그중 `num.analysis`는 약 2.1 MB), Lean 교차 검증 약 1분이며 `Classical.choice`가 커널의 `classical.em` 의존과 일치한다. 코시 완비성의 정리들도 `classical.em`에 의존한다(삼각 부등식과 체 법칙).
- 3단계: 선언 70개(`spec` 1, 정리 69), 인증서 약 21.1 MB(그중 `num.analysis`는 약 3.2 MB), 검사 약 10초, Lean 교차 검증 약 1분이며 `Classical.choice`가 커널의 `classical.em` 의존과 일치한다. ε과 δ만 전달하는 `continuous_id`, `continuous_comp`, `tends_comp`, `continuous_on_of_at`에는 `classical.em`이 없다. 예제는 연속성과 중간값 정리로 $c^2 = 2$인 $c \in [0, 2]$를 얻는다.
- **증명 방식:** 부등식은 "양수인 차 + 환 항등식"(`lt_by`, `le_by`)으로, ε의 분배는 존재 정리 `scale_exists`가 주는 새 변수로 한다. 역수의 극한은 분모 $|s\,n| > |L|/2$를 귀류법으로 얻고, $(1/s\,n - 1/L)\, s\,n\, L = L - s\,n$을 `linear`로 증명해 역수의 단조성 없이 추정한다.

## 23. 수 표기와 자동화 (M12f)

> **상태:** 구현됨 (M12f): 수 표기, `ctx.ring`의 `Int`·`Rat`·`Real` 확장, 선형 산술 `ctx.linarith`, 수 체계의 반례 탐색. 예제: [examples/numbers/notation.py](../examples/numbers/notation.py).

### 23.1. 수 표기

- 모듈 `axiomweave.language.notation`에 수 체계가 자기 정렬의 연산을 등록한다: 덧셈, 곱셈, 부호, 순서(`le`, `lt`), Python `int`를 리터럴로 바꾸는 함수, 그리고 선택적으로 환 증명기와 SymPy 사전 판정용 보기(view). `Nat`은 `arith`(덧셈, 곱셈, 리터럴)와 `arith.order`(순서)가, `Int`·`Rat`·`Real`은 `num.int`·`num.rat`·`num.real`이 등록한다.
- `Term`의 연산자는 그 항의 정렬에 등록된 연산으로 항을 만든다. 표기는 라이브러리의 상수와 약어를 쓸 뿐 커널과 인증서에는 아무것도 더하지 않는다.

| 표기                                 | 의미                                                              |
| ------------------------------------ | ----------------------------------------------------------------- |
| `s + t`, `s * t`                     | 등록된 덧셈, 곱셈                                                 |
| `-s`, `s - t`                        | 부호, $s + (-t)$ (`Nat`에는 없음)                                 |
| `s ** k`                             | $k \ge 0$인 Python 정수 지수: `1`, `s`, `s * s`, `(s * s) * s`, … |
| `s < t`, `s <= t`, `s > t`, `s >= t` | `lt(s, t)`, `le(s, t)`, `lt(t, s)`, `le(t, s)`                    |
| `s + 1`, `2 * s`, `0 <= s`           | Python 정수는 상대 항의 정렬의 리터럴이 된다                      |

- 리터럴: `Nat`은 숫자(`succ`의 반복)이고, `Int`·`Rat`·`Real`은 0과 1의 합과 곱으로 만든 이진 표현($2k$ 또는 $2k + 1$)이어서 정규화기가 계수로 계산한다 (`Real(n)`도 같다). 명시적 리터럴 `Int(n)`, `Rat(n)`은 종전대로 단항 숫자를 쓴다. 유리 상수 `of_rat(p/q)`는 실수 정규화기에서 원자이다 (결정 2026-12-02: 실수의 상수는 정수만 수로 다룬다).
- `==`는 그대로 구조적 동일성이고 수학적 등식은 `Eq`이다. 서로 다른 정렬의 항을 섞거나, 등록되지 않은 정렬에 연산자를 쓰거나, `int`가 아닌 Python 수를 쓰면 `AxwTypeError`이다. 비교의 결과는 `Prop`이므로 연쇄 비교(`a < b < c`)는 진리값 변환에서 거부된다.

### 23.2. `ctx.ring`의 확장

- `ctx.ring()`과 `ctx.ring_eq(t, u)`는 `Nat`에서는 종전과 같고(interop-spec §5), 그 밖의 정렬에서는 등록된 환 증명기를 쓴다: `num.int.ring_eq`, `num.rat.ring_eq`(유리수 리터럴을 대표로 계산), `num.real.ring_eq`. 증명은 각 수 체계의 검증된 법칙으로 만들어지고 커널이 검사한다.
- SymPy가 있으면 먼저 등록된 보기로 두 변을 유리 계수 다항식으로 읽어 항등식인지 판정한다. 아니면 `TacticError: ring: not a ring identity: lhs - rhs = …`이다. SymPy가 없으면 사전 판정을 건너뛰고 증명기만으로 판정한다.
- 사전 판정이 항등식이라 해도 증명기가 재구성하지 못하면 `TacticError: ring: could not rebuild the identity in …`이며 정리는 검증되지 않는다 (잘못된 후보의 거부).
- 정수·유리수·실수 라이브러리는 SymPy 없이 검증된다. M12f에서 `num.int`, `num.rat`의 Nat 항등식 증명을 `ctx.ring_eq`(SymPy 필수) 대신 SymPy를 쓰지 않는 정규화기 `prove_equal`로 바꾸었다. 증명 단계가 같으므로 인증서는 바이트 단위로 같다.
- `ctx.prove`의 `ring` 계획은 종전대로 `Nat` 등식에만 시도한다.

### 23.3. README 예제

README §4.2–4.3의 예정 API는 그대로 구현하지 않고 실제 API로 고쳤다: 변수는 `Var(name, Real)`, `Real`은 `axiomweave.lib.numbers.real`에서 가져오고, $x^2 \ge 0$은 `num.analysis.sq_nonneg`을 `ctx.spec`으로 쓴다. 매개변수를 받는 정리 선언과 `sq_nonneg(x)` 같은 적용 표기는 별도 설계가 필요하여 후속 과제로 남긴다.

### 23.4. 선형 산술 `ctx.linarith`

| 전술                           | 현재 목표                                                     | 결과                                                                       |
| ------------------------------ | ------------------------------------------------------------- | -------------------------------------------------------------------------- |
| `ctx.linarith(using=())`       | $a < b$, $a \le b$, $a = b$ 또는 $\bot$ (`Int`·`Rat`·`Real`)  | 문맥의 가정과 `using`의 비교·등식에서 선형으로 따라 나오면 목표를 닫는다   |

- **범위:** 양화사 없는 목표와 가정. 가정 가운데 그 정렬의 `lt`, `le`, 등식만 쓰고 나머지는 무시한다. 항은 등록된 보기로 읽으며, 상수가 아닌 두 항의 곱(예: $x y$, $x^2$)과 역수 등은 원자이다 (로드맵의 "가변 항끼리의 곱 제외"). 그러므로 $0 \le x^2$ 같은 비선형 사실은 `using`으로 넘겨야 한다. 실수의 유리 상수 `of_rat(p/q)`도 원자이다 (§23.1).
- **증명 후보:** 목표를 부정해 가정에 넣고(`lt_or_le`), 모든 가정을 $0 < b - a$ 또는 $0 \le b - a$로 바꾸고(등식은 두 부등식), $0 < 1$을 더한 뒤, 유리수(`Fraction`)로 정확한 푸리에–모츠킨 소거를 하여 $0 < 0$이 되는 음이 아닌 계수(파르카스 증명서)를 찾는다. 외부 도구는 쓰지 않는다. 한도는 제약 400개, 가정 40개이며(`MAX_CONSTRAINTS`, `MAX_HYPOTHESES`) 넘으면 `TacticError`이다. 증명서가 없으면 `TacticError: linarith: no linear combination of the hypotheses proves the goal`이다.
- **재구성:** 계수를 정수로 맞춘 뒤 각 가정 $0 < g$를 $0 < B(c) \cdot g$로 바꾼다($B(c)$는 이진 숫자 `mul_pos`, `mul_nonneg`). 그 합 $T$에 대해 $0 < T$를 얻고, $T = 0$을 증명해 $0 < 0$의 모순을 만든다. 각 수 체계는 규칙 묶음 `LinearLaws`(`zero_lt_one`, `lt_or_le`, `sub_pos`, `add_pos`, `mul_pos` 등)를 등록한다. 정수에는 이를 위해 `le_of_lt`, `lt_or_le`(`classical.em` 없이), `sub_pos`, `sub_nonneg`, `add_pos`, `add_pos_of_nonneg`, `add_nonneg`을, 유리수에는 `sub_nonneg`, `add_nonneg`을 더하였다. 실수의 규칙은 순서 보조 정리가 있는 `num.analysis`가 등록하므로, 실수의 `linarith`는 `num.analysis`를 가져와야 한다.
- **이진 계수 정규화기 (`axiomweave.language.linform`):** $T = 0$은 수 체계의 `ring_eq`가 아니라 선형 정규화기로 증명한다. `ring_eq`의 반환 정규형은 계수 $c$를 단위 단항식 $c$개로 세므로 상수가 10만 넘어도 크기 한도(40)에 걸린다. 선형 정규화기는 $T$를 $\sum c_i a_i + k$로 바꾸며 계수를 이진 숫자 $B(0) = 0$, $B(1) = 1$, $B(n) = (1 + 1) \cdot B(n \operatorname{div} 2) + B(n \bmod 2)$로 쓴다. 각 단계는 변수 몇 개짜리 항등식(예: $(2x + 1) + (2y + 1) = 2((x + y) + 1) + 0$) 32개의 인스턴스이며, 이 항등식은 각 수 체계 Theory에 정리 `lin_<이름>`으로 한 번 선언되어 그 Theory의 `ring_eq`로 증명된다 (`num.int`, `num.rat`, 실수는 `num.analysis`). 그래서 증명은 계수의 자릿수에 비례한다.
- **분수 상수:** 유리수의 분수 리터럴(예: `Rat(1, 2)`)이 있으면 소거는 분수 계수로 하고 $T = 0$은 `num.rat.ring_eq`(대표에 의한 계산)로 증명한다. 정확하지만 증명이 크다 (아래 측정).
- 정수·유리수 표기의 Python 정수도 실수처럼 0과 1의 이진 표현이다 (M12f 2단계). `Int(n)`, `Rat(n)` 리터럴은 종전대로이다.

**측정** (2026-12-02, 비규범): 정리 하나의 인증서 크기. 실수 $x < y \le z \Rightarrow x < z$ 0.09 MB, 실수 상수 3 이하 0.06–0.25 MB, 정수 상수 10 0.29 MB, 실수 상수 1000 2.4 MB(정수 1.5 MB), 유리수 분수 상수(`Rat(1, 2)`) 9.5 MB. 상수 1000은 2단계 이전 방식(단위 계수의 `ring_eq`)으로는 한도를 넘거나 재귀 깊이를 초과했다. `lin_` 항등식 96개(세 수 체계)는 합쳐 약 1.3 MB이다.

### 23.5. 수 체계의 반례 탐색과 측정 (M12f 3단계)

- `ctx.counterexample()`과 `counterexample()`은 `Int`·`Rat`·`Real`의 목표를 Z3 정수·실수 산술로 번역한다 (interop-spec §4.7). 번역은 표기의 연산, 비교, 리터럴, `inv`, `abs`만 다루며 `Rat`은 양화사 없는 명제와 유리수 모델로 제한한다. 반례는 증명이 아니며 검증 상태를 바꾸지 않는다.
- `ctx.prove()`의 조기 반박(ai-spec §8.4)은 이 번역이 적용되는 수 체계 목표에도 쓰인다. 환경의 공리 조건은 표준 공리에 외연 공리를 더한 것이다.
- **외부 도구가 없는 환경:** SymPy와 Z3가 모두 없어도 수 체계 라이브러리, 수동 증명, `ring`(사전 판정 생략), `linarith`, `prove`(반례 탐색 생략)가 동작한다 (`tests/unit/test_smt_numbers.py`). `counterexample`만 `BackendUnavailableError`로 설치를 안내한다.

**자동 증명 결과와 성능** (비규범, 2026-12-02, 같은 기계에서 M12f 직전 커밋 `59e5f45`와 번갈아 3회씩): `dev` 모음(90문제 × 풀이기 5개)은 3회씩, `eval` 모음(160문제 × 풀이기 5개)은 1회씩 실행하였다. 모든 문제와 풀이기에서 결과가 이전과 같고 반복 사이에도 같다 (`dev`: `portfolio` 75/75, `prove` 74/75, `auto` 37, `ring` 13, `search` 2; `eval`: `prove` 17/160). `dev`의 풀이기별 합계 시간(평균 ±표준편차, 3회)은 `prove` 83.8 ±3.6초 → 83.5 ±2.1초, `portfolio` 107.7 ±2.7초 → 105.6 ±1.5초, `auto` 23.7 ±1.0초 → 23.9 ±1.2초로 차이가 편차 안에 있다. 수 체계 번역은 typedef가 없는 기존 문제의 경로를 바꾸지 않으므로, 기존 문제에서는 성능 변화가 없다. `eval`의 시간은 다른 작업과 겹쳐 측정하였으므로 결과 비교에만 쓴다.

## 24. 대수 구조 라이브러리 (M13)

> **상태:** 구현됨 (`axiomweave.lib.algebra`, M13, 2026-12-03). 예제: [examples/algebra/structures.py](../examples/algebra/structures.py). 결정(2026-12-03): 구조는 연산을 명시적 인자로 받는 커널 밖의 약어와 그 위의 구조 묶음(Python 객체), 체의 역원은 전체 함수 `inv`(0에서의 값은 제약하지 않음), 유한성이 필요한 정리(라그랑주 정리, 유한체)는 M14로 미룸, 수 체계의 전용 `ring` 증명기는 그대로 두고 인스턴스 정리는 별도 Theory에 둠. 커널은 바꾸지 않는다. 모듈은 `axiomweave.lib.algebra`이다.

### 24.1. 표현

- 구조는 운반 집합을 종 매개변수 `A`로, 연산을 명시적 인자로 받는 술어이다. 예: `is_group(mul, one, inv)`는 결합 법칙·항등원·역원의 연언이다. 정리는 $\forall \mathit{mul}\ \mathit{one}\ \mathit{inv}.\ \mathrm{is\_group}(\mathit{mul}, \mathit{one}, \mathit{inv}) \to \cdots$ 꼴의 종 매개변수 정리이며 단편은 `L4`이다.
- 구조 술어는 `hol.set`의 연산이나 `num.analysis`의 `tends`처럼 **커널 밖의 약어**이다. 커널 정의(`thy.define`)는 종 매개변수를 받지 않으므로 커널 정의로 둘 수 없다. 약어는 명제를 만들 뿐 인증서에 아무것도 더하지 않는다. 묶는 변수의 이름은 인자의 자유 변수를 피한다.
- 연산은 함수 타입의 항이다: 이항 연산 $A \to A \to A$, 단항 연산 $A \to A$, 상수 $A$, 순서 $A \to A \to \mathsf{Prop}$. 수 체계의 상수는 람다로 넘긴다: `Lam([x, y], add(x, y))`. 항은 늘 β-정규형이므로 인스턴스의 명제는 수 체계의 연산으로 바로 쓰인다.
- 구조의 포함 관계는 연언의 왼쪽 성분으로 나타낸다. 예: `is_group(mul, one, inv)`의 가장 안쪽 왼쪽 성분은 `is_monoid(mul, one)`이므로 `ctx.and_left`로 군에서 모노이드를 꺼낸다.
- 타입 클래스, 레코드, 구조의 자동 추론은 두지 않는다. 레코드는 M14의 귀납적 자료형 뒤에 검토한다.

### 24.2. 구조 술어

| 약어                                                  | 명제                                                                                                                                                                                                         |
| ----------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `is_assoc(op)`                                        | $\forall x\,y\,z.\ op\,(op\,x\,y)\,z = op\,x\,(op\,y\,z)$                                                                                                                                                    |
| `is_comm(op)`                                         | $\forall x\,y.\ op\,x\,y = op\,y\,x$                                                                                                                                                                         |
| `is_monoid(mul, one)`                                 | $(\mathrm{is\_assoc}(mul) \land \forall x.\ mul\,one\,x = x) \land \forall x.\ mul\,x\,one = x$                                                                                                              |
| `is_comm_monoid(mul, one)`                            | $\mathrm{is\_monoid}(mul, one) \land \mathrm{is\_comm}(mul)$                                                                                                                                                 |
| `is_group(mul, one, inv)`                             | $(\mathrm{is\_monoid}(mul, one) \land \forall x.\ mul\,(inv\,x)\,x = one) \land \forall x.\ mul\,x\,(inv\,x) = one$                                                                                          |
| `is_comm_group(mul, one, inv)`                        | $\mathrm{is\_group}(mul, one, inv) \land \mathrm{is\_comm}(mul)$                                                                                                                                             |
| `is_comm_semiring(add, mul, zero, one)`               | $((\mathrm{is\_comm\_monoid}(add, zero) \land \mathrm{is\_comm\_monoid}(mul, one)) \land D) \land \forall x.\ mul\,zero\,x = zero$. $D$는 $\forall x\,y\,z.\ mul\,x\,(add\,y\,z) = add\,(mul\,x\,y)\,(mul\,x\,z)$ |
| `is_comm_ring(add, mul, zero, one, neg)`              | $(\mathrm{is\_comm\_group}(add, zero, neg) \land \mathrm{is\_comm\_monoid}(mul, one)) \land D$                                                                                                               |
| `is_field(add, mul, zero, one, neg, inv)`             | $\mathrm{is\_comm\_ring}(\ldots) \land (\neg\, zero = one \land \forall x.\ \neg\, x = zero \to mul\,x\,(inv\,x) = one)$                                                                                     |
| `is_total_order(le)`                                  | 반사, 반대칭, 추이, 전순서($\forall x\,y.\ le\,x\,y \lor le\,y\,x$)의 왼쪽 결합 연언                                                                                                                         |
| `is_ordered_ring(add, mul, zero, one, neg, le)`       | $\mathrm{is\_comm\_ring}(\ldots) \land O$. $O$는 $\mathrm{is\_total\_order}(le)$, $le\,x\,y \to le\,(add\,x\,z)\,(add\,y\,z)$, $le\,zero\,x \to le\,zero\,y \to le\,zero\,(mul\,x\,y)$의 왼쪽 결합 연언       |
| `is_ordered_field(add, mul, zero, one, neg, inv, le)` | $\mathrm{is\_field}(\ldots) \land O$                                                                                                                                                                         |

- 가환이 아닌 환은 두지 않는다 (로드맵의 범위는 가환환이다). 가환 반환의 $0 \cdot x = 0$은 공리이고, 가환환에서는 정리이다.
- 체의 역원은 전체 함수이며 $inv\,zero$의 값은 제약하지 않는다. `num.rat`, `num.real`의 `inv`($1/0 = 0$)가 그대로 인스턴스가 된다. 나눗셈은 약어 `div(mul, inv, x, y)` $= mul\,x\,(inv\,y)$이다.
- 순서 구조의 순서는 관계 `le` 하나이다. 엄격한 순서는 약어 `lt(le, x, y)` $= le\,x\,y \land \neg\, x = y$이다.

**부분 구조와 사상.** 집합은 `hol.set`의 `Set(A)` $= A \to \mathsf{Prop}$이다.

| 약어                                                 | 명제                                                                                                                         |
| ---------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------- |
| `is_subgroup(mul, one, inv, H)`                      | $one \in H$, $x, y \in H \to mul\,x\,y \in H$, $x \in H \to inv\,x \in H$의 왼쪽 결합 연언                                   |
| `is_normal(mul, one, inv, H)`                        | $\mathrm{is\_subgroup}(\ldots, H) \land \forall g\,x.\ x \in H \to mul\,(mul\,g\,x)\,(inv\,g) \in H$                         |
| `is_group_hom(mul1, mul2, f)`                        | $\forall x\,y.\ f\,(mul_1\,x\,y) = mul_2\,(f\,x)\,(f\,y)$                                                                    |
| `kernel(f, one2)`                                    | 집합 $\lambda x.\ f\,x = one_2$                                                                                              |
| `is_ideal(add, mul, zero, neg, I)`                   | $zero \in I$, 덧셈·부호에 닫힘, $\forall r\,x.\ x \in I \to mul\,r\,x \in I$의 왼쪽 결합 연언                                |
| `is_ring_hom(add1, mul1, one1, add2, mul2, one2, f)` | 덧셈과 곱셈의 보존과 $f\,one_1 = one_2$의 왼쪽 결합 연언                                                                     |
| `is_npow(mul, one, pw)`                              | $pw : \mathit{Nat} \to A \to A$에 대해 $(\forall x.\ pw\,0\,x = one) \land \forall n\,x.\ pw\,(S\,n)\,x = mul\,(pw\,n\,x)\,x$ |

- **거듭제곱:** 임의의 운반 집합으로의 원시 재귀는 M14의 재귀자가 필요하다 (L2D의 재귀 정의는 결과 종이 종 매개변수인 함수를 만들지 않는다). M13은 거듭제곱을 정의 등식을 만족하는 함수 $pw$에 대한 가정 `is_npow`로 다루고, 지수 법칙을 그 가정에서 증명한다. 존재는 M14에서 재귀자로 보인다.
- 군 준동형은 곱만 보존하면 된다 (항등원과 역원의 보존은 정리이다).

### 24.3. 구조 묶음

구조 묶음은 운반 집합과 연산을 묶은 Python 객체이며, 명제와 증명 단계를 만드는 일만 한다 (커널과 인증서에는 아무것도 더하지 않는다).

```python
from axiomweave.lib.algebra import CommRing, Group

G = Group.over(A)                       # 변수 mul, one, inv와 운반 집합 A
G.holds                                 # is_group(G.mul, G.one, G.inv)
G.forall(body)                          # ∀mul one inv. is_group(…) → body
G.use(ctx, inv_inv, h, a)               # 정리를 G의 연산으로 인스턴스화하고 h로 전제를 지운 뒤 a에 적용

Z = CommRing(Int, add, mul, zero, one, neg)  # 상수와 Python 함수는 람다로 바꾼다
```

| 이름                                                                                                             | 의미                                                                                                                          |
| ---------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------- |
| `Monoid`, `CommMonoid`, `Group`, `CommGroup`, `CommSemiring`, `CommRing`, `Field`, `OrderedRing`, `OrderedField` | 각 구조 술어의 묶음. 생성자의 인자는 운반 집합과 술어의 연산이며 순서도 같다. 연산의 타입이 맞지 않으면 `AxwTypeError`이다. |
| `S.over(A, names=None)`                                                                                          | 연산을 `Var`로 둔 묶음 (기본 이름은 술어의 인자 이름)                                                                         |
| `S.carrier`, `S.ops`, 연산 이름의 속성(`G.mul` 등)                                                               | 운반 집합, 연산 항의 튜플, 각 연산                                                                                            |
| `S.holds`                                                                                                        | 구조 술어의 명제                                                                                                              |
| `S.forall(body)`                                                                                                 | 연산이 변수인 묶음에서 $\forall \mathit{ops}.\ \mathrm{holds} \to body$                                                       |
| `S.use(ctx, theorem, h, *terms)`                                                                                 | `ctx.thm(theorem, sorts={A: carrier})`를 연산으로 `spec`하고 `h`(구조 술어의 사실)로 전제를 지운 뒤 `terms`로 `spec`          |
| 상위 구조의 묶음(`G.monoid`, `R.additive`, `R.multiplicative`, `F.ring`, `OF.field`)과 `S.part(ctx, h, name)`      | 상위 구조의 묶음과, `h`에서 그 구조 술어의 사실을 꺼내는 단계(`and_left`, `and_right`)                                        |

### 24.4. 정리 목록

정리는 모두 종 매개변수 `A`(사상은 `A`, `B`)를 갖는다. 구조 가정은 연산 다음의 첫 전제이다.

| Theory      | 분류          | 정리                                                                                                                                                                                                                                                                 |
| ----------- | ------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `alg.group` | 모노이드      | 공리의 사영 `mul_assoc`, `one_mul`, `mul_one`, 가환이면 `mul_comm`, `one_unique`(항등원의 유일성), `npow_one`($x^1 = x$), `one_npow`, `npow_add`($x^{m+n} = x^m x^n$), `npow_mul`($x^{mn} = (x^m)^n$), 가환이면 `mul_npow`($(xy)^n = x^n y^n$)                                                                                            |
| `alg.group` | 군            | `inv_mul_cancel`, `mul_inv_cancel`, `mul_left_cancel`, `mul_right_cancel`, `inv_unique`($xy = 1 \to y = x^{-1}$, 역원의 유일성), `inv_inv`, `inv_one`, `mul_inv_rev`($(xy)^{-1} = y^{-1}x^{-1}$)                                                                                                             |
| `alg.group` | 부분군        | `subgroup_univ`, `subgroup_trivial`($\{one\}$), `subgroup_inter`, `normal_of_comm`(가환군의 부분군은 정규)                                                                                                                                                           |
| `alg.group` | 준동형        | `hom_one`, `hom_inv`, `hom_comp`, `kernel_normal`(핵은 정규 부분군), `image_subgroup`(상은 부분군), `injective_iff_kernel`(단사 ⇔ 핵이 자명)                                                                                                                          |
| `alg.ring`  | 가환 반환     | `ring` 전술이 쓰는 법칙 `add_zero`, `zero_add`, `add_comm`, `add_assoc`, `add_right_comm`, `mul_zero`, `zero_mul`, `one_mul`, `mul_one`, `mul_comm`, `mul_assoc`, `mul_right_comm`, `mul_add`, `add_mul` (이름과 명제의 모양은 `arith`의 같은 이름과 같다)          |
| `alg.ring`  | 가환환        | `comm_semiring_of_comm_ring`, `add_neg`, `neg_add_cancel`, `add_left_cancel`, `add_right_cancel`, `neg_unique`, `neg_neg`, `neg_zero`, `neg_add`, `neg_mul`, `mul_neg`, `neg_mul_neg`, `sub_eq_zero`, 분해 법칙 `dec_atom`, `dec_add`, `dec_neg`, `dec_mul`, `dec_eq` (§24.6)                      |
| `alg.ring`  | 이데알·사상   | `ideal_univ`, `ideal_zero`($\{0\}$), `ideal_inter`, `ideal_eq_univ`($1 \in I$이면 $I$는 전체), `ring_hom_zero`, `ring_hom_neg`, `ring_hom_comp`, `kernel_ideal`(환 준동형의 핵은 이데알)                                                                             |
| `alg.field` | 체            | 공리의 사영 `zero_ne_one`, `mul_inv_cancel`, `inv_mul_cancel`, `inv_eq_of_mul`($ab = 1 \to a^{-1} = b$, 역원의 유일성), `eq_zero_of_mul`($x \ne 0$, $xy = 0$이면 $y = 0$), `mul_ne_zero`(영인자 없음), `mul_eq_zero`($xy = 0 \to x = 0 \lor y = 0$, `classical.em`), `inv_ne_zero`, `inv_inv`, `inv_one`, `mul_inv`, `div_self`, `div_mul_cancel`                          |
| `alg.field` | 순서환·순서체 | 공리의 사영 `le_refl`, `le_antisymm`, `le_trans`, `le_total`, `add_le_add_right`, `mul_nonneg`, `ordered_ring_of_ordered_field`, `add_le_add_left`, `add_le_add`, `neg_le_neg`, `sub_nonneg`, `sq_nonneg`($0 \le x^2$), `zero_le_one`, `mul_le_mul_of_nonneg_left`, `mul_pos`·`inv_pos`(순서체)                                                                                          |

- 직관주의로 증명할 수 있는 정리는 공리 없이 증명한다. `mul_eq_zero`처럼 결정 가능성이 필요한 정리만 `classical.em`에 의존하며, 이는 공리 의존성에 나타난다. 외연 공리는 쓰지 않는다 (인스턴스 제외).
- 유한성이 필요한 정리(라그랑주 정리, 유한체, 원소의 위수)는 M14로 미룬다.
- 표는 구현된 목록이다 (`alg.group` 28개, `alg.ring` 40개, `alg.field` 29개). 명세 초안의 `inv_mul`은 Lean과 같은 이름 `mul_inv_rev`로 하였다.

### 24.5. 인스턴스

인스턴스는 Theory `alg.instances`에 둔다. 수 체계 Theory(`arith`, `num.int`, `num.rat`, `num.real`)는 바꾸지 않으므로 그 인증서와 해시는 그대로이다.

| 정리                                | 명제                                                       | 근거                                                         |
| ----------------------------------- | ---------------------------------------------------------- | ------------------------------------------------------------ |
| `nat_comm_semiring`                 | `is_comm_semiring` (`Nat`, `arith.add`, `arith.mul`, 0, 1) | `arith`의 법칙                                               |
| `int_comm_ring`, `int_ordered_ring` | `is_comm_ring`, `is_ordered_ring` (`Int`, `le`)            | `num.int`의 법칙                                             |
| `rat_field`, `rat_ordered_field`    | `is_field`, `is_ordered_field` (`Rat`, `inv`, `le`)        | `num.rat`의 법칙                                             |
| `real_field`, `real_ordered_field`  | `is_field`, `is_ordered_field` (`Real`, `inv`, `le`)       | `num.real`의 법칙                                            |
| `fun_monoid`                        | `is_monoid(comp, id)` (운반 집합 $A \to A$)                | `hol.function`의 `comp_assoc`, `id_comp`, `comp_id` (funext) |
| `bijective_of_unit`                 | $f$가 `fun_monoid`의 가역원이면 전단사                     | `bijective_of_inverse`                                       |

- 순서는 수 체계의 약어 `le`를 람다로 넘긴다: `Lam([x, y], le(x, y))`.
- **전단사 함수의 군:** 전단사 함수의 역함수를 함수로 얻으려면 유일 선택이 필요하다 (logic-spec §18.11). 따라서 M13은 함수 합성의 모노이드와 그 가역원이 전단사임만 보이고, 전단사 함수 전체의 군은 역함수를 함께 담는 곱 타입(M14)이나 유일 선택의 도입 뒤로 미룬다.
- 외연 정책이 필요한 인스턴스(`rat_*`, `real_*`, `fun_monoid`)가 있으므로 `alg.instances`는 `--policy extensional`로 검증한다. `alg.group`, `alg.ring`, `alg.field`는 최소 정책으로 검증한다.

### 24.6. 일반 가환환의 `ring` 전술

```python
ctx.ring(using=h)            # h : is_comm_ring(add, mul, zero, one, neg) 등의 사실
ctx.ring_eq(t, u, using=h)
```

- `using`은 구조 술어의 사실(가정, 또는 `ctx.thm`으로 얻은 인스턴스 정리)이다. 목표 $t = u$의 정렬 $S$에서 사실의 명제를 `is_comm_ring`, `is_comm_semiring`에 맞추어 연산을 정한다 (§18.6의 패턴 맞추기). `is_field`, `is_ordered_ring`, `is_ordered_field`이면 왼쪽 성분의 가환환으로 맞춘다. 맞는 구조가 없으면 `TacticError`이다.
- 항은 정한 연산으로 읽는다: `add`, `mul`, `zero`, `one`, (환이면) `neg`. 나머지 부분 항은 원자이다. 연산이 변수이면 변수의 적용을, 람다이면 β-축약된 모양을 맞춘다.
- 증명은 `num.int`의 `ring_eq`와 같은 방법이다: 각 변을 $t^+ + (-t^-)$로 분해하고(`dec_*`), 반환 항등식 $t^+ + u^- = u^+ + t^-$를 정규화기(interop-spec §5.5)로 증명한 뒤 `dec_eq`로 마친다. 법칙은 `alg.ring`의 정리를 $S$와 연산으로 인스턴스화하고 `h`로 전제를 지워 얻는다 (각 법칙은 한 증명에서 한 번만 인스턴스화한다). 가환 반환이면 분해 없이 정규화기만 쓴다.
- SymPy 사전 판정은 하지 않는다. 정규형이 다르면 `TacticError: ring: not an identity of the commutative ring …`이다. 크기 한도는 정규화기와 같다.
- `using`이 없으면 종전과 같다 (§23.2). 수 체계의 `ring`은 전용 증명기를 그대로 쓰며, `using=ctx.thm(int_comm_ring)`으로 일반 전술을 쓸 수도 있다.
- 체의 나눗셈과 역원의 정규화(`field_simp`), 군 등식의 단어 줄이기는 M13에서 하지 않는다 (로드맵의 선택 과제).
- 구현: `axiomweave.lib.algebra.tactic`. 정규화기(`axiomweave.language.ring`)의 `Algebra`는 법칙을 이름 대신 사실로 공급하는 `lemmas`를 받는다. 연산은 가환성 법칙 $\forall x\,y.\ op\,x\,y = op\,y\,x$ 등에서 읽고, 읽은 연산으로 다시 만든 구조 술어가 사실의 명제와 α-동치일 때만 쓴다.

### 24.7. 단계

| 단계 | 내용                                                                   |
| ---- | ---------------------------------------------------------------------- |
| 1    | 구조 술어와 묶음, `alg.group` (모노이드, 군, 거듭제곱, 부분군, 준동형) |
| 2    | `alg.ring`, `alg.field`, `ctx.ring(using=…)`                           |
| 3    | `alg.instances`, 예제, Lean 교차 검증, 결과 기록                       |

세 단계를 모두 마쳤다 (2026-12-03).

### 24.8. 결과

이 절은 비규범적이다 (2026-12-03).

- **선언:** `alg.group` 28, `alg.ring` 40, `alg.field` 29, `alg.instances` 9. 세 구조 Theory는 외연 공리 없이 최소 정책에서 검증된다 (거듭제곱의 귀납은 `arith.induction`을 쓴다). `classical.em`은 `mul_eq_zero`에만 나타난다. 외연 공리는 인스턴스(`int_*`, `rat_*`, `real_*`는 수 체계의 구성에서, `fun_monoid`는 `hol.funext`)에만 나타난다.
- **검사 시간과 크기:** `alg.field`(가져온 `alg.ring`, `alg.group`, `arith` 포함) 검사 약 1초, 인증서 약 0.8 MB. `alg.instances`는 수 체계를 포함해 약 13초이고, 예제의 인증서는 약 20 MB이다 (대부분 `num.real`, `num.rat`).
- **Lean 교차 검증:** 예제의 인증서 전체(선언 581개)가 Lean 4.36으로 검사되고 `#print axioms`가 커널의 공리 의존과 일치한다.
- **인스턴스의 증명:** 구조 술어의 성분은 대부분 수 체계 라이브러리의 정리와 그대로 α-동치이다. 왼쪽 역원 $-x + x = 0$(수 체계의 `ring`)과 덧셈의 단조성 $x \le y \to x + z \le y + z$(라이브러리는 $z + x \le z + y$)만 짧은 증명을 더하였다.
- **이름 충돌:** 한 명제 안에서 같은 이름이 두 정렬로 쓰일 수 없으므로(§12.3), 사상의 약어(`is_group_hom`, `kernel`)는 묶는 변수를 사상의 이름을 따라 짓고(`x_f`), `S.forall`은 본문과 정렬이 다른 구조 술어의 묶인 변수의 이름을 바꾼다.

## 25. 단편 L5 DSL과 기본 자료형 (M14c)

> **상태:** 확정 · 구현됨 (`axiomweave.language.inductive`, `axiomweave.lib.hol.choice`, `axiomweave.lib.data`, M14c). 이 절은 [logic-spec.md §20](logic-spec.md#20-단편-l5-귀납적-자료형과-다형성-m14a)과 [kernel-spec.md §21](kernel-spec.md#21-단편-l5-귀납적-자료형과-다형성)의 L5를 DSL로 쓰는 방법과 기본 자료형 라이브러리를 정의한다.

### 25.1. 표준 Theory `hol.choice`

```python
from axiomweave.lib.hol.choice import choice, unique_choice
```

- `hol.choice`는 표준 공리 `hol.choice.unique_choice`([kernel-spec §21.1](kernel-spec.md#211-유일-선택-공리와-정책))를 선언한다. 단편은 `L4`이며 외연 정책(`EXTENSIONAL_AXIOMS`)에서 검증된다.
- 기존 `hol` Theory는 변경하지 않으므로 L4·L4T의 기존 인증서와 해시는 그대로이다.
- 재귀자 법칙(I4, N)을 쓰는 L5 Theory는 `hol.choice`를 가져와야 한다. 생성자의 단사·다름(I1, I2)과 귀납 원리(I3)만 쓰는 정리는 `hol.choice.unique_choice`에 의존하지 않는다.

### 25.2. 귀납적 자료형 선언 `thy.inductive`

```python
from axiomweave import SortParam, Theory
from axiomweave.lib.hol.choice import choice
from axiomweave.lib.hol.hol import hol

thy = Theory("data.list", imports=[hol, choice])
A = SortParam("A")
List = thy.inductive(
    "List",
    params=(A,),
    constructors=lambda self: [
        ("nil", ()),
        ("cons", (A, self)),
    ],
)
```

| API                                         | 의미                                                                                                                                                                  |
| ------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `thy.inductive(name, params=(), constructors=...)` | `DataType`(`Sort`의 하위 클래스)를 돌려준다. `constructors`는 `(이름, 인자 타입 튜플)` 목록 또는 자기 타입(`self`)을 받아 목록을 돌려주는 함수이다. `hol`과 `hol.choice`가 환경에 없으면 `DeclarationError`. |
| `D(T₁, …)`                                  | 매개변수 자료형을 타입 인자에 적용한 `TypeApp`(`Sort`의 하위 클래스). 0-매개변수 자료형은 `D` 자체가 `Sort`이다.                                                      |
| `D.<ctor>`                                  | 생성자 핸들. 매개변수 자료형이면 `PolyConst`, 0-매개변수이면 `Const`이다.                                                                                             |
| `c[T₁, …](a₁, …)` / `c(a₁, …)`              | `PolyConst` 호출. 타입 인자를 대괄호로 명시하거나, 인자 항의 타입에서 `SortParam`이 모두 결정되면 생략할 수 있다 (`cons(x, nil[A]())`).                                |
| `D.rec`                                     | 재귀자 `PolyConst`(타입 매개변수 `(*params, R)`). `arith.Nat`의 재귀자는 `make_nat_rec(Nat, zero, succ)`로 얻는다.                                                    |
| `D.inj_law(ctor)`, `D.distinct_law(c1, c2)`, `D.induct_law`, `D.rec_law(ctor)` | 각각 I1(`ind_inj`), I2(`ind_distinct`), I3(`ind_induct`), I4(`ind_rec`) 법칙 핸들. `ctx.thm(law, sorts=…)`로 인스턴스화한다.                                         |

### 25.3. 다형 명시 정의와 구조적 재귀

```python
xs = Var("xs", List(A))
ys = Var("ys", List(A))
x = Var("x", A)

append = thy.define_ind(
    "append",
    [xs, ys],
    Fun(List(A), List(A)),   # 반환 타입(생략 가능 — 본문에서 추론 가능할 때)
    cases={
        "nil": lambda: ys,
        "cons": lambda x, xs, ih: cons[A](x, ih),
    },
    on=0,
    params=(A,),
)
```

- **다형 명시 정의 (`thy.define(..., params=(A, …))`):** L2D의 `thy.define`을 L5로 확장하여 타입 매개변수 `params`, 함수·`Prop` 반환 타입, 람다·`TypeApp`·`papp` 본문을 허용한다. `params`가 비어 있고 L5 구성을 쓰지 않으면 기존 L2D 인코딩을 그대로 내므로 해시가 바뀌지 않는다.
- **구조적 재귀 (`thy.define_ind(name, vars, cases, *, on=-1, params=())`):** 대상 인자 `vars[on]`의 타입이 `DataType`, `TypeApp`, 또는 `arith.Nat`일 때 해당 재귀자(`D.rec` 또는 `arith.Nat.rec`)를 호출하는 명시 정의로 정교화한다.
  - `cases`는 생성자 이름(또는 `arith.Nat`의 `"zero"`, `"succ"`)별 분기 본문이다. 재귀 인자가 있는 분기에는 생성자 인자 뒤에 재귀 결과 변수(`ih`)가 붙는다.
  - 나머지 인자(`vars`에서 `on`을 뺀 변수)가 있으면 결과 타입을 함수 타입으로 감싸 재귀자 호출 뒤 나머지 인자에 추가 적용한다(커널의 과잉 적용, kernel-spec §21.4).
  - 정의 법칙은 `ctx.thm(f, sorts={...})`로 펼칠 수 있으며, 생성자별 계산 등식은 `D.rec_law(ctor)`(또는 `arith.Nat`의 `nat_rec`)로 증명한다.

### 25.4. 증명 문맥과 도구 지원

| 연산 / 도구                               | 확장                                                                                                                                                         |
| ----------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `ctx.induction()`                         | 목표가 `∀x:D(…). A`일 때 `D.induct_law`를 `λx. A`로 특수화하여 생성자별 하위 목표를 만든다. 생성자가 0개(`Empty`)이면 목표를 바로 닫는다. `arith.Nat`은 종전과 같다. |
| `ctx.cases(t)`                            | 인자가 `Fact`(선언지 `A ∨ B`)이면 종전과 같고, `DataType`/`TypeApp` 타입의 `Term`이면 `D.induct_law`로 생성자별 경우로 나눈다(재귀 귀납 가정은 숨긴다).       |
| `ctx.thm(decl, sorts=…)`                  | 다형 정의(`def.types`), `InductiveLaw`(`ind_inj`, `ind_distinct`, `ind_induct`, `ind_rec`), `NatRecLaw`(`nat_rec`)를 지원한다.                               |
| 단편 선택 (`Theory.check`)                | 번들에 `inductive`, `TypeApp`, `papp`, 다형 정의, `ind_*`, `nat_rec`이 하나라도 있으면 단편 `"L5"`를 선택한다. 아니면 기존 L0–L4T 규칙을 유지한다.          |
| `knowledge.graph`, `backends.smt`, `language.latex` | 의존 그래프는 `inductive` 노드와 `ty`/`papp`/`ind_*` 간선을 지원한다. Z3 반례 탐색은 L5 목표에서 `unknown`을 돌려준다. LaTeX는 `TypeApp`과 `papp`를 출력한다. |

### 25.5. 기본 자료형 라이브러리 (`axiomweave.lib.data`)

네 Theory 모두 단편 `L5`이며 외연 정책(`EXTENSIONAL_AXIOMS`)으로 검증된다.

| Theory (모듈)                  | 자료형과 생성자                              | 정의                                                             | 정리 수 | 주요 정리                                                                                                                |
| ------------------------------ | -------------------------------------------- | ---------------------------------------------------------------- | ------: | ------------------------------------------------------------------------------------------------------------------------ |
| `data.option` (`data.option`)  | `Option(A)`: `none`, `some(a)`               | `is_some`, `map_option`, `get_or_else`                           |       8 | `none_ne_some`, `some_inj`, `map_none`, `map_some`, `map_id`, `map_comp`, `get_or_else_none`, `get_or_else_some`         |
| `data.sum` (`data.sum`)        | `Sum(A, B)`: `inl(a)`, `inr(b)`              | `swap`, `bimap`                                                  |       8 | `inl_ne_inr`, `inl_inj`, `inr_inj`, `swap_inl`, `swap_inr`, `swap_swap`, `bimap_inl`, `bimap_inr`                        |
| `data.prod` (`data.prod`)      | `Prod(A, B)`: `pair(a, b)`                   | `fst`, `snd`, `swap`                                             |       7 | `pair_inj`, `fst_pair`, `snd_pair`, `pair_fst_snd`, `prod_ext`, `swap_pair`, `swap_swap`                                 |
| `data.list` (`data.list`)      | `List(A)`: `nil`, `cons(x, xs)`              | `append`, `length`, `map_list`, `foldr`, `reverse`, `mem`        |      27 | `nil_ne_cons`, `cons_inj`, `append_*`(결합·항등원), `length_*`, `map_*`(항등·합성·append·length), `foldr_*`, `reverse_*`(대합·append·length), `mem_*` |

- 생성자 성질만 쓰는 정리(`none_ne_some`, `some_inj`, `inl_ne_inr`, `inl_inj`, `inr_inj`, `pair_inj`, `nil_ne_cons`, `cons_inj`)는 `hol.funext`, `hol.propext`에만 의존하며 `hol.choice.unique_choice`에 의존하지 않는다.
- 네 Theory 모두 Lean 4.36.0 교차 검증과 `#print axioms` 검사를 통과한다 (`tests/unit/test_inductive.py`).

## 26. 유한합, 유한 집합, 라그랑주 정리 (M14d)

> **상태:** 확정 · 구현됨 (`axiomweave.lib.data.bigop`, `axiomweave.lib.data.finset`, `axiomweave.lib.algebra.finite`, [examples/data/partial_sum.py](../examples/data/partial_sum.py), M14d). 모든 Theory는 단편 `L5`이며 외연 정책(`EXTENSIONAL_AXIOMS`)으로 검증된다.

### 26.1. 리스트 위의 일반 유한합·유한곱 (`data.bigop`)

- `bigop[A, B](op, e, f, xs)`는 `data.list.foldr`를 써서 `f`의 값을 이항 연산 `op`와 항등원 `e`로 접는 다형 명시 정의이다. 메타 수준 별칭 `list_sum`, `list_prod`를 둔다.
- 정리 10개(모두 직관주의, `classical.em` 미사용): `bigop_nil`, `bigop_cons`, `bigop_singleton`·`bigop_append`·`bigop_const_id`(`Monoid`), `bigop_map`, `bigop_congr`, `bigop_op`·`bigop_reverse`(`CommMonoid`), `bigop_const_nat`(자연수 덧셈에서 상수합 $= c \cdot \mathrm{length}(xs)$).

### 26.2. 유한 집합과 기수 (`data.finset`)

- 집합 `S : Set(A)`(`A → Prop`)에 대해 중복 없는 리스트 `nodup : List A → Prop`(`define_ind`)를 바탕으로 메타 수준 술어 `represents(xs, S)`, `has_card(S, n)`, `is_finite(S)`를 둔다.
- 정리 16개:
  - 직관주의(14개): `mem_map`, `nodup_nil`, `nodup_cons`, `mem_split`, `nodup_append`, `nodup_map_inj`, `nodup_length_le`, `has_card_unique`(기수의 유일성), `has_card_empty`, `has_card_singleton`, `has_card_insert`, `has_card_disjoint_union`, `has_card_image_inj`, `pigeonhole`(비둘기집 원리).
  - 고전 논리(`classical.em`, 2개): `list_filter_exists`, `subset_finite`(유한 집합의 부분집합은 유한).

### 26.3. 유한군과 라그랑주 정리 (`alg.finite`)

- 좌잉여류 `lcoset(mul, g, H) := image(λh. mul(g, h), H)`와 서로소 대표자 술어 `coset_nodup`(`define_ind`), 전개 함수 `flatten_cosets`를 사용한다.
- 정리 10개:
  - 공리 없음(2개): `mem_lcoset_self`, `lcoset_eq_of_mem`(교차하는 좌잉여류는 같다).
  - 직관주의 L5(4개): `coset_nodup_nil`, `coset_nodup_cons`, `lcoset_card`(모든 좌잉여류의 기수는 $|H|$와 같다), `flatten_cosets_props`.
  - 고전 논리(`classical.em`, 4개): `coset_reps_exist`, `lagrange`($|H| \mid |G|$), `subgroup_has_card`, `lagrange_index`.

### 26.4. 타입 정의 결과 타입의 재귀 (`examples/data/partial_sum.py`)

- `demo.partial_sum`은 `thy.define_ind`로 `arith.Nat.rec`의 결과 타입을 `typedef`인 `num.real.Real`로 두어 실수값 부분합 $\sum_{k<n} a_k$를 정의하고, `partial_sum_zero`, `partial_sum_succ`, `partial_sum_zero_seq`, `partial_sum_add`(선형성), `partial_sum_scale`(동차성) 5개 정리를 증명한다.
- `data.bigop`, `data.finset`, `alg.finite`, `demo.partial_sum` 모두 Lean 4.36.0 교차 검증과 `#print axioms` 검사를 통과한다 (`tests/unit/test_finite_and_sums.py`).
