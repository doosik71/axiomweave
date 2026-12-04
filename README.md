# AxiomWeave

**A Python-based Formal Mathematical Proof Language and AI-driven Theorem Proving Framework**

> 공리를 엮어 수학적 진리를 구성하다.  
> Weaving Axioms into Mathematical Truth.

![Status](https://img.shields.io/badge/status-alpha-yellow)
![Python](https://img.shields.io/badge/python-3.12%2B-blue)
![Package manager](https://img.shields.io/badge/package%20manager-uv-purple)
![Version](https://img.shields.io/badge/version-v1.4.0-blue)
![License](https://img.shields.io/badge/license-Apache--2.0-green)

> **개발 상태:** Beta · v1.4.0 (2026-12-04). 커널과 인증서 형식(v1·v2)은 안정 계약이며, Python DSL·전술·라이브러리 API는 바뀔 수 있다. 변경 내용은 [CHANGELOG.md](CHANGELOG.md)를 참조한다.
>
> - **구현됨:** 검증 커널(AxiomCore: 명제 L0, 일차 L1, 등식 L2, 페아노 산술 L3, 종 매개변수 L2S, 정의 L2D, 고차 논리 L4, 타입 정의와 상수 명세 L4T, 귀납적 자료형과 다형성 L5; 구조 공유·gzip 인증서 형식 v2), Python DSL과 전술, 표준 Theory(`classical`, `propositional`, 다형 등식·양화사 법칙 `predicate`, `arith`, 순서 `arith.order`, 나누어떨어짐 `arith.divisibility`, 최대공약수·소수 `arith.prime`, 재귀로 정의한 `fact`·`pow`의 `arith.function`, 뺄셈·`mod`/`div`의 `arith.mod`, `gcd` 함수의 `arith.gcd`, 합동식 `arith.congruence`, 베주·`lcm`의 `arith.number`, 유한합 `arith.sum`, 소인수의 중복도 `arith.factor`, 산술의 기본 정리 `arith.fta`, 외연성 `hol`, 함수 `hol.function`, 술어 집합 `hol.set`, 집합족·동치 관계 `hol.relation`, 고차 귀납 `hol.nat`, 정수 `num.int`, 유리수 `num.rat`, 데데킨트 실수 `num.real`, 기초 해석학 `num.analysis`, 대수 구조 `alg.group`·`alg.ring`·`alg.field`와 수 체계의 인스턴스 `alg.instances`, 유한군과 라그랑주 정리 `alg.finite`, 이항정리 `alg.binomial`, 몫·순환군·군 작용 `alg.quotient`·`alg.action`, 일변수 다항식 `alg.poly`·`alg.poly_field`, 선형대수·행렬·행렬식 `alg.linalg`·`alg.matrix`, 유일 선택 `hol.choice`, 자료형 `data.option`·`data.sum`·`data.prod`·`data.list`, 일반 유한합 `data.bigop`, 유한 집합과 기수 `data.finset`, 유한 지표·유한합 확장 `data.fin_bigop`, 급수·복소수·초등 함수 `num.elementary`·`num.exp_laws`·`num.pi`), 수 표기(`+ - * < <=`)와 수 체계별 `ring`, 일반 가환환의 `ring(using=…)`, 선형 산술 `linarith`, CLI(`check`, `verify`, `axioms`, `prove`, `search`, `bench`, `graph`, `export-lean`, `lsp`), 연계(Lean 4 내보내기와 교차 검증, Z3 반례, SymPy `ring`), 계산 전술(`norm_num`, `decide`, `interval_cases`), 자동화(`auto`, `search`, `prove`), 도구(의존 그래프, Jupyter 표시와 증명 과정의 수식 표시, 언어 서버), 신뢰 기반(분리 검증 `--isolated`, 외부 검증 상태 `EXTERNAL_VERIFIED`, Rust 독립 재검증기 `rust/axw-check`, 커널 메타 이론의 Lean 4 형식화 `formal/axiomcore`), 튜토리얼 노트북([docs/tutorial/](docs/tutorial/)).
> - **최근 완료 (v1.4.0, M19–M21):** 몫군·몫환·제1동형정리·순환군·군 작용(`alg.quotient`·`alg.action`, [예제1](examples/algebra/quotient_int.py)·[예제2](examples/algebra/cyclic_group.py)), 환·체 위 일변수 다항식·나눗셈·인수 정리·베주 GCD·근 개수 상한(`alg.poly`·`alg.poly_field`, [예제](examples/algebra/poly_rat.py)), 가군·벡터공간·유한 기저·계수–퇴화차수 정리·행렬·행렬식 곱셈성·크라메르 수반행렬·가역성 동치(`alg.linalg`·`alg.matrix`, [예제](examples/algebra/linear_system.py)). 라이브러리 명세는 `docs/lib/`, 완료 이력은 [개발 이력](docs/history.md), 앞으로의 계획은 [로드맵](docs/roadmap.md)에 기록한다.

## Quick Start

```bash
git clone <repository-url> axiomweave && cd axiomweave
uv sync                                                   # 개발 환경 (SymPy, Z3 포함)
uv run axw check examples/logic/implication.py            # 증명 실행과 커널 검증
uv run axw bench --category propositional --solver auto   # 자동 증명 벤치마크
```

증명은 Python 파일의 `Theory`에 선언하고 `axw check`로 검증한다 (4.1 예제). 인증서는 `thy.export(path)`로 저장하며 `axw verify`로 증명 코드 없이 다시 검증한다.

## 1. Overview

AxiomWeave(AXW)는 Python을 기반으로 수학적 정의, 공리, 명제, 정리 및 증명을 표현하고 검증하는 **형식적 수학 증명 언어**(Formal Mathematical Proof Language)이다.

Lean, Rocq, Isabelle 및 HOL Light 등의 정리 증명 시스템에서 영감을 받아 Python의 접근성과 확장성, 과학 계산 생태계, 인공지능 기술을 형식적 증명 시스템과 결합하는 것을 목표로 한다.

초기에는 Python 인터프리터를 수정하지 않는 임베디드 도메인 특화 언어(Embedded DSL)로 구현한다. 이후 필요에 따라 독립적인 `.axw` 문법 및 파서를 추가한다.

프로젝트의 개발 배경, 목표, 세부 개발 내용 및 추진 계획은 제안서 [docs/proposal.md](docs/proposal.md)에 정리되어 있다.

### Goals

- Python 문법을 활용한 수학적 명제 및 증명 표현
- 외부 증명기에 종속되지 않는 최소 증명 검증 커널 개발
- 명제 논리, 술어 논리, 기초 산술 및 대수학의 단계적 형식화
- 증명 전술, 정리 검색 및 검증 가능한 증명 객체 지원
- SymPy, Z3, cvc5, Lean 등 외부 시스템과의 상호운용성 확보
- LLM 및 탐색 알고리즘을 활용한 자동 증명과 수학적 추측 생성
- 증명 재현성, 공리 의존성 및 정리 간 의존 관계 추적

### Non-goals (v0.1)

- Lean/Mathlib 전체의 재구현 또는 완전한 호환
- 완전한 의존 타입 이론 및 고급 복소해석학 구현
- 모든 수학 문제를 해결하는 범용 자동 증명기
- 수치 계산, 외부 솔버의 성공 응답 또는 AI 출력을 검증 없이 증명으로 인정

## 2. Design Principles

| 원칙                   | 설명                                                           |
| ---------------------- | -------------------------------------------------------------- |
| Accessibility          | Python 개발자가 익숙한 방식으로 수학적 명제와 증명을 작성한다. |
| Soundness              | 명시된 논리 체계 및 공리 아래 커널이 검증한 증명만 인정한다.   |
| Minimal Trusted Kernel | 신뢰해야 하는 구현의 범위를 최소화한다.                        |
| Extensibility          | 수학 이론, 전술, 외부 백엔드를 확장할 수 있도록 한다.          |
| Reproducibility        | 증명 객체, 공리 및 환경 버전을 기록하여 재검증을 지원한다.     |
| AI-Native              | 자동 증명 탐색과 AI 학습을 위한 구조화된 증명 상태를 제공한다. |

## 3. Architecture

```mermaid
flowchart TD
    U[Python DSL / AXW / Jupyter] --> E[Parser and Elaborator]
    E --> M[Mathematical IR and Proof State]
    M --> T[Tactic Engine]
    M --> A[AxiomAI]
    B[External Solvers / CAS] --> T
    T --> P[Proof Object]
    A --> P
    P --> K[AxiomCore: Trusted Kernel]
    K -->|Accepted| L[AxiomLib: Verified Theorems]
    K -->|Rejected| F[Diagnostic Feedback]
    F --> T
    F --> A
    L --> M
    L --> G[AxiomGraph]
```

| 구성 요소   | 역할                                     |
| ----------- | ---------------------------------------- |
| AxiomWeave  | 수학 표현 및 증명 작성 언어              |
| AxiomCore   | 형식적 추론 규칙에 기반한 독립 검증 커널 |
| AxiomLib    | 검증된 수학 정의 및 정리 라이브러리      |
| AxiomAI     | AI 기반 증명 탐색 및 추측 생성           |
| AxiomGraph  | 정리 및 공리 의존성 그래프               |
| AxiomStudio | 향후 Jupyter 및 IDE 연계 환경            |
| AxiomHub    | 향후 검증된 정리의 공유 저장소           |

### Logical Foundations

논리 체계는 단순 타입 이론(Simple Type Theory)을 기반으로 설계하며, 최초 구현 및 검증 대상은 그 안의 직관주의 명제 논리 단편(L0)이다. 초기 커널은 자연 연역(Natural Deduction)으로 명제 원자, 논리곱, 논리합, 함의, 거짓 명제를 다루며, 부정(`Not(P) := Implies(P, Falsehood)`) 등 파생 연산자는 커널 입력 전에 원시 연산자로 전개한다. 상세 규칙은 [docs/logic-spec.md](docs/logic-spec.md)를 따른다.

이후 타입이 지정된 항, 전칭·존재 양화사, 등식 추론, 자연수 및 귀납 원리를 명시적인 규칙으로 추가한다. 고차 논리와 의존 타입은 별도의 논리 명세 및 검증을 거쳐 도입한다. 고전 논리 원리는 필요한 경우 명시적으로 등록하고 의존성을 추적한다.

## 4. Language Examples

> 이 절의 예제는 모두 현재 구현으로 실행할 수 있다. 일차 술어 논리(L1)와 등식(L2) 예제는 [examples/logic/first_order.py](examples/logic/first_order.py)와 [examples/logic/equality.py](examples/logic/equality.py)에, 수 표기와 `ring` 예제는 [examples/numbers/notation.py](examples/numbers/notation.py)에 있다. 현재 API의 규범적 정의는 [docs/language-spec.md](docs/language-spec.md)를 따른다.

### 4.1. Propositional Logic

수학적 명제: $(P \to Q) \to (Q \to R) \to P \to R$

```python
from axiomweave import Prop, Theory, Implies

P, Q, R = (Prop.symbol(name) for name in ("P", "Q", "R"))
thy = Theory("demo.logic")


@thy.theorem
def implication_transitivity() -> Prop:
    return Implies(P >> Q, Q >> R, P >> R)


@thy.proof(implication_transitivity)
def prove_implication_transitivity(ctx):
    hpq = ctx.intro()
    hqr = ctx.intro()
    hp = ctx.intro()

    hq = ctx.mp(hpq, hp)
    hr = ctx.mp(hqr, hq)
    ctx.exact(hr)


report = thy.check()
```

정리와 증명은 명시적인 `Theory` 객체에 등록하며, 커널 검증은 `thy.check()`를 호출할 때 수행한다. `ctx.intro()`는 현재 목표의 함의 전제를 도입하고, `ctx.mp()`는 전건 긍정법(Modus Ponens)을 적용한다. `P`, `Q`, `R`은 구체적인 불리언 값이 아닌 추상적인 명제 원자이다. Python의 `>>`는 좌결합이므로 연쇄 함의는 `Implies(A, B, C)`로 작성한다.

### 4.2. Mathematical Expressions

수학적 명제: 모든 실수 $x$에 대해 $x^2 \ge 0$.

```python
from axiomweave import ForAll, Var
from axiomweave.lib.numbers.real import Real

x = Var("x", Real)
statement = ForAll(x, x**2 >= 0)
```

`statement`는 계산된 `bool` 값이 아닌 구조화된 명제이다. `Real`은 유리수의 데데킨트 절단으로 구성한 타입이며(`num.real`), `Nat`, `Int`, `Rat`, `Real`의 항은 `+`, `-`, `*`, `**`(자연수 지수), `<`, `<=`, `>`, `>=`를 쓴다. Python 정수는 그 정렬의 리터럴이 되고, 유리수 리터럴은 `Rat(1, 2)`이다. 등식은 `Eq(x, y)`이다 ([language-spec §23](docs/language-spec.md#23-수-표기와-자동화-m12f)).

### 4.3. Theorems and Tactics

```python
from axiomweave import Eq, ForAll, Prop, Theory, Var
from axiomweave.lib.numbers.analysis import analysis, sq_nonneg
from axiomweave.lib.numbers.real import Real

thy = Theory("demo.real", imports=[analysis])
x, y = Var("x", Real), Var("y", Real)


@thy.theorem
def square_nonnegative() -> Prop:
    return ForAll(x, x**2 >= 0)


@thy.proof(square_nonnegative)
def prove_square_nonnegative(ctx):
    x0 = ctx.intro()
    ctx.exact(ctx.spec(ctx.thm(sq_nonneg), x0))


@thy.theorem
def binomial() -> Prop:
    return ForAll([x, y], Eq((x + y) ** 2, x**2 + 2 * x * y + y**2))


@thy.proof(binomial)
def prove_binomial(ctx):
    ctx.intro()
    ctx.intro()
    ctx.ring()
```

정리의 변수는 `ForAll`로 양화하고, 라이브러리 정리는 `ctx.thm(sq_nonneg)`로 가져와 `ctx.spec`으로 인스턴스화한다. `ctx.ring()`은 `Nat`, `Int`, `Rat`, `Real`의 환 항등식을 각 수 체계의 검증된 법칙으로 증명한다. 전체 예제는 [examples/numbers/notation.py](examples/numbers/notation.py)이다. 수 체계는 외연 공리 `hol.funext`, `hol.propext`에 의존하므로 `axw check examples/numbers/notation.py --policy extensional`(또는 `thy.check(allowed_axioms=EXTENSIONAL_AXIOMS)`)로 검사한다 ([language-spec §18.5](docs/language-spec.md#185-표준-theory-hol과-공리-정책)). 매개변수를 받는 정리 선언(`def thm(x: Real)`)과 전칭 정리의 적용 표기(`sq_nonneg(x)`)는 도입하지 않았다.

### 4.4. Syntax Conventions

| 수학적 의미   | Python DSL                                                                  | 도입 단편 |
| ------------- | --------------------------------------------------------------------------- | --------- |
| 거짓 / 참     | `Falsehood` / `Truth`                                                       | L0 (v0.1) |
| 논리곱        | `And(P, Q)` 또는 `P & Q`                                                    | L0 (v0.1) |
| 논리합        | `Or(P, Q)` 또는 `P \| Q`                                                    | L0 (v0.1) |
| 부정          | `Not(P)` 또는 `~P`                                                          | L0 (v0.1) |
| 함의          | `Implies(P, Q, …)` 또는 `P >> Q`                                            | L0 (v0.1) |
| 동치          | `Iff(P, Q)`                                                                 | L0 (v0.1) |
| 종 매개변수   | `A = SortParam("A")`, `ctx.thm(t, sorts={A: U})` 또는 추론되는 `ctx.thm(t)` | L2S       |
| 전칭 양화     | `ForAll(x, P(x))`                                                           | L1        |
| 존재 양화     | `Exists(x, P(x))`                                                           | L1        |
| 등식          | `Eq(x, y)`                                                                  | L2        |
| 산술          | `x + y`, `x - y`, `-x`, `x * y`, `x ** 2` (`Nat`은 `-` 없음)                | M12f      |
| 순서          | `x < y`, `x <= y`, `x > y`, `x >= y`                                        | M12f      |
| 정확한 유리수 | `Rat(1, 2)`, 정수 리터럴 `Int(3)`, `Real(3)`                                | M12c–M12f |
| 소속 관계     | `Contains(A, x)`                                                            | 이후      |

기호 명제에 대한 암묵적 `bool()` 변환, Python의 `and`, `or`, `not` 및 연쇄 비교를 허용하지 않는다. Python 연산자 우선순위가 논리 관례와 다르므로 `>>`를 연쇄하지 않고, 서로 다른 연산자를 섞을 때는 괄호를 사용한다. `Eq()`는 수학적 등식이며, `Prop` 객체의 `==`는 구조적 동일성 검사이다.

## 5. Installation and Development

### 5.1. Requirements

- Python 3.12 이상 (초기 제안 기준)
- [uv](https://docs.astral.sh/uv/)
- Git
- Windows, Linux 또는 macOS

### 5.2. Install uv

Windows (PowerShell):

```powershell
irm https://astral.sh/uv/install.ps1 | iex
```

Linux / macOS:

```bash
curl -LsSf https://astral.sh/uv/install.sh | sh
```

설치 스크립트는 공식 배포 주소를 확인한 후 실행한다. 설치 방법은 [uv 공식 문서](https://docs.astral.sh/uv/getting-started/installation/)를 참고한다.

```bash
uv --version
```

### 5.3. Initialize a New Project

저장소가 아직 생성되지 않은 경우에만 실행한다.

```bash
uv python install 3.12
uv init --lib --python 3.12 axiomweave
cd axiomweave
uv python pin 3.12
uv add --dev pytest pytest-cov hypothesis ruff mypy
uv lock
uv sync
```

`uv init --lib`는 패키지용 `src/` 레이아웃과 빌드 설정을 생성한다. 이미 `pyproject.toml`이 존재하는 저장소에서는 초기화하지 않고 동기화만 수행한다.

### 5.4. Work with an Existing Repository

저장소를 확보한 뒤 프로젝트 루트에서 실행한다. 공개 저장소 URL은 아직 확정하지 않았다.

```bash
uv sync --locked
uv run python --version
```

`--locked`는 커밋된 `uv.lock`을 변경하지 않고 일관성을 확인한다. 초기 잠금 파일이 없다면 유지보수자가 `uv lock`을 실행하고 생성된 파일을 커밋한다.

### 5.5. Dependency Management

```bash
# 개발 의존성 추가
uv add --dev pytest

# 선택적 외부 백엔드 추가 (해당 기능 구현 시)
uv add --optional symbolic sympy
uv add --optional smt z3-solver

# 선택적 기능 설치
uv sync --extra symbolic --extra smt

# 의존성 확인 및 갱신
uv tree
uv lock --upgrade
```

초기 AxiomCore는 가능한 한 Python 표준 라이브러리만 사용한다. 외부 솔버와 AI 라이브러리는 선택적 의존성으로 분리하며, 커널의 필수 신뢰 기반에 포함하지 않는다.

`pyproject.toml`, `uv.lock`, `.python-version`은 버전 관리에 포함하고 `.venv/`, 캐시 및 빌드 결과는 제외한다. 프로젝트 의존성은 `uv add` 및 `uv remove`로 관리한다.

### 5.6. Project Metadata

패키지 설정은 [pyproject.toml](pyproject.toml)을 따른다. 주요 항목은 다음과 같다.

| 항목                   | 값                                                                     |
| ---------------------- | ---------------------------------------------------------------------- |
| 이름, 버전             | `axiomweave` 1.3.0                                                     |
| Python                 | 3.12 이상                                                              |
| 라이선스               | Apache-2.0 (`LICENSE`)                                                 |
| 필수 의존성            | 없음 (커널과 DSL은 표준 라이브러리만 쓴다)                             |
| 선택 의존성 (extras)   | `symbolic` = SymPy (`ctx.ring()`), `smt` = Z3 (`ctx.counterexample()`) |
| 개발 의존성 그룹 `dev` | pytest, pytest-cov, hypothesis, ruff, mypy, SymPy, Z3, Jupyter         |
| CLI 진입점             | `axw = "axiomweave.cli:main"`                                          |

Lean 교차 검증(`axw export-lean --check`)에는 Python 의존성이 아닌 Lean 4 툴체인이 필요하다 ([docs/interop-spec.md §3.9](docs/interop-spec.md)).

## 6. Repository Structure

```text
axiomweave/
├── README.md, CHANGELOG.md, LICENSE, AGENTS.md
├── .github/workflows/ci.yml      # 린트, 타입 검사, 테스트, 벤치마크 일부, 최소 의존성
│                                  # 환경의 테스트, wheel 검증
├── pyproject.toml, uv.lock, .python-version
├── axw, axw.bat                   # uv run 없이 axw를 실행하는 래퍼
├── src/axiomweave/
│   ├── cli.py                     # axw 명령
│   ├── core/expressions.py        # 명제, 항, 종, 상수, 치환
│   ├── kernel/                    # AxiomCore (표준 라이브러리만 사용)
│   │   ├── certificate.py         # 인증서 디코딩, 해시, 명제 표
│   │   ├── rules.py               # 타입 검사와 결론 재계산
│   │   ├── checker.py             # 번들 검사 단계와 보고서
│   │   └── axioms.py              # 표준 공리 허용 목록
│   ├── language/                  # DSL: theory.py, proof.py(전술), ring.py, linarith.py,
│   │                              # numeric.py(계산), notation.py(수 표기), latex.py, trace.py
│   ├── lib/                       # AxiomLib: logic/, arithmetic/, hol/, numbers/, algebra/
│   ├── backends/                  # lean.py, smt.py(Z3), symbolic.py(SymPy)
│   ├── ai/                        # propositional.py(auto), search.py, prove.py
│   ├── bench/                     # 벤치마크 문제와 풀이기
│   ├── knowledge/graph.py         # AxiomGraph
│   ├── interfaces/lsp.py          # 언어 서버
│   └── display.py                 # Jupyter 표시 (HTML 표, LaTeX 수식)
├── tests/                         # unit/, integration/, soundness/
├── examples/                      # logic/, arithmetic/, numbers/, algebra/, notebooks/tour.ipynb
└── docs/                          # specification.md와 하위 명세 (logic, kernel, language,
                                   # interop, ai, tooling), proposal.md, roadmap.md(로드맵), history.md(개발 이력),
                                   # evaluation.md(점검 보고), tutorial.md,
                                   # tutorial/(노트북 튜토리얼과 주제별 예제)
```

## 7. Proof Verification and Trust Model

AxiomWeave는 증명 탐색과 증명 검증을 구분한다. 전술, 외부 도구 또는 AI가 생성한 증명 객체는 AxiomCore가 독립적으로 검사한다.

커널은 다음을 검증하도록 설계한다.

- 증명 객체의 구조와 논리적 추론 규칙
- 명제, 타입 및 변수 범위의 일관성
- 전제 도입·해제, 치환 및 양화 규칙의 부수 조건
- 정리와 공리의 참조 및 의존성
- 목표 명제와 실제 도출된 명제의 일치
- 미완성 증명, 순환 참조 및 허용되지 않은 공리 사용 여부

```text
Candidate proof -> Kernel check -> Verified theorem OR rejection
```

커널 내부에서 임의 Python 코드, 플러그인 또는 외부 솔버를 호출하지 않는 것을 원칙으로 한다. 신뢰되지 않는 증명 데이터는 검증된 형식으로 파싱하고, 생성 환경과 검증 환경은 프로세스 수준에서 분리하는 것을 목표로 한다.

| 검증 상태           | 의미                                                               |
| ------------------- | ------------------------------------------------------------------ |
| `UNPROVEN`          | 명제 선언 또는 미완성 증명                                         |
| `VERIFIED`          | 자체 커널이 허용된 공리 및 규칙 아래 검증                          |
| `EXTERNAL_VERIFIED` | 명시한 외부 검증 환경(`.axwa` 증명서)에서 검증되었으나 자체 커널 검증은 미완료 |
| `REJECTED`          | 증명 객체 또는 추론 단계 검증 실패                                 |

`VERIFIED`는 무조건적인 진리 보증이 아니라 사용된 논리 체계, 공리, 구현의 정확성에 상대적인 검증 결과이다. 검증 실패나 탐색 시간 초과는 명제가 거짓이라는 뜻이 아니다.

### External Backends

SymPy는 기호 연산, SMT 솔버는 추론 후보 및 인증서 생성, Lean은 지원되는 논리 범위의 교차 검증에 활용한다. 외부 도구의 성공 응답만으로 자체 정리를 승인하지 않는다. 인증서를 내부 증명 객체로 재구성하여 커널에서 검증할 수 있는 경우에만 `VERIFIED` 상태를 부여한다.

## 8. Command-Line Interface

다음 명령이 구현되어 있다 (규범: [docs/language-spec.md §8](docs/language-spec.md#8-인증서와-명령행)).

```bash
uv run axw --help
uv run axw check examples/logic/implication.py   # 증명 코드를 실행하고 커널로 검증
uv run axw verify proof.axwp                     # 사용자 코드 없이 인증서만 커널로 재검증
uv run axw verify proof.axwp --allow NAME=HASH   # 표준 외 공리를 해시와 함께 허용
uv run axw axioms examples/logic/implication.py  # 정리마다 의존하는 공리 나열
uv run axw prove proofs.py                       # 증명이 없는 정리를 ctx.prove()로 찾아 검증
uv run axw export-lean proof.axwp -o proof.lean --check   # Lean 4 교차 검증 (docs/interop-spec.md)
uv run axw search examples/logic/implication.py imp trans  # 이름·명제로 정리 찾기 (docs/ai-spec.md)
uv run axw bench --json results.json                     # 자동화 벤치마크 (docs/ai-spec.md)
uv run axw bench --suite eval --solver prove --trace t.jsonl  # 평가 모음과 탐색 기록 (ai-spec §8)
uv run axw graph proof.axwp --why THEOREM classical.em    # 의존 그래프와 의존 경로 (docs/tooling-spec.md)
uv run axw check proofs.py --json                         # 검사 결과 JSON (편집기 연동용)
uv run axw lsp                                            # 표준 입출력 언어 서버 (docs/tooling-spec.md)
```

저장소 루트의 래퍼 스크립트로 `uv run` 없이 실행할 수 있다. 래퍼는 어느 디렉터리에서 호출해도 이 프로젝트 환경을 사용하며, 상대 경로는 현재 디렉터리 기준이다.

```bash
axw.bat check examples\logic\implication.py   # Windows (cmd, PowerShell)
./axw check examples/logic/implication.py      # Linux / macOS
```

인증서(`.axwp`)는 `thy.check()` 후 `thy.export(path)`로 만든다. 형식은 [docs/kernel-spec.md](docs/kernel-spec.md)를 따른다. 기본 형식 v2는 반복되는 부분 트리를 한 번만 쓰고, 경로가 `.gz`로 끝나면 gzip으로 감싼다 (`num.analysis`: v1 22.8 MB, v2 3.1 MB, gzip 0.35 MB). 해시는 형식과 무관하다.

`.axw`는 향후 독립 DSL의 소스 파일 확장자이다.

## 9. AI-driven Theorem Proving

AxiomAI는 현재 목표와 가정, 사용 가능한 정리, 전술 실행 결과를 입력으로 하여 다음 추론 단계를 탐색한다.

```mermaid
flowchart LR
    S[Proof State] --> R[Theorem Retrieval]
    R --> A[AI / Search Policy]
    A --> T[Tactic Execution]
    T --> K[Proof Check]
    K -->|Incomplete or rejected| S
    K -->|Complete and verified| V[Verified Theorem]
```

초기에는 규칙 기반 탐색을 구현하고, 이후 LLM, RAG, MCTS 및 강화학습을 선택적으로 도입한다. AI의 추측과 증명 후보는 커널 검증 결과와 분리하여 관리한다.

## 10. Testing and Code Quality

다음 명령으로 검사한다.

```bash
# 단위 및 통합 테스트
uv run pytest

# 커널 및 전체 패키지 커버리지
uv run pytest --cov=axiomweave --cov-report=term-missing

# 린트 및 포맷
uv run ruff check .
uv run ruff format --check .

# 정적 타입 검사
uv run mypy src/axiomweave
```

GitHub Actions([.github/workflows/ci.yml](.github/workflows/ci.yml))는 `master` 푸시와 풀 리퀘스트마다 Ubuntu와 Windows에서 위 검사와 벤치마크의 빠른 부분(참조 증명 검증, 명제·일차 범주의 `auto`)을 실행한다. 전체 벤치마크는 수 분이 걸리므로 CI에 넣지 않는다.

테스트 전략은 정상 증명뿐 아니라 잘못된 증명의 거부를 중점적으로 다룬다. 잘못된 전제, 자유 변수 유출, 양화 규칙 위반, 순환 참조, 허용되지 않은 공리와 인증서 변조 등을 포함한다. Hypothesis 기반 속성 테스트 및 외부 증명 시스템과의 제한적 교차 검증도 추진한다.

테스트 통과와 코드 커버리지 자체는 커널의 논리적 건전성을 증명하지 않는다.

M15c의 [Rust 독립 재검증기](docs/rust-verifier.md)는 Python 없이 L0–L5의 인증서를
검사한다. `cargo build --locked --release --manifest-path rust/axw-check/Cargo.toml`로
별도로 빌드하며, 전체 라이브러리·예제의 v1·v2·gzip 인증서와 변이 입력을 Python
커널과 대조하는 재현 도구·CI를 제공한다. Python 패키지의 필수 의존성은 바뀌지 않는다.

M15d의 [Lean 메타 이론 형식화](docs/kernel-metatheory.md)는 L0–L2 규칙의 표준 모형
건전성과 de Bruijn·유전 대입의 성질을 증명한다. Lean 4.36.0이 설치된 환경에서
`uv run python tools/check_metatheory.py`로 빌드·공리 감사·거부 시험을 재현한다.
이는 명세 모형의 증명이며 Python·Rust 실행 코드 전체의 정확성 증명과 구별한다.

### Build

```bash
uv build
```

빌드 결과는 `dist/`에 생성된다 (sdist와 wheel). v1.1.0의 wheel은 프로젝트와 분리된 환경에 설치하여 `axw check`, `axw verify`(gzip 인증서 포함), `axw bench`가 동작함을 확인하였다:

```bash
uv run --isolated --no-project --with dist/axiomweave-1.1.0-py3-none-any.whl axw --help
```

PyPI 배포는 패키지명 사용 가능 여부를 확인한 뒤 진행한다.

## 11. Roadmap

앞으로의 계획은 [docs/roadmap.md](docs/roadmap.md), 완료한 작업의 상세 이력은 [docs/history.md](docs/history.md)에 있다.

이정표 번호는 개발 진도를 나타내며 버전과 일대일로 대응하지 않는다. 관련 이정표를 묶은 주요 개발 단계가 완성될 때만 마이너 버전을 올리고, 새 공개 기능을 추가하지 않는 호환 수정은 패치로 배포한다. 계획 버전과 배포 기준은 [로드맵의 버전 정책](docs/roadmap.md#11-확장-원칙과-버전-정책)을 따른다.

- **완료:** M0–M11 (v0.7.0). 검증 커널 L0–L2D와 고차 논리 L4, Python DSL과 계산 전술, 정리 300개의 산술 라이브러리(산술의 기본 정리 포함), 고차 라이브러리 `hol`(외연성, 함수, 술어 집합, 고차 귀납), Lean·Z3·SymPy 연계, 자동 증명과 평가 모음.
- **완료:** M12 수 체계와 해석학 (v0.8.0). M12a(타입 정의와 상수 명세의 설계), M12b(단편 L4T의 구현), M12c(정수와 유리수), M12d(데데킨트 실수: 순서체 법칙, 완비성, 제곱근), M12e(기초 해석학: 극한, 코시 완비성, 연속성, 중간값 정리), M12f(수 표기, 수 체계별 `ring`, `linarith`, 수 체계의 반례 탐색).
- **완료:** M13 대수 구조 (v0.9.0), M14 귀납적 자료형과 다형성 L5 (v0.10.0), M15 신뢰 기반 강화 (v1.0.0: 검증 분리, 인증서 형식 v2, Rust 독립 재검증, `EXTERNAL_VERIFIED`, Lean 메타 이론 형식화), M16 급수와 초등 함수 (v1.1.0: 실수·복소 급수, `Complex`, 급수 정의 `exp`·`cos`·`sin`, 일반 오일러 공식), M17 초등함수 법칙·π·오일러 항등식 (v1.2.0: `num.exp_laws`, `num.pi`, $e^{i\pi} + 1 = 0$), M18 집합·유한 지표·유한합 기반 (v1.3.0: `hol.relation`, `data.fin_bigop`, `alg.binomial`).
- **장기 과제:** AI 증명 탐색 모델, `.axw` 독립 문법, 의존 타입 연구, 배포.

## 12. Contributing

기여를 시작할 때는 먼저 논리 명세와 검증 커널 설계를 확인한다.

1. 변경할 논리 규칙 또는 기능의 명세를 작성한다.
2. 정상 및 실패 사례에 대한 테스트를 추가한다.
3. 구현 후 `pytest`, `ruff`, `mypy` 검사를 수행한다.
4. 변경 이유, 공리 의존성 및 신뢰 기반에 미치는 영향을 문서화한다.

커널 추론 규칙, 공리 및 인증서 검증의 변경은 일반 전술 추가보다 엄격하게 검토한다. 검증 우회 기능이나 증명되지 않은 명제를 승인하는 구현은 허용하지 않는다.

## 13. References

- [Lean 4 — Theorem Proving in Lean](https://lean-lang.org/theorem_proving_in_lean4/)
- [Mathlib](https://github.com/leanprover-community/mathlib4)
- [Rocq](https://rocq-prover.org/)
- [Isabelle](https://isabelle.in.tum.de/)
- [HOL Light](https://github.com/jrh13/hol-light)
- [Knuckledragger](https://github.com/philzook58/knuckledragger)
- [Lean4Lean](https://github.com/digama0/lean4lean)
- [SymPy](https://www.sympy.org/)
- [Z3](https://github.com/Z3Prover/z3)
- [cvc5](https://cvc5.github.io/)
- [uv documentation](https://docs.astral.sh/uv/)
- [uv project management](https://docs.astral.sh/uv/guides/projects/)

## 14. License

Apache License 2.0을 따른다. 전문은 [LICENSE](LICENSE)에 있다.

Copyright 2026 Doosik Kim

---

**AxiomWeave — Weaving Axioms into Mathematical Truth.**
