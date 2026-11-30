# Changelog

이 프로젝트의 주요 변경을 기록한다. 형식은 [Keep a Changelog](https://keepachangelog.com/ko/1.1.0/)를, 버전은 [Semantic Versioning](https://semver.org/lang/ko/)을 따른다.

## 미배포 (Unreleased)

### 명령행

- `axw axioms FILE.py`: 검사한 뒤 정리마다 커널이 확인한 공리 의존과 Theory 전체의 합집합(`uses:`)을 출력한다 ([language-spec.md §8](docs/language-spec.md#8-인증서와-명령행)).
- `axw prove FILE.py`: 증명이 없는 정리마다 `ctx.prove()`를 증명으로 삼아 검사하고, 시도한 정리마다 `found`/`open`을 출력한다. 사용자 파일은 고치지 않는다.

### 개발

- GitHub Actions CI: Ubuntu와 Windows에서 `ruff`, `mypy`, `pytest`, 벤치마크 참조 증명 검증과 명제·일차 범주의 `auto` 실행.

### 라이브러리

- `arith.divisibility`: 나누어떨어짐 축약 표기 `dvd(m, n)` (∃k. m · k = n)와 정리 24개 — 곱셈 소거·`mul_eq_zero`, 곱셈과 순서, 나누어떨어짐의 법칙(추이·반대칭·합·`le_of_dvd`), 나눗셈 정리 `exists_div_mod`와 유일성 `div_mod_unique`. 새 상수·공리 없이 표준 `arith` 공리만 사용 ([language-spec.md §14.7](docs/language-spec.md#147-곱셈-나누어떨어짐-나눗셈)).
- 예제 `examples/arithmetic/divisibility.py`.
- `arith.prime`: 축약 표기 `is_gcd(g, a, b)`, `prime(p)`와 정리 18개 — 강한 귀납 스키마, 나누어떨어짐의 결정 가능성, 최대공약수의 유일성·존재(유클리드 호제법)·배율, 소인수의 존재, 유클리드 보조정리 `prime_dvd_mul`, 소수의 무한성 `exists_prime_gt`(팩토리얼 대신 공배수 사용). 배중률과 새 공리 없이 표준 `arith` 공리만 사용 ([language-spec.md §14.8](docs/language-spec.md#148-강한-귀납-최대공약수-소수)).
- 예제 `examples/arithmetic/prime.py`.

### 자동화

- `ctx.prove()`: 증인 + `ring` 계획(SymPy로 증인을 고르고 정의 등식을 바꾼 뒤 `ring`), 귀납 뒤의 깊은 탐색(`auto` depth 6), 보조 정리 선택에서 치환형 등식(`add_comm` 등) 제외 ([ai-spec.md §7.3–7.4](docs/ai-spec.md#74-계획-열거)).
- 벤치마크: 미해결이던 `iterate_4`, `add_left_cancel`, `le_add_both`를 풀어 `portfolio`가 provable 62문제를 모두 푼다.
- `ctx.prove()`: 목표에 ∃가 없으면 ∃를 담은 보조 정리(`le_refl` 등)를 고르지 않고, 증인 + `ring` 계획의 후보에 0과 1을 더한다 ([ai-spec.md §7.3–7.4](docs/ai-spec.md#73-보조-정리-선택)).
- 벤치마크: 나누어떨어짐 문제 7개(provable 5 · 거짓 2)를 더하여 80문제가 되었다. `prove`가 새 provable 문제 4/5를 풀고, `mul_eq_zero`는 보조 정리 선택 때문에 미해결이다.
- `ctx.prove()`: 두 번째 보조 정리 선택 — 목표의 항에 맞는 펼침 등식(`mul_succ` 등)이 더하는 기호까지 허용하고, 목표나 펼친 항과 맞는 패턴 수로 순위를 매긴다. 마지막 계획으로만 시험한다 ([ai-spec.md §7.3](docs/ai-spec.md#73-보조-정리-선택)). `mul_eq_zero`를 풀어 `portfolio`가 provable 67문제를 모두 푼다.
- 벤치마크: 소수·최대공약수 문제 10개(provable 8 · 거짓 2)를 더하여 90문제가 되었다. `portfolio`가 provable 70/75를 풀고, 미해결 5문제는 연언 분할과 경우 분석이 필요한 새 문제이다 ([ai-spec.md §5](docs/ai-spec.md#5-벤치마크)).
- `ctx.prove()`: 연언 목표를 나눠 성분마다 푸는 분할 계획, 증인 + `ring` 계획을 맨 앞으로, 두 번째 선택에 전제·결론 맞추기 점수(전제의 크기로 가중)와 최고 점수 정리만의 좁힌 선택 ([ai-spec.md §7.3–7.4](docs/ai-spec.md#74-계획-열거)). `gcd_two_four`와 `prime_dvd_square`를 새로 푼다.
- `ctx.prove()`: 전방 연쇄 — 정리와 전제가 있는 가정을 규칙으로 가정에 적용한 결론을 3회까지 더하고, ⊥이나 목표에 닿으면 `auto()`로 닫는다. 싸므로 귀납 앞에서 시험한다 ([ai-spec.md §7.4](docs/ai-spec.md#74-계획-열거)). `not_prime_one`, `is_gcd_unique`를 새로 풀어 `portfolio`가 provable 74/75를 풀고, 전체 벤치마크는 1200초에서 743초로 줄었다.

## 0.2.0 - 2026-11-29

### 커널

- 단편 L2S: 공리·정리의 종 매개변수(`sort_params`)와 참조 노드의 종 인자(`sorts`). 커널은 참조하는 선언의 매개변수를 정확히 정하도록 요구하고, 치환 전에 양화사의 종을 바꾼다 ([logic-spec.md §15](docs/logic-spec.md#15-단편-l2s-종-매개변수), [kernel-spec.md §16](docs/kernel-spec.md#16-단편-l2s-종-매개변수)). 새 검사는 모두 변이 시험으로 점검하였다.
- 호환성: 매개변수가 없는 선언과 표준 공리의 해시는 바뀌지 않으며, 0.1.0의 L0–L2 인증서는 그대로 검증된다.

### 언어

- `SortParam`과 `ctx.thm(t, sorts={A: U})` ([language-spec.md §15](docs/language-spec.md#15-단편-l2s-dsl-종-매개변수)).
- 종 인자 추론: `ctx.thm(t)`가 종을 정할 수 없으면 `SchemaFact`를 돌려주고 `exact`, `apply`, `spec`, `mp`가 목표나 인자로부터 정한다 ([§15.6](docs/language-spec.md#156-종-인자-추론)).
- 자연수 순서의 축약 표기 `le`, `lt` (∃k. m + k = n, [§14.6](docs/language-spec.md#146-순서)).
- Lean 내보내기는 종 매개변수를 `Type` 인자로 옮긴다.

### 라이브러리

- `predicate`: 종 매개변수를 쓰는 등식과 양화사의 법칙 13개, 공리 없음 ([§10.3](docs/language-spec.md#103-predicate)).
- `arith.order`: 순서 정리 25개(추이·반대칭, 엄격 순서, 덧셈과의 관계, 전순서 `le_total`, `lt_or_ge`), 표준 `arith` 공리만 사용.
- 예제 `examples/logic/polymorphism.py`, `examples/arithmetic/order.py`.

### 자동화

- `ctx.auto()`: ∃R의 합성 증인(시퀀트의 함수 기호를 한 번 적용한 항)과 합동 폐포 등식 닫기 ([ai-spec.md §6.3–6.4](docs/ai-spec.md#64-등식-폐포-합동-폐포)).
- `ctx.search()`는 후보의 종 매개변수를 맞추고, `ctx.prove()`는 다형 보조 정리를 목표의 종으로 인스턴스화한다.
- `ctx.prove()`의 시험마다 `auto` 단계 한도를 20 000으로 두어 실패를 빠르게 한다 ([ai-spec.md §7.4](docs/ai-spec.md#74-계획-열거)).

### 벤치마크

- 73문제 (provable 62 · unprovable 11). 순서 문제 4개와 어려운 문제 9개(PHP(5,4), 약한 배중률, 종 매개변수 문제, 4단계 인스턴스화, 이중 부정 이동, 왼쪽 소거 등)를 더하였다.
- `portfolio`가 provable 59/62를 푼다. 미해결: `iterate_4`, `add_left_cancel`, `le_add_both` ([ai-spec.md §5](docs/ai-spec.md#5-벤치마크)).

## 0.1.0 - 2026-11-29

첫 릴리스. [specification.md §8](docs/specification.md#8-v01-적합성-기준)의 v0.1 적합성 기준을 충족한다 (점검 결과: §8.1).

### 커널 (AxiomCore)

- 표준 라이브러리만 쓰는 신뢰 커널. 규칙 태그 도출 트리를 검사하고 결론을 재계산한다 ([kernel-spec.md](docs/kernel-spec.md)).
- 단편 L0(직관주의 명제 논리 자연 연역), L1(다종 일차 술어 논리, de Bruijn 인덱스, 스키마 술어 변수), L2(종별 등식), 단계 L3(공리적 페아노 산술, 귀납 스키마) ([logic-spec.md](docs/logic-spec.md)).
- 자기완결 인증서 `.axwp`: 정규 JSON, SHA-256 선언·번들 해시, 해시로 묶인 공리 허용 목록 (`classical.em`, `arith.*` 7개).
- 거부 사례 우선의 건전성 테스트와 변이 시험으로 검사를 점검하였다.

### 언어 (Python DSL)

- `Theory`, `@thy.theorem`, `@thy.axiom`, `@thy.proof`, `thy.check()`, `thy.export()` ([language-spec.md](docs/language-spec.md)).
- 명제 연산자와 축약 표기, 종·상수, `ForAll`/`Exists`, `Eq`/`Ne`.
- 전술: `intro`, `split`, `left`/`right`, `cases`, `exfalso`, `apply`, `exact`, `assumption`, `have`, `exists`, `obtain`, `induction`, `rfl`, `rewrite`과 전방 연산 `mp`, `spec`, `symm`, `trans`, `congr`, `subst` 등.
- 표준 Theory: `classical`, `propositional`(정리 34개), `arith`(공리 7개, 귀납과 가환 반환 정리 15개).

### 연계

- `axw export-lean`: 인증서를 Lean 4 코어 소스로 내보내기. Lean 4.34.1과 4.36.0으로 교차 검증 ([interop-spec.md §3](docs/interop-spec.md)).
- `ctx.counterexample()`: Z3 반례 탐색과 독립 재검산 (`smt` extra).
- `ctx.ring()`: SymPy로 판정하고 커널이 검사하는 도출로 재구성하는 다항식 등식 전술 (`symbolic` extra).

### 자동화 (AxiomAI)

- `ctx.auto()`: 직관주의 명제 논리의 완전한 결정 절차(G4ip)와 양화사·등식 규칙, E-matching 인스턴스화 ([ai-spec.md](docs/ai-spec.md)).
- `ctx.search()`, `axw search`: 목표에 맞는 정리 검색과 이름 검색.
- `ctx.prove()`: `intro`, `induction`, `auto`, `ring`을 조합하는 증명 탐색 루프.
- `axw bench`: 60문제 벤치마크. `portfolio`가 provable 51문제를 모두 푼다.

### 도구

- `axw graph`: 인증서의 의존 그래프와 `--why` 경로 질의 ([tooling-spec.md](docs/tooling-spec.md)).
- Jupyter HTML 표시와 예제 노트북 `examples/notebooks/tour.ipynb`.
- `axw lsp`: 표준 입출력 언어 서버, `axw check --json`.

### 알려진 제한

- 일차 자동화는 한도 안의 불완전한 탐색이며, `ring`은 단위 단항식 40개와 차수 8까지만 다룬다.
- 고차 논리, 종에 대한 다형성, 실수 등 이후 단계의 이론은 포함하지 않는다.
- PyPI에는 배포하지 않았다.
