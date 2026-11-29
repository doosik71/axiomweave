# Changelog

이 프로젝트의 주요 변경을 기록한다. 형식은 [Keep a Changelog](https://keepachangelog.com/ko/1.1.0/)를, 버전은 [Semantic Versioning](https://semver.org/lang/ko/)을 따른다.

## 미배포 (Unreleased)

### 추가

- 단편 L2S: 공리·정리의 종 매개변수. 한 번 증명한 정리를 모든 종에서 `ctx.thm(t, sorts={A: U})`로 인스턴스화한다 ([logic-spec.md §15](docs/logic-spec.md#15-단편-l2s-종-매개변수), [kernel-spec.md §16](docs/kernel-spec.md#16-단편-l2s-종-매개변수), [language-spec.md §15](docs/language-spec.md#15-단편-l2s-dsl-종-매개변수)). 매개변수가 없는 선언과 표준 공리의 해시는 바뀌지 않는다.
- `SortParam`, 예제 `examples/logic/polymorphism.py`. Lean 내보내기는 종 매개변수를 `Type` 인자로 옮긴다.
- 표준 Theory `predicate`: 종 매개변수를 쓰는 등식과 양화사의 법칙 13개 (공리 없음, [language-spec.md §10.3](docs/language-spec.md#103-predicate)).
- 자연수 순서: 축약 표기 `le`, `lt`(∃k. m + k = n)와 Theory `arith.order`의 정리 25개(추이·반대칭, 엄격 순서, 덧셈과의 관계, 전순서 `le_total`, `lt_or_ge`) (공리 추가 없음, [language-spec.md §14.6](docs/language-spec.md#146-순서)). 벤치마크에 순서 문제 4개 추가 (64문제). 예제 `examples/arithmetic/order.py`.
- `ctx.prove()`의 시험마다 `auto` 단계 한도를 20 000으로 두어 실패를 빠르게 한다.
- `ctx.auto()`의 일차 탐색: ∃R에 시퀀트의 함수 기호를 한 번 적용한 합성 증인을 더하고, 등식 닫기를 합동 폐포로 바꾸었다 ([ai-spec.md §6.3–6.4](docs/ai-spec.md#64-등식-폐포-합동-폐포)). 벤치마크의 provable 55문제를 모두 푼다.
- 벤치마크에 어려운 문제 9개 추가 (73문제, provable 62 · unprovable 11): PHP(5,4), 약한 배중률, 종 매개변수 문제, 4단계 인스턴스화, 이중 부정 이동, 왼쪽 소거 등. `portfolio`가 59/62를 푼다.
- 종 인자 추론: `ctx.thm(t)`가 정할 수 없으면 `SchemaFact`를 돌려주고 `exact`, `apply`, `spec`, `mp`가 목표나 인자로부터 종을 정한다. `ctx.search()`는 종 매개변수를 맞추고, `ctx.prove()`는 다형 보조 정리를 목표의 종으로 인스턴스화한다 ([language-spec.md §15.6](docs/language-spec.md#156-종-인자-추론)).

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
