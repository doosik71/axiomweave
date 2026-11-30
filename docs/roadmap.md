# AxiomWeave 로드맵

> **현재:** v0.6.0 (2026-11-30). 완료한 이정표 M0–M10, 다음 단계 M11(고차 논리 L4), 장기 과제의 세 부분으로 나눈다. 다음 단계의 버전은 예상이며, 각 단계는 [AGENTS.md](../AGENTS.md)의 원칙대로 명세를 먼저 쓰고 거부 사례 테스트와 함께 구현한다. 변경 내용은 [CHANGELOG.md](../CHANGELOG.md)를 참조한다.

## 1. 완료

- [x] **M0 — Specification:** 논리 체계, 표현식 및 증명 객체 형식 명세
- [x] **M1 — AxiomCore:** 명제 논리 AST 및 최소 자연 연역 검증 커널
- [x] **M2 — AxiomWeave v0.1:** Python DSL, 기본 전술, 명제 논리 정리 라이브러리(`classical`, `propositional`) 및 CLI
- [x] **M3 — Arithmetic:** 타입이 지정된 항, 양화사, 등식, 자연수 및 귀납법 ([logic-spec §12–§14](logic-spec.md#12-단편-l1-일차-술어-논리), 표준 Theory `arith`)
- [x] **M4 — Interoperability:** SymPy, SMT, Lean 연계와 검증 가능한 인증서 변환 (Lean 4 내보내기와 Lean 4.34.1·4.36.0 교차 검증, Z3 반례 탐색, SymPy 다항식 등식 전술: [interop-spec](interop-spec.md))
- [x] **M5 — AxiomAI:** 정리 검색, 자동 증명 탐색 및 벤치마크 (`ctx.auto()`, `ctx.search()`/`axw search`, `ctx.prove()`, `axw bench`; 완료 시점 60문제 중 provable 51문제, 현재 90문제 중 provable 75문제 모두 해결: [ai-spec](ai-spec.md))
- [x] **M6 — Tooling:** Jupyter, IDE 및 증명 지식 그래프 (인증서 의존 그래프 `axw graph`, Jupyter 표시와 예제 노트북, 표준 입출력 언어 서버 `axw lsp`: [tooling-spec](tooling-spec.md))
- [x] **M7 — 정리와 배포 (v0.3.0):** 명령 `axw axioms`·`axw prove`, GitHub Actions CI, README와 구현의 불일치 정리, `arith.divisibility`·`arith.prime` 배포
- [x] **M8 — 정의와 계산 (v0.4.0):**
  - 정의는 커널 선언으로 결정하였다: 단편 L2D의 명시 정의와 `Nat`의 원시 재귀 정의를 커널이 모양까지 검사하며, 원시 재귀 정의의 참조는 표준 산술 공리 7개에 의존한다 ([logic-spec §17](logic-spec.md#17-단편-l2d-정의), [kernel-spec §18](kernel-spec.md#18-단편-l2d-정의)). DSL은 `thy.define`, `thy.define_rec`이다.
  - 계산 전술 `eval_num`, `norm_num`, `decide`, `interval_cases` ([language-spec §14.9](language-spec.md#149-계산-전술))와 `ctx.prove()`의 `decide`·경우 분할 계획.
  - 완료 기준 충족: `portfolio`가 provable 75문제를 모두 푼다 (`prime_two` 포함, 전체 743초 → 497초). `arith.function`의 `fact`, `pow`와 팩토리얼을 쓰는 소수의 무한성 `exists_prime_gt_fact`. v0.3.0으로 만든 예제 인증서 7개가 새 커널에서 그대로 검증되고, 수동 증명의 인증서는 바이트 단위로 같다.
  - `gcd`는 매개변수가 바뀌는 재귀(유클리드 호제법)라 고정 매개변수의 원시 재귀로 바로 쓸 수 없어 M9로 넘겼다. 정의의 Lean 내보내기는 Lean 4.36.0으로 교차 검증하였다.
- [x] **M9 — 라이브러리 확장 (v0.5.0):**
  - [x] 정수론의 도구: 절단 뺄셈·경우 함수·`mod`/`div`(`arith.mod`), 유계 탐색으로 정의한 `gcd`와 호제법 `gcd_rec`(`arith.gcd`), 합동식(`arith.congruence`), 자연수 꼴의 베주 항등식·가우스 보조정리·`lcm`(`arith.number`) ([language-spec §14.11–14.15](language-spec.md#1411-뺄셈-경우-함수-나머지)).
  - [x] 유한합: 합마다 정의하는 `thy.define_sum`과 가우스·제곱합·세제곱합·등비합의 닫힌 꼴(`arith.sum`). 리스트는 귀납적 자료형이 필요하여 L5로 미룬다.
  - [x] 산술의 기본 정리의 유일성: 소인수의 중복도 `val(p, n)`과 그 특성 `val_unique`, 가법성 `val_mul`(`arith.factor`, [language-spec §14.16](language-spec.md#1416-소인수의-중복도)).
  - [x] 산술의 기본 정리의 존재: 소수 판정 `primeb`와 유계 곱 `fprod`로 $\prod_{i \le n} \mathrm{fac}(n, i) = n$(`factorization`), 수의 유일성 `eq_of_val_eq`(`arith.fta`, [language-spec §14.17](language-spec.md#1417-산술의-기본-정리)).
  - 정수 `Int`는 M9에서 제외하고 수 체계(장기 과제)로 옮겼다.
  - 완료 기준 충족: 검증된 정리 300개, 이후 제안서 목표인 500개.
- [x] **M10 — 자동화의 일반화 (v0.6.0):** [ai-spec §8](ai-spec.md#8-자동화의-일반화-m10)
  - 결과: `dev` 모음은 provable 75문제를 모두 풀며 전체 약 500초 → 200.6초. 처음 보는 `eval` 모음(M9 라이브러리 정리 160개)에서 `prove`는 17/160(10.6%)을 풀었다. 정의를 펼치지 않는 것이 가장 큰 원인이다.
  - 벤치마크를 개발용과 평가용으로 나누고, 평가용 문제는 휴리스틱을 고칠 때 보지 않는다 (제안서 §14의 비공개 평가 집합).
  - Z3 반례 탐색(`ctx.counterexample()`)을 `prove` 앞에서 실행하여 거짓 목표를 빠르게 버리고, 문제마다 시간 예산을 둔다.
  - `prove`가 찾은 계획과 실패를 (목표, 계획, 결과) 기록으로 남긴다. 장기 과제인 AI 증명 탐색 모델의 학습 데이터가 된다.
  - 완료 기준 충족: 평가 집합 성공률 보고, 전체 벤치마크 시간 절반(v0.4.0 기준 약 500초).

첫 번째 릴리스(v0.1.0)의 완료 기준인 명제 논리 증명 객체의 생성과 독립 재검증, 사전에 정의한 잘못된 증명 테스트의 거부는 모두 충족되었다 ([specification.md §8.1](specification.md#81-점검-결과)).

## 2. 다음 단계

| 이정표 | 예상 버전 | 목표 | 완료 기준 |
| ------ | --------- | ---- | --------- |
| M11 — 고차 논리 (L4) | v0.7 | 함수와 술어를 값으로 다루고 양화하는 단순 타입 고차 논리 단편 | 귀납 원리를 하나의 고차 정리로 표현하고 사용 |

- [ ] **M11 — 고차 논리 (L4)** ([specification.md](specification.md)의 단계 L4, 원래 장기 과제에서 앞당김)
  - **논리** ([logic-spec](logic-spec.md)에 새 절): 함수 타입 $\sigma \to \tau$의 항, λ 추상과 적용, 함수와 술어($\sigma \to \mathit{Prop}$)에 대한 양화 $\forall f{:}\sigma \to \tau$. 지금의 스키마 변수(`atom`, `pvar`)와 공리·정리의 스키마적 인스턴스화는 고차 양화의 특수한 경우가 된다 ([logic-spec §16](logic-spec.md#16-확장-시-유의-사항)).
  - **커널** ([kernel-spec](kernel-spec.md)에 새 절): 새 단편 값 `"L4"`, 타입 검사의 확장, 새 태그(`lam`, 적용)와 도출 노드. L0–L2D 인증서와 선언 해시는 그대로 검증되어야 한다 (kernel-spec §17).
  - **DSL** ([language-spec](language-spec.md)에 새 절): 함수 종의 변수, λ와 적용의 표기, 고차 양화를 다루는 전술(`intro`, `spec`, `apply`의 확장).
  - **라이브러리:** 귀납 원리를 공리 스키마가 아니라 $\forall P{:}\mathit{Nat} \to \mathit{Prop}.\ P(0) \to (\forall n.\, P(n) \to P(S n)) \to \forall n.\, P(n)$ 하나의 정리로 표현한다. 집합을 술어로 다루고, 함수의 합성·단사·전사의 기본 정리를 둔다.
  - **연계:** Lean 내보내기와 교차 검증의 확장. Z3 반례 탐색은 고차 목표에서 건너뛴다.
  - **결정 필요 (명세 단계):**
    1. β 변환: 커널이 β 정규화를 하는가, 아니면 L1처럼 정규형만 받는가 (logic-spec §12의 L1 방식).
    2. 외연성: 함수 외연성과 명제 외연성을 표준 정책의 공리로 둘 것인가.
    3. 비술어성: $\mathit{Prop}$ 자체에 대한 양화($\forall P{:}\mathit{Prop}$)를 허용할 것인가.
    4. 선택: 힐베르트 ε나 기술 연산자를 둘 것인가 (실수 구성 등 이후 단계에 영향).
  - **완료 기준:** 귀납 원리의 고차 정리와 그것을 쓰는 증명, 거부 사례 테스트와 새 검사의 변이 시험, 이전 버전 인증서의 재검증과 해시 유지, Lean 4 교차 검증.

## 3. 장기 과제

- [ ] **AI 증명 탐색 모델** (M11에서 연기):
  - M10의 탐색 기록(시험한 계획 2339개)으로 보조 정리 순위와 계획 순서를 학습한다.
  - LLM이 전술을 제안하고 커널이 검증하는 루프를 선택적 extra로 둔다. AI의 출력은 커널 검증 전까지 `VERIFIED`가 되지 않는다. **결정 필요:** 외부 API를 쓸지와 그 extra의 범위.
  - M10에서 드러난 가장 큰 한계는 `prove`가 정의를 보조 정리로 쓰지 않는 것이다. 이를 고친 뒤에는 `eval` 모음을 더는 처음 보는 문제로 볼 수 없으므로, 새 평가 집합과 함께 다룬다.
  - 완료 기준: 평가 집합에서 규칙 기반 `prove`보다 높은 성공률, 오프라인에서도 모든 기존 기능 동작.
- [ ] **수 체계와 해석학:** M11의 L4 위에서 정수 `Int`, 유리수 `Rat`, 실수 `Real`(코시 수열 또는 데데킨트 절단 구성), 극한과 연속의 기본 정리. README 4.2–4.3의 실수 예시가 실제로 동작하는 것을 완료 기준으로 한다.
- [ ] **대수 구조:** 군·환·체를 종 매개변수(L2S)와 L4로 표현하는 구조와 기본 정리 (제안서 §9의 AxiomLib `Algebra/`).
- [ ] **귀납적 자료형과 다형성 (L5):** 리스트 등 귀납적 자료형과 다형 종. M9에서 미룬 리스트와 일반 유한합을 여기서 다룬다.
- [ ] **신뢰 기반 강화:** `EXTERNAL_VERIFIED` 상태(Lean 교차 검증 결과를 인증서와 함께 기록), 증명 생성과 검증의 프로세스 분리(README §7), 커널 규칙의 Lean 형식화 또는 독립 재구현과의 대조 검사.
- [ ] **독립 문법 `.axw`:** Python DSL과 같은 인증서를 만드는 파서와 언어 서버 지원. Python 내장 DSL은 계속 지원한다.
- [ ] **의존 타입 연구:** L4 이후 의존 타입의 필요성과 커널 비용을 검토하는 연구 과제. 채택 여부는 검토 뒤에 정한다.
- [ ] **배포와 생태계:** PyPI 배포(패키지명 확인 후), VS Code 확장으로 `axw lsp` 묶음 배포, 버전 태그와 릴리스 자동화.

## 4. 알려진 작은 과제

- **인증서 크기:** `thy.export`가 들여쓴 JSON을 쓰므로 깊은 증명의 인증서가 압축 JSON보다 30–60배 크다. 산술 라이브러리 전체의 인증서가 약 42 MB로, `axw verify`의 한도 64 MiB([kernel-spec §8.5](kernel-spec.md#85-자원-제한))에 다가가고 있다. 압축 JSON으로 바꾸는 것을 검토한다 (기존 동작의 변경).
