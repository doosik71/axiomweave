# Changelog

이 프로젝트의 주요 변경을 기록한다. 형식은 [Keep a Changelog](https://keepachangelog.com/ko/1.1.0/)를, 버전은 [Semantic Versioning](https://semver.org/lang/ko/)을 따른다.

## 1.4.0 - 2026-12-04

대수·선형대수 기반 (M19–M21). 몫 대수·순환군·군 작용, 환·체 위 일변수 다항식, 가군·벡터공간·행렬·행렬식·가역성 이론을 추가한다.

### 몫과 대수 구조 확장 (M19)

- `axiomweave.lib.algebra.quotient` (`alg.quotient`, 정리 24개, [명세](docs/lib/algebra-spec.md)): 추상 몫과 보편 성질, 비가환 환·부분환, 부분군·정규부분군·아이디얼, 몫군·몫환과 제1동형정리를 증명한다.
- `axiomweave.lib.algebra.action` (`alg.action`, 정리 9개, [명세](docs/lib/algebra-spec.md)): 순환군과 군 작용(궤도·안정자군 기초)을 추가한다.
- 구체 예제([examples/algebra/quotient_int.py](examples/algebra/quotient_int.py), [examples/algebra/cyclic_group.py](examples/algebra/cyclic_group.py))와 [단위·거부 테스트](tests/unit/test_m19_quotient.py)를 추가한다.

### 다항식 (M20)

- `axiomweave.lib.algebra.poly` (`alg.poly`, 정리 45개, [명세](docs/lib/algebra-spec.md)): 유한 지지 일변수 다항식 환·차수 규약(`deg(0) = 0`)·평가 준동형·합성·형식 미분(라이프니츠 곱의 미분법)을 증명한다.
- `axiomweave.lib.algebra.poly_field` (`alg.poly_field`, 정리 14개, [명세](docs/lib/algebra-spec.md)): 체 위 다항식 나눗셈·나머지 정리·인수 정리·유클리드 베주 최대공약수·비영 다항식의 근 개수 상한(`roots_card_le_deg`)을 증명한다.
- 유리수 체 예제([examples/algebra/poly_rat.py](examples/algebra/poly_rat.py))와 [단위·거부 테스트](tests/unit/test_m20_poly.py)를 추가한다.

### 선형대수와 행렬 (M21)

- `axiomweave.lib.algebra.linalg` (`alg.linalg`, 정리 24개, [명세](docs/lib/algebra-spec.md)): 가군·벡터공간·선형사상·부분공간·핵/상, 유한 선형결합·선형독립·유한 기저, 슈타이니츠 교환 보조정리(`steinitz_exchange`), 차원 유일성(`basis_card_unique`), 유한 기저 확장(`indep_extend_to_basis`), 계수–퇴화차수 정리(`rank_nullity`)를 증명한다.
- `axiomweave.lib.algebra.matrix` (`alg.matrix`, 정리 27개, [명세](docs/lib/algebra-spec.md)): `Nat` 지표 벡터/행렬 연산·결합법칙(`mat_mul_assoc`)·선형사상 대응(`mat_vec_mul_is_linear`, `mat_vec_mul_comp`), 라플라스 여인수 전개 행렬식 `det`, 교대 다중선형성 유일성(`alt_multilin_unique`), 행렬식 곱셈성(`det_mul`), 수반행렬 크라메르 항등식(`mat_mul_adjugate`), 체 위 행렬식 비영과 가역성 동치(`det_ne_zero_iff_invertible`)를 증명한다.
- 유리수 체 $2 \times 2$ 선형연립방정식 예제([examples/algebra/linear_system.py](examples/algebra/linear_system.py))와 [단위·거부 테스트](tests/unit/test_m21_linalg.py)를 추가한다.

### Changed

- 라이브러리 확장 계획의 M19–M43을 8개 주요 배포 단계로 묶고, 개별 이정표 완료와 마이너 버전 배포를 분리한다. 오류·증명·문서 등의 호환 수정은 패치로, 새 공개 기능은 주요 단계별 마이너 릴리스로 배포한다. 기존 커널·공리 정책(`EXTENSIONAL_AXIOMS`)과 이전 이론 해시는 변경하지 않는다.

## 1.3.0 - 2026-12-04

M18 집합·유한 지표·유한합 기반. 집합족·동치 관계, 대표 리스트에 무관한 유한합·재색인·이중합 교환, 곱 집합 기수, 파스칼 이항계수와 일반 이항정리를 추가한다.

### 집합·유한 지표·유한합 기반 (M18)

- `axiomweave.lib.hol.relation` (`hol.relation`, 정리 27개, [명세](docs/lib/hol-spec.md)): 차집합(`diff`), 서로소(`disjoint`), 집합족·첨자 집합족의 합·교집합(`sUnion`, `sInter`, `iUnion`, `iInter`), 상·역상 법칙 보강, 동치 관계와 동치류(`equiv_class`, `equiv_class_eq_iff`, `equiv_class_disjoint_or_eq`).
- `axiomweave.lib.data.fin_bigop` (`data.fin_bigop`, 정리 22개, [명세](docs/lib/data-spec.md)): 기존 술어 집합과 `nodup` 리스트 표현을 유지하면서 대표 리스트 독립성(`bigop_nodup_equiv`), 유한 집합 위 합 관계 유일성(`finset_bigop_unique`), 서로소 분할·필터 분할(`bigop_disjoint_union`, `bigop_split_filter`), 전단사 재색인(`bigop_reindex_bij`), 유한 곱 리스트·곱 집합 기수(`card_prod`), 이중합 교환(`bigop_product`, `bigop_swap`), 유한 구간 열거 `range_list(n)`을 추가한다.
- `axiomweave.lib.algebra.binomial` (`alg.binomial`, 정리 17개, [명세](docs/lib/algebra-spec.md)): 파스칼 재귀식 이항계수 `choose(n, k)`와 임의의 가환 반환(`CommSemiring`) 위 일반 이항정리 `binomial_theorem`을 증명한다.
- [실행 예제](examples/algebra/binomial.py)(`Nat`, `Int`, `Real` 세 수 체계에서 같은 `bigop` + `range_list` + `binomial_theorem` API 사용)와 [단위·거부 테스트](tests/unit/test_m18_finitary.py)를 추가한다. 커널·공리 정책과 기존 이론 해시는 변경하지 않는다.

## 1.2.0 - 2026-12-04

M17 초등함수 법칙·π·오일러 항등식. 지수 덧셈법칙, 삼각함수 항등식, 실수 상수 π의 구성과 무조건적인 오일러 항등식을 추가한다.

### 초등함수 법칙·π·오일러 항등식 (M17)

- `axiomweave.lib.numbers.exp_laws` (`num.exp_laws`, 정리 40개): 기존 `num.elementary`의 독립 급수 정의를 유지한 채, 코시 곱(Cauchy product)과 지배급수 꼬리 추정으로 `exp_add` (`exp(z + w) = exp(z) * exp(w)`)를 증명하고 `exp_zero`, `cos_zero`, `sin_zero`, `cos_neg`, `sin_neg`, `cos_add`, `sin_add`, `cos_sq_add_sin_sq` (`cos² x + sin² x = 1`), 배각 공식(`cos_two_mul`, `sin_two_mul`)을 유도한다.
- `axiomweave.lib.numbers.pi` (`num.pi`, 정리 23개·상수 명세 2개): `cos`의 4-립시츠 연속성(`cos_continuous`), 교대급수 추정(`cos_two_lt_zero`: `cos(2) < 0`, `sin_pos_on_two`: `(0, 2]` 위에서 `sin(x) > 0`), 기존 사잇값 정리(`num.analysis.intermediate_value`)를 결합해 `half_pi`와 `pi`를 `L4T` 상수 명세로 도입한다. 배각 공식으로 `cos_pi` (`cos(π) = -1`)와 `sin_pi` (`sin(π) = 0`)를 증명하고, `num.elementary.euler`와 결합해 전제 조건 없는 오일러 항등식 `num.pi.euler_identity` (`exp(i·π) + 1 = 0`)를 증명한다.
- 새 공리나 커널 변경은 없으며 `num.pi.euler_identity`는 기존 `EXTENSIONAL_AXIOMS`(산술 공리 7개 + `classical.em`, `hol.funext`, `hol.propext`, `hol.choice.unique_choice`)에만 의존한다.
- [튜토리얼 노트북](docs/tutorial/complex-analysis/07-euler-identity.ipynb)과 [단위 테스트](tests/unit/test_euler_identity.py)(v2/gzip 인증서 왕복 및 `STANDARD_AXIOMS` 정책 거부 포함)를 추가한다.

## 1.1.0 - 2026-12-04

M16 급수와 초등 함수. 실수·복소 급수, 복소수 자료형과 급수 기반 일반 오일러 공식을 추가한다.

### 급수와 초등 함수 (M16)

- 실수 부분합·합 관계, 선형성, 비교·절대수렴 판정, 기하급수, 부분수열·짝수·홀수 부분급수, 팩토리얼 꼬리의 비율 판정.
- 생성자 하나의 `Complex` 자료형, 체 인스턴스, 켤레·유클리드 절댓값·삼각부등식, 성분별 극한과 코시 완비성, 복소 급수의 선형성·절대수렴 판정.
- 복소 `exp`와 실수 `cos`·`sin`을 각각 독립 급수의 유일한 합으로 정의한다. 유한 부분합 항등식과 극한의 유일성으로 일반 오일러 공식 `exp(iθ) = cos θ + i sin θ`를 증명한다. π와 `exp(iπ) + 1 = 0`은 후속 단계로 둔다.
- 새 정리 158개, 정의 10개, 상수 명세 3개와 귀납적 자료형 1개. 커널과 공리는 추가·변경하지 않는다. [명세·검증](docs/elementary-spec.md), [예제](examples/numbers/euler.py), 복소수 튜토리얼 6개.
- `export_lean(..., share_proofs=True)`가 같은 문맥의 반복 증명과 명세 인자 적용을 공유한다. 기본 출력은 유지한다. `tools/check_elementary.py`와 CI에서 인증서 형식별 검사, 기존 해시 대조, Rust 판정·공리 의존성 대조 및 Lean 전체 증명 교차 검증을 수행한다.

## 1.0.0 - 2026-12-03

M15 신뢰 기반 강화. 검증을 분리하고, 독립 구현과 메타 이론 증명으로 커널 판정을 교차 확인한다.

### 분리 검증, 외부 검증 상태, 신뢰 기반 문서 (M15a)

- `check_bundle_isolated`: 인증서 바이트를 `axiomweave.kernel`만 가져오는 별도 프로세스에서 검사한다. `Theory.check(isolated=True)`와 `axw check --isolated`가 이를 쓴다. 증명 코드의 메모리 내 커널 변조가 판정에 영향을 주지 못함을 테스트로 확인한다.
- 외부 검증 증명서(`.axwa`; `Attestation`, `attest_lean`, `save_attestation`, `load_attestation`)와 상태 `EXTERNAL_VERIFIED`. 이 상태는 의존 정리로 전파되고 `VERIFIED`와 섞이지 않으며, `.axwp` 인증서와 선언 해시를 바꾸지 않는다.
- [docs/trust-base.md](docs/trust-base.md): 신뢰해야 하는 구성 요소, 커널 모듈의 규모와 상한(핵심 3,500줄, 전체 4,000줄), 커널 변경 시 검토 절차.

### 인증서 형식 v2 (M15b)

- 인증서 형식 v2 ([kernel-spec §22](docs/kernel-spec.md#22-인증서-형식-v2-구조-공유와-압축-m15b)): 반복되는 부분 트리를 공유 표 `shared`에 한 번만 쓰고 `{"#": i}`로 참조한다. 파일은 gzip으로 감쌀 수 있다. 선언 해시와 번들 해시는 펼친 v1 번들의 해시이므로 형식을 바꿔도 해시가 같다.
- `thy.export(path)`의 기본 형식이 v2가 되었다. `format_version=1`, `compress=True`(또는 `.gz` 경로)를 고를 수 있다. 커널은 v1, v2, gzip을 모두 검증하고, 펼친 크기·노드 수·깊이의 한도로 지수적으로 커지는 공유를 거부한다.
- 크기: 라이브러리와 예제 51개 Theory의 합이 212.1 MB(v1)에서 32.6 MB(v2), 3.8 MB(gzip)로 줄었다. `num.analysis`의 커널 검사 시간은 약 9–14초에서 4.3초가 되었다.
- `kernel.load_bundle`이 v1·v2·gzip 인증서를 펼친 v1 번들로 읽는다. Lean 내보내기와 의존 그래프가 이를 쓴다. 신뢰 기반에 `zlib`(gzip 해제)이 더해졌다.

### Rust 독립 재검증기 (M15c)

- `rust/axw-check`: 명세만 보고 작성한 L0–L5 인증서 검사기 (Python을 호출하지 않음). v1·v2·gzip을 읽고, 공리 정책을 명령행으로 받아 JSON으로 판정을 보고한다. Python 패키지의 의존성은 바뀌지 않는다 ([docs/rust-verifier.md](docs/rust-verifier.md)).
- `tools/rust_differential.py`와 pytest 옵션 `--rust-verifier`: Python과 Rust의 판정·의존 공리를 전체 인증서, 건전성 테스트 입력, seed로 재현하는 변이 입력에서 대조한다. 51개 Theory의 입력 153개와 퍼징 1,000건(seed 1503)에서 불일치 0건이다.
- CI에 Rust 검사(Ubuntu, Windows: fmt, clippy, test, 대조, 퍼징)를 더하였다.

### 커널 메타 이론의 Lean 4 형식화 (M15d)

- `formal/axiomcore` (Lean 4.36.0, 외부 패키지 없음): L0–L2 규칙 18개의 표준 모형 건전성(스키마 인스턴스화, 빈 종 포함), de Bruijn 이동·대입의 타입·의미 보존, 유전 대입의 종료와 타입·β-정규형·의미 보존 ([docs/kernel-metatheory.md](docs/kernel-metatheory.md)).
- `tools/check_metatheory.py`: 빌드, 주요 정리의 공리 감사(`propext`, `Quot.sound`만), 미완성 증명·틀린 증명·추가 공리의 거부 시험. CI 작업을 더하였다.
- 이 증명은 명세의 모형에 대한 것이며 Python·Rust 실행 코드의 정확성 증명이 아니다. L4–L5 전체의 건전성과 보존성은 후속 과제이다.

## 0.10.0 - 2026-12-03

M14 귀납적 자료형과 다형성 (단편 L5).

### 논리와 커널 (M14a, M14b)

- 단편 `L5` ([logic-spec §20](docs/logic-spec.md#20-단편-l5-귀납적-자료형과-다형성-m14a), [kernel-spec §21](docs/kernel-spec.md#21-단편-l5-귀납적-자료형과-다형성)): 유한 분기 귀납적 자료형과 rank-1 다형성. 커널이 자료형 선언을 검사하고 생성자의 단사·다름(I1, I2), 귀납(I3), 재귀자의 정의 등식(I4)과 `arith.Nat`의 재귀자(N)를 계산한다. 타입 매개변수를 가진 명시 정의도 받는다.
- 새 표준 공리 `hol.choice.unique_choice`(유일 선택)를 외연 정책에 더하였다. 재귀자 법칙은 이 공리에 의존하고, 생성자 법칙과 귀납은 의존하지 않는다. 재귀자의 결과 타입은 `Real` 같은 타입 정의일 수 있다.
- 조건 E1–E9 (유한 분기·균일 매개변수, 산술과 외연 공리의 요구, 다형 사용자 공리 금지, 자료형 위의 `const` 금지 등). 기존 42개 Theory의 해시와 단편은 바뀌지 않는다. L5 인증서의 Lean 4 내보내기와 교차 검증.

### DSL과 기본 자료형 (M14c)

- `thy.inductive`(`DataType`, `TypeApp`, `PolyConst`, 타입 인자 추론), 다형 `thy.define`, 구조적 재귀 `thy.define_ind`, 자료형에 대한 `ctx.induction`과 `ctx.cases` ([language-spec §25](docs/language-spec.md#25-단편-l5-dsl과-기본-자료형-m14c)).
- 표준 Theory `hol.choice`와 `axiomweave.lib.data`: `data.option`(8), `data.sum`(8), `data.prod`(7), `data.list`(27).
- 의존 그래프, LaTeX 출력, Z3 반례 탐색(자료형 목표는 `unknown`)이 L5를 다룬다.

### 유한합, 유한 집합, 라그랑주 정리 (M14d)

- `data.bigop`(리스트 위의 일반 유한합·곱, 10), `data.finset`(유한 집합과 기수, 비둘기집 원리, 16), `alg.finite`(좌잉여류와 라그랑주 정리, 10) ([language-spec §26](docs/language-spec.md#26-유한합-유한-집합-라그랑주-정리-m14d)).
- 예제 [examples/data/partial_sum.py](examples/data/partial_sum.py): `arith.Nat`의 재귀로 정의한 실수값 부분합과 그 선형성 (M16 급수의 전제).

## 0.9.0 - 2026-12-03

M13 대수 구조와 점검 보고([docs/evaluation.md](docs/evaluation.md))의 수정 1–7단계.

### 대수 구조 (M13)

- 새 라이브러리 `axiomweave.lib.algebra` ([language-spec §24](docs/language-spec.md#24-대수-구조-라이브러리-m13)): 연산을 명시적 인자로 받는 구조 술어(`is_monoid`, `is_group`, `is_comm_ring`, `is_field`, `is_ordered_field` 등, 커널 밖의 약어)와 구조 묶음(`Group.over(A)`, `CommRing(Int, add, mul, zero, one, neg)`, `S.forall`, `S.use`, `S.part`). 커널은 바뀌지 않는다.
- Theory `alg.group`(모노이드·군·거듭제곱·부분군·준동형·핵과 상, 28개), `alg.ring`(가환 반환·가환환·이데알·환 준동형, 40개), `alg.field`(체·순서환·순서체, 29개), `alg.instances`(`Nat` 가환 반환, `Int` 순서환, `Rat`·`Real` 순서체, 함수 합성의 모노이드, 9개). 수 체계 Theory와 그 인증서는 바뀌지 않는다.
- `ctx.ring(using=h)`, `ctx.ring_eq(t, u, using=h)`: 구조 가정이나 인스턴스 정리에서 연산을 읽어 일반 가환 (반)환의 항등식을 증명한다. 정규화기의 `Algebra`가 법칙을 사실로 받는 `lemmas`를 갖는다.
- 예제 [examples/algebra/structures.py](examples/algebra/structures.py): 가환환의 제곱 공식, 모든 원소가 자기 역원인 군의 가환성, 일반 정리의 `Int`·`Real` 인스턴스. 인증서 전체의 Lean 교차 검증이 통과한다.
- 미룬 것: 유한성이 필요한 정리(라그랑주 정리 등, M14), 거듭제곱 함수의 존재(M14의 재귀자), 전단사 함수의 군(역함수에 유일 선택 필요).

### CI와 문서 정합성 (점검 보고 7단계)

- CI에 선택 의존성(SymPy, Z3, Jupyter) 없는 환경의 테스트(`minimal`)와, 빌드한 wheel을 프로젝트 밖에서 설치해 `axw check`를 돌리는 검증(`wheel`)을 더하였다.
- `ruff`는 `docs/tutorial/`의 노트북을 검사하지 않는다 (학습용 셀; `examples/notebooks/tour.ipynb`는 계속 검사). CI의 린트·포맷 단계가 다시 통과한다.
- 문서: README(구현 범위에 `num.real`·`num.analysis`·`linarith`·수식 표시, 다음 단계, 수 체계 예제의 `--policy extensional`, 개발 의존성의 Jupyter, 저장소 구조), tooling-spec(Jupyter 의존성, `axw graph --policy`, 그래프 노드 모양), specification.md(문서 상태, L5를 로드맵 M14와 맞춤, 의존 타입은 장기 연구), tutorial.md(노트북 튜토리얼 안내).

### LaTeX 표시 보완 (점검 보고 6단계)

- 고친 결함: `x - (-y)`가 $x - -y$로, 위첨자 위의 위첨자가 $x^{-1}^{-1}$처럼 LaTeX 오류로, `Rat(1, 2) + Rat(1, 3)`이 $\frac{5}{6}$으로, 이중 부정이 $\neg (\neg P)$로, `P → (Q ↔ R)`이 괄호 없이 표기되던 문제 ([tooling-spec §5.4](docs/tooling-spec.md#54-latex-표기-규칙)). `↔`은 `→`보다 느슨한 우선순위를 갖고, 위첨자·끝 `!`의 틀은 원자가 아닌 단계로 다룬다.
- `notation.typeset`이 `#0`이나 인자 수를 넘는 자리 표시를 등록할 때 거부한다.

### 도구·언어 서버·명령행 견고성 (점검 보고 5단계)

- 고친 결함: Windows의 VS Code가 보내는 `file:///d%3A/...` URI를 언어 서버가 파일로 읽지 못하던 문제. `file:` 이외의 스킴은 무시하고 UNC 경로를 처리한다. `axw lsp --policy extensional`로 외연 정책 파일도 검사한다 ([tooling-spec §4](docs/tooling-spec.md#4-언어-서버-lsp)).
- 언어 서버가 잘못된 헤더·JSON이나 처리 중 예외로 끝나지 않고 오류로 답한다. `shutdown` 뒤의 요청은 거부하고, 다른 파일에 선언된 정리의 진단은 1행에 둔다.
- `axw check --json`이 사용자 코드의 출력(`print(ctx)` 등)을 표준 오류로 보내 JSON만 표준 출력에 쓴다. 두 이름에 묶인 Theory는 한 번만 검사한다. 명령이 끝나면 `sys.path`를 되돌리고, `axw prove`는 바꾼 증명 함수를 되돌린다. 가져오기의 닫힘은 공유된 Theory를 한 번만 방문한다 (깊이 20의 다이아몬드에서 수백만 항목이던 문제). `axw export-lean --check`의 `lean` 실행에 시간 한도(600초)와 실행 오류 처리를 더하였다. `axw` 스크립트는 심링크를 따라간다.
- Lean 내보내기: 생성하는 이름을 `«var:d»`, `«hyp:h»`, `«rec:ih»`로 바꾸어 사용자의 이름과 겹치지 않게 하고, 코어 상수에 `_root_.`을 붙여 같은 이름의 선언에 가려지지 않게 하였다 ([interop-spec §3.3](docs/interop-spec.md#33-이름)). 출력 텍스트가 바뀐다.
- Jupyter: 미증명만 있는 검사 보고서의 머리를 `REJECTED`가 아니라 `UNPROVEN`으로 표시한다.

### L4/L4T 이론의 자동화와 그래프 (점검 보고 4단계)

- 고친 결함: `hol`이나 `num.analysis`를 가져온 이론에서 `ctx.ring()`(λ항·명제 항), `ctx.prove()`(정리의 모양 비교), `ctx.search()`(명제로 쓴 항)가 예외로 끝나던 문제. 이런 항은 α-동치 키를 가진 원자로 다룬다. 검색은 함수 타입 안의 종 매개변수도 맞춘다.
- 고친 결함: 지식 그래프가 정의·타입 정의·명세가 있는 인증서에서 `--format dot`으로 `KeyError`를 내던 문제와, 그 선언들을 쓰거나 언급하는 간선을 만들지 않던 문제 ([tooling-spec §2.3](docs/tooling-spec.md#23-노드와-간선)). 간선의 중복 확인은 집합으로 한다.
- `ctx.congr`, `ctx.subst`가 Prop 종 변수(`Var("x", Prop)`)를 문맥 변수로 받는다. `ctx.thm`의 종 인자 추론과 검사가 함수 타입 안의 종 매개변수도 본다.

### 반례 탐색과 자동 증명의 오판·크래시 (점검 보고 3단계)

- 고친 결함: 반례 탐색이 같은 이름의 `Rat`·`Real` 변수를 하나의 Z3 변수로 합쳐 거짓 목표에 `none`을 내던 문제, 모델에서 빠진 종 때문에 표시 중 예외로 끝나던 문제, 정의 상수를 해석되지 않은 함수로 다루어 참인 정리에 가짜 반례를 내던 문제(이제 `unknown`) ([interop-spec §4](docs/interop-spec.md#4-smt-반례-탐색)).
- 고친 결함: `ctx.spec`이 다형 정리에 상수나 복합 항을 받지 못하던 문제, `ctx.prove()`가 연언 가정에서 꺼낸 한계로 구간 분할을 할 때 `StopIteration`으로 끝나던 문제, 여러 변수의 인스턴스를 차례로 치환해 `(a, b) := (b, a)`가 `(a, a)`가 되던 문제(새 `Prop.subst_vars`는 동시 치환), 보조 정리 변수가 묶인 변수를 포함한 항에 맞추어지던 문제, 반례 탐색이 `prove`의 시간 한도를 무시하던 문제.
- `ctx.prove()`가 증명을 찾지 못하면(계획 없음, 시간 한도, 반례) `TacticError`의 하위 클래스 `ProofNotFound`를 낸다. `axw prove`는 반례가 있는 정리를 `REJECTED`가 아니라 `UNPROVEN`으로 보고한다 ([ai-spec §7](docs/ai-spec.md#7-증명-탐색-루프)).
- 고친 결함: 수 계산이 `∃k. k + k = 2`를 `k ≤ 2`로 읽던 문제, 열린 항의 값을 계산하다 한도 오류를 먼저 내던 문제, 명제 증명 탐색의 인스턴스 조합에 상한(4096)을 둔다.

### 식과 증명 상태의 무결성 (점검 보고 2단계)

- 고친 결함: 치환과 추상화가 이름 충돌로 실패하거나 변수를 포획하던 문제. 치환 결과에서 한 이름이 두 종으로 쓰이게 되면 묶인 변수의 이름을 바꾸어 다시 치환하고, `abstract`는 같은 이름의 묶인 변수를 먼저 바꾼다 ([language-spec §12.3](docs/language-spec.md#123-변수-항-양화사)). 충돌이 없는 치환의 결과는 바뀌지 않는다. `ring`, `linarith`, 선형 정규화기, 수 계산, 타입 정의 법칙의 보조 변수도 묶인 이름까지 피한다.
- 고친 결함: 실패한 `ctx.linarith()`가 목표를 `⊥`로 바꾼 채 남기던 문제와, `ctx.focus()` 블록 안의 예외나 닫히지 않은 목표가 목표 스택을 망가뜨리던 문제. 두 경우 모두 증명 상태를 호출 전으로 되돌린다 (language-spec §6.5).
- 고친 결함: `cases`, `obtain`, `funext`가 이름 오류로 실패하면서 이름을 소비하거나 목표를 바꾸던 문제, 선형 정규화기의 반사 등식 합동이 잘못된 사실을 돌려주던 문제.

### 검증 결과와 대조의 정확성 (점검 보고 1단계)

- 고친 결함: 커널이 정리 아닌 선언(상수, 정의, 타입 정의, 명세 등)을 거부해도 `Theory.check()`가 `ok=True`를 내고 그 선언을 인증서로 내보내던 문제. 거부는 새 필드 `CheckReport.rejected`(`DeclarationIssue`)에 보고하고 `export()`에서 뺀다. 번들 전체가 거부되면 정리가 없어도 실패로 보고한다 ([language-spec §5.6](docs/language-spec.md#56-검증)). `axw check`, `--json`(`rejected`), `axw axioms`, Jupyter 표, 언어 서버가 이를 보인다.
- 고친 결함: 종 없이 인자 없는 상수만 쓰는 Theory를 L0으로 판별해 커널이 거부하던 문제. 상수가 있으면 L1이다.
- 고친 결함: `ctx.thm(타입 정의)`가 존재하지 않는 공리 참조를 만들던 문제. `T.pred_law`, `T.inj_law`를 안내하는 `TacticError`를 낸다.
- 고친 결함: Lean 교차 검증(`axw export-lean --check`)이 커널이 쓰지 않았다고 한 사용자 공리에 대한 Lean 의존을 놓치던 문제, 정책이 표준 이름을 다른 해시에 대응시켜도 표준 Lean 증명을 쓰던 문제.

## 0.8.0 - 2026-12-02

### 튜토리얼 노트북

- `docs/tutorial/01`–`17`: 명제 논리부터 일차·고차 논리, 수 체계, 해석학, 표기와 산술 자동화, 증명 탐색, 인증서와 그래프, 외부 도구(SymPy, Z3, Lean 4), 명령행까지 차례로 설명하는 노트북 17개.
- `docs/tutorial/algebra`, `analysis`, `geometry`: 주제별 예제 노트북 23개. 튜토리얼과 `examples/notebooks/tour.ipynb`는 증명 과정을 수식으로 보인다.

### 증명 과정의 수식 표시 (Jupyter)

- 명제와 항의 LaTeX 표기 ([tooling-spec §5](docs/tooling-spec.md#5-증명-과정의-수식-표시)): `axiomweave.display.latex`, `formula`, `Prop`·`Term`의 `_repr_latex_`. 수 체계의 비교·연산·리터럴과 라이브러리 약어를 접어서 보인다 (예: 실수의 `x < y`는 펼친 정의 대신 $x < y$).
- 표시 등록 `notation.typeset(target, template, args=())`: 종, 상수, 약어의 LaTeX 틀. 산술·수 체계·해석학 라이브러리가 $\mathbb{N}$, $a \mid b$, $a \equiv b \pmod{n}$, $n!$, $x^{-1}$, $\sqrt{x}$, $\lvert x \rvert$, $\lim_{n \to \infty} a(n) = L$ 등을 등록한다.
- 증명 과정 기록 `Theory.check(trace=True)`, `TheoremResult.trace`, `CheckReport.trace(정리)`: 전술마다 새 목표를 블록 수식으로 보이고, 단계가 쓴 사실(`spec`, `congr`, `trans` 등)을 만든 순서대로 그 단계 아래에 나열한다. 검사 결과와 인증서는 바뀌지 않는다.
- 튜토리얼 `docs/tutorial/algebra/field-cancellation.ipynb`에 증명 과정 표시를 적용하였다.

### 수 체계의 반례 탐색과 측정 (M12f 3단계)

- Z3 반례 탐색이 `Int`·`Rat`·`Real`의 목표를 정수·실수 산술로 번역한다 ([interop-spec §4.7](docs/interop-spec.md#47-수-체계의-번역-m12f)): 비교, 등식, `+ − ·`, 리터럴, `inv`(1/0 = 0), `abs`. `Rat`은 양화사 없는 명제와 유리수 모델만 인정한다. 양화사가 없으면 모델을 Python 분수로 재검산한다.
- `ctx.prove`의 조기 반박(ai-spec §8.4)을 번역 가능한 수 체계 목표와 외연 공리 환경으로 넓혔다.
- SymPy와 Z3가 없는 환경에서 수 체계 라이브러리·수동 증명·`ring`·`linarith`·`prove`가 동작함을 테스트로 확인하였다. 기존 자동 증명 문제의 결과를 M12f 이전과 비교 측정하였다 ([language-spec §23.5](docs/language-spec.md#23-수-표기와-자동화-m12f)).
- M12(수 체계와 해석학)를 완료로 표시하였다.

### 선형 산술 `linarith` (M12f 2단계)

- `ctx.linarith(using=())` ([language-spec §23.4](docs/language-spec.md#23-수-표기와-자동화-m12f)): `Int`·`Rat`·`Real`의 양화사 없는 목표 $a < b$, $a \le b$, $a = b$, $\bot$을 가정의 비교·등식에서 선형으로 증명한다. 자체 정확 푸리에–모츠킨 소거로 파르카스 계수를 찾고 각 수 체계의 순서 법칙으로 재구성하며, 외부 도구를 쓰지 않는다. 변수끼리의 곱은 원자이다.
- 이진 계수 선형 정규화기 `axiomweave.language.linform`: 마지막 항등식을 계수의 자릿수에 비례하는 크기로 증명한다. 항등식 32개를 정리 `lin_<이름>`으로 `num.int`, `num.rat`, `num.analysis`에 선언하였다.
- `num.int`에 `le_of_lt`, `lt_or_le`, `sub_pos`, `sub_nonneg`, `add_pos`, `add_pos_of_nonneg`, `add_nonneg`, `num.rat`에 `sub_nonneg`, `add_nonneg`을 더하였다 (`classical.em` 없음). 정수·유리수 표기의 Python 정수는 이진 숫자가 되었다.
- 예제 `examples/numbers/notation.py`에 `linarith` 정리 셋을 더하였다.

### 수 표기와 `ring` (M12f 1단계)

- 수 표기 ([language-spec §23](docs/language-spec.md#23-수-표기와-자동화-m12f)): `Nat`·`Int`·`Rat`·`Real`의 항에 `+`, `-`, `*`, `**`, `<`, `<=`, `>`, `>=`. 수 체계가 `axiomweave.language.notation`에 연산을 등록하며, Python 정수는 그 정렬의 리터럴이 된다(`Real(3)` 추가). 커널과 인증서는 바뀌지 않는다.
- `ctx.ring()`·`ctx.ring_eq`가 `Int`·`Rat`·`Real`의 환 항등식을 각 수 체계의 법칙으로 증명한다. SymPy는 있으면 사전 판정만 하며, 잘못된 판정은 재구성 실패로 거부된다.
- 수 체계 라이브러리가 SymPy 없이 검증된다: `num.int`, `num.rat`의 Nat 항등식을 `prove_equal`로 증명한다 (인증서는 같다).
- `num.analysis.sq_nonneg`, 예제 `examples/numbers/notation.py`로 README §4.2–4.3을 실제 API로 고쳤다.

### 기초 해석학 3단계 (M12e)

- `num.analysis` ([language-spec §22](docs/language-spec.md#22-기초-해석학-라이브러리-m12e)): 연속성 `continuous_at`, 구간 안으로 제한한 `continuous_on`, 근방 `near`(모두 약어). 상수·항등·절댓값 함수의 연속, 합·부호·차·곱·역수·몫·합성의 연속, `tends_comp`, `continuous_on_of_at`, 곱과 역수의 균등 추정(`mul_close`, `inv_close`), 역삼각 부등식.
- 닫힌 구간의 중간값 정리 `intermediate_value`: 점은 $\{x \in [a, b] \mid f\,x \le v\}$의 최소 상계이며 선택을 쓰지 않는다.
- 예제: 제곱 함수의 연속성, 중간값 정리로 얻은 $c^2 = 2$인 $c \in [0, 2]$.

### 기초 해석학 2단계 (M12e)

- `num.analysis` ([language-spec §22](docs/language-spec.md#22-기초-해석학-라이브러리-m12e)): 코시 수열 `cauchy`(약어), 수렴하는 수열은 코시(`tends_cauchy`), 코시 수열은 수렴(`cauchy_tends`), 둘의 동치 `cauchy_iff_tends`. 극한은 결국 하계인 실수들의 최소 상계이며 `lub_exists`에서 선택 없이 얻는다.
- 예제에 코시 수열의 합과 코시 수열의 극한을 더하였다.

### 기초 해석학 1단계 (M12e)

- 라이브러리 `num.analysis` ([language-spec §22](docs/language-spec.md#22-기초-해석학-라이브러리-m12e)): 절댓값 `abs`(상수 명세 $|x| = x^+ + x^-$)와 삼각 부등식·곱셈성, 수열의 수렴 `tends`와 `eventually`(커널 밖의 약어), 극한의 유일성, 상수·합·부호·차·곱·역수·몫의 극한 법칙(역수와 몫은 분모의 극한이 0이 아닐 때). 실수의 순서 보조 정리(`lt_trans`, `lt_or_le`, `add_lt_add`, `mul_lt_mul`, `inv_pos`, `scale_exists` 등)를 함께 둔다.
- `classical.em`은 부호에 따른 경우 나눔과 체 법칙을 쓰는 정리에 나타나며, Lean 교차 검증의 `Classical.choice`와 정확히 일치한다. 선택 원리는 쓰지 않는다. 새 공리는 없다.
- 예제 `examples/numbers/analysis.py`: 제곱·평균·상대 변화의 극한, 상수 수열의 극한.

### 데데킨트 실수 2단계 (M12d)

- `num.real` ([language-spec §21](docs/language-spec.md#21-실수-라이브러리-m12d)): 양의 부분의 곱 `pmul`(절단)과 그 반환 법칙, 분해 $x = x^+ - x^-$(`decompose`), 이 둘에서 정의한 곱셈 `mul`과 `mul_rep`, 가환환 법칙과 실수의 `ring_eq`·`linear`, 역수 `inv`(`inv(0) = 0`, `mul_inv`), 순서체 법칙 `mul_pos`·`mul_nonneg`, `of_rat_mul`, 제곱근 `sqrt`의 존재(`sqrt_mul_self`)와 유일성(`sqrt_unique`).
- `classical.em`은 1단계의 네 정리와 이를 쓰는 덧셈군·체 법칙, 분해, 역수, 제곱근에 나타난다. `pmul`의 법칙과 완비성에는 없다. Lean 교차 검증에서는 명세 상수 `pinv`의 법칙만 쓰는 세 정리에 `Classical.choice`가 없다 (명세 상수는 Lean에서 매개변수이다).
- `num.rat`에 곱과 역수의 순서 보조 정리와 ε 추정(`mul_pos`, `inv_pos`, `mul_lt_mul`, `sq_lt`, `mul_approx`, `sq_open`, `inv_approx`, `sq_approx` 등)을 더하였다. 합성 항을 새 변수로 감추어 증명을 작게 유지한다. `num.real` 인증서는 가져온 Theory를 포함해 약 18 MB이다.
- 예제 `examples/numbers/reals.py`에 √2, 유리수 곱, 역수, 환 항등식을 더하였다.

### 데데킨트 실수 1단계 (M12d)

- 라이브러리 `num.real` ([language-spec §21](docs/language-spec.md#21-실수-라이브러리-m12d)): 유리수의 데데킨트 하절단 위의 `typedef` `Real`, T4와 상수 명세로 정의한 `of_rat`, `add`, `neg`. 순서(`le`, `lt` 축약)와 전순서성, 덧셈의 가환군 법칙, 유리수 매장의 순서·덧셈 보존과 단사성, 조밀성, 아르키메데스 성질, 최소 상계의 존재 `lub_exists`.
- `classical.em`은 `le_total`, `lt_iff_le_ne`, `approx`, `add_neg`에서만 쓰이며 공리 의존에 나타난다. 선택 원리는 쓰지 않는다 (Lean 교차 검증에서는 `Classical.em`을 통해서만 `Classical.choice`가 보인다).
- `num.rat`에 순서 보조 정리(추이, 비교, 중점, 반, 양수 곱, 아르키메데스 성질 등)와 `linear`를 더하였다.
- 예제 `examples/numbers/reals.py`.

### 정수와 유리수 (M12c)

- 라이브러리 `axiomweave.lib.numbers` ([language-spec §20](docs/language-spec.md#20-정수와-유리수-라이브러리-m12c)): 정수 `num.int`(자연수 쌍의 동치류)와 유리수 `num.rat`(분모가 양수인 정수 분수의 동치류). 새 공리 없이 `typedef`, T4, 상수 명세로 구성하며, 공리 의존은 `arith`의 공리와 `hol.funext`, `hol.propext`뿐이다.
- 순서환·순서체 법칙, 매장 `Nat → Int → Rat`의 단사성과 연산·순서 보존, `classical.em` 없는 등식·순서의 결정 가능성(`eq_dec`, `le_dec`, `lt_dec`). 역수는 `inv(0) = 0`인 전체 함수, 나눗셈은 `div(x, y) = x · inv(y)`.
- 리터럴 `Int(3)`, `Int(-2)`, `Rat(1, 2)` (분모 0은 거부). `TypeDef`는 `T.literal`이 있으면 `T(…)`로 리터럴을 만든다.
- 항등식 증명 `num.int.ring_eq`, `num.rat.ring_eq`. `language.ring`의 정규화기가 `Algebra`를 받아 Nat 밖의 가환 반환에도 쓰인다 (Nat의 동작과 증명은 그대로).
- 예제 `examples/numbers/rationals.py`: 부호, 같은 분수, 약분, 0과 역수, 나눗셈, 순서, 결정 가능성.
- 증명 크기 축소(M12d 준비): 분모가 같은 분수의 분자 비교, `ring_eq`의 지연 분해, 음수 없는 `linear`. `num.rat` 인증서 약 19 MB → 5.1 MB.
- **바뀐 동작:** `thy.export`가 들여쓴 JSON 대신 압축 JSON을 쓴다. 해시와 검증 결과는 같고 파일이 작아진다 (`num.rat` 기반 인증서는 들여쓰면 64 MiB 한도를 넘는다).

### 타입 정의와 상수 명세 (M12b)

- 커널 단편 `L4T` ([kernel-spec §20](docs/kernel-spec.md#20-단편-l4t-타입-정의와-상수-명세)): 선언 `typedef`(종과 `rep`)와 `spec`(닫힌 존재 정리에서 상수), 참조 노드 `typedef_pred`(T1), `typedef_inj`(T2), `typedef_lift`(T4), `spec`. 법칙은 커널이 계산하며 `hol.funext`, `hol.propext`에 의존한다. 조건 D8(다형 공리는 표준 `hol.funext`뿐), D9(`typedef` 종의 `const` 금지), D10(확장 기호에 의존하는 원시 재귀 금지), D11(T4는 앞선 종에서만, 종 매개변수 없이)을 검사한다. L0–L4 인증서와 선언 해시, 공리 정책은 그대로이다.
- DSL ([language-spec §19](docs/language-spec.md#19-단편-l4t-dsl)): `thy.typedef(name, over, pred)`, `T.rep(t)`, `T.pred_law`, `T.inj_law`, `ctx.lift(T, F)`, `thy.specify(name, theorem)`. `typedef`나 `spec`이 있으면 인증서의 단편은 `L4T`이다.
- Lean 내보내기 ([interop-spec §3.11](docs/interop-spec.md#311-타입-정의와-상수-명세-l4t)): `typedef`는 `Subtype`, 명세 상수와 법칙은 뒤 선언의 매개변수로 옮긴다. `Classical.choice`를 쓰지 않는다.
- Z3 반례 탐색은 `typedef` 종이나 명세 상수를 담은 목표에서 `unknown`이다.
- 예제 `examples/logic/type_definitions.py`: 정수 동치류 위의 `Int`, T4와 상수 명세로 정의한 덧셈, `Int` 위의 `EvenInt`.
- 고친 결함 (0.7.0): `axw graph`가 함수 타입의 바인더가 있는 L4 인증서(예: `hol.set`)에서 `TypeError`로 끝나던 문제. 타입 안의 종 이름을 언급으로 기록한다.

### 문서

- M12a 완료: 결정 D1–D7과 개정한 D8–D11을 승인하고, 단편 L4T의 명세([logic-spec §19](docs/logic-spec.md#19-단편-l4t-타입-정의와-상수-명세-m12a), [kernel-spec §20](docs/kernel-spec.md#20-단편-l4t-타입-정의와-상수-명세), [language-spec §19](docs/language-spec.md#19-단편-l4t-dsl))를 확정하였다. 구현은 M12b에서 한다.
- M12a 두 번째 검토 반영: 확장 기호와 기초 환경의 정의, D10을 본문과 명시 정의를 거친 간접 의존까지 넓힘, D11에서 종 매개변수를 금지하고 타입 안쪽까지 검사(다형 정리를 통한 우회 차단), 제거 단계마다 조건이 유지되는 이유, §19.3의 T4 문구를 D11과 일치시킴, M12b 필수 테스트 목록.
- M12a 외부 검토 반영: 보존성 정리의 범위(추가 공리와 임의 상수 제외), 뒤에서부터의 제거 절차, 조건 D9(`typedef` 종의 `const` 금지)·D10(`typedef` 종의 원시 재귀 금지)·D11(T4는 앞선 종에서만), D8의 적용 방법(해시 식별, 정책으로 우회 불가, L4T 번들에만), `typedef → spec → typedef` 예제.
- M12a 확인 과제: L4와 Lambek–Scott 체계를 대조하여(토포스에서는 유일 선택이 성립) `typedef`의 보존성 근거를 상대화 번역으로 바꾸고, 조건 D8을 제안하였다. Lean 실험에 `Quotient`·`Subtype` 정수 표현의 덧셈 보존 전단사(선택 없음)를 더하였다. L2D 원시 재귀 정의의 근거 범위 문제를 알려진 과제로 기록하였다.
- M12a 명세 초안: [logic-spec §19](docs/logic-spec.md#19-단편-l4t-타입-정의와-상수-명세-m12a)(단편 L4T, 타입 정의와 상수 명세, 보존성 근거, 결정 D1–D7), [kernel-spec §20](docs/kernel-spec.md#20-단편-l4t-타입-정의와-상수-명세), [language-spec §19](docs/language-spec.md#19-단편-l4t-dsl). 실험 `experiments/m12a`: 정수 동치류의 합(선택·외연성 없음)과 Lean의 `Subtype`·`Quotient` 대응의 공리 확인.
- 로드맵의 M12(수 체계와 해석학)를 선행 과제 M12a와 단계 M12b–M12f로 구체화하고, 함수 도입 원리·`typedef`의 `abs`·곱 타입·Lean 검증 한계에 관한 검토 의견을 더하였다.

## 0.7.0 - 2026-11-30

### 고차 논리 (M11)

- 커널 단편 `L4` ([kernel-spec §19](docs/kernel-spec.md#19-단편-l4-고차-논리)): 타입 `"prop"`과 `["fun", a, b]`, 항 `lam`·`call`, 모든 단순 타입에 대한 양화와 등식. 새 추론 규칙은 없고, 인스턴스화가 만드는 β-redex는 커널이 유전 대입으로 줄인다. 정규화에는 항 깊이·β-축약 횟수·중첩 한계가 있다. L0–L2D 인증서와 선언 해시는 그대로이다.
- 외연 정책 `EXTENSIONAL_AXIOMS` = `STANDARD_AXIOMS` + `hol.funext`, `hol.propext`. `STANDARD_AXIOMS`는 바뀌지 않는다. `axw check|axioms|prove|verify|export-lean|graph --policy extensional`.
- DSL ([language-spec §18](docs/language-spec.md#18-단편-l4-dsl-고차-논리)): `Fun`, `Lam`, 모든 타입의 `Var`(타입이 `Prop`이면 `Prop`), 함수 타입 항의 호출과 즉시 β-축약, 명제의 등식. 전술 `ctx.funext()`, `ctx.propext()`, `ctx.apply`의 고차 패턴 맞추기. `sorts=`에 모든 타입.
- 라이브러리 `axiomweave.lib.hol`: `hol`, `hol.function`, `hol.set`, `hol.nat` (정리 29개). 고차 귀납 원리는 기존 귀납 공리 스키마에서 도출된다.
- Lean 내보내기: L4 구성과 `hol.*`의 증명, 정리마다 `#print axioms`, `--check`가 Lean의 공리와 커널의 의존 공리를 대조한다.
- Z3 반례 탐색은 고차 목표에서 `unknown`이고, `ctx.prove()`는 고차 목표에서 반례 탐색을 하지 않는다.
- 예제 `examples/logic/higher_order.py`.
- 바뀐 동작: L0–L2D 번들의 항 자리에 있는 `lam`·`call`과 함수 타입은 `E_FORMAT`·`E_NAME` 대신 `E_FRAGMENT`로 보고한다. `Eq(P, Q)`(명제의 등식)는 오류가 아니라 L4 명제이다. `SortParam("prop")`은 허용하지 않는다.

### 문서

- 로드맵에 M12–M15(수 체계와 해석학, 대수 구조, 귀납적 자료형과 다형성, 신뢰 기반 강화)의 구현 계획과 결정 사항을 정리하였다.
- 로드맵을 README §11에서 [docs/roadmap.md](docs/roadmap.md)로 분리하였다. 고차 논리(L4)를 장기 과제에서 다음 단계 M11로 앞당기고, AI 증명 탐색 모델(이전 M11)을 장기 과제로 미루었다.
- M11 고차 논리(L4)의 명세 초안: [logic-spec §18](docs/logic-spec.md#18-단편-l4-고차-논리), [kernel-spec §19](docs/kernel-spec.md#19-단편-l4-고차-논리), [language-spec §18](docs/language-spec.md#18-단편-l4-dsl-고차-논리). β-정규형과 커널의 유전 대입, 외연성 공리와 외연 정책, 비술어적 양화, 선택 원리 제외를 정한다. 구현은 명세 승인 뒤에 한다.
- kernel-spec의 지원 단편 목록에 빠져 있던 `"L2D"`를 더하고, 정의 선언의 `result` 값 `"Prop"`을 실제 인코딩 `"prop"`으로 바로잡았다.

## 0.6.0 - 2026-11-30

### 자동화 (M10)

- `ctx.prove()`: 계획을 찾기 전에 Z3 반례 탐색으로 거짓 목표를 바로 버린다. 환경의 공리가 모두 표준이고 목표에 정의된 기호가 없을 때만 한다 ([ai-spec.md §8.4](docs/ai-spec.md#84-거짓-목표의-조기-반박)). `refute=False`로 끌 수 있다.
- `ctx.prove(timeout=…)`: 계획마다 확인하는 시간 한도. `ctx.prove(trace=list)`: 시험한 계획의 기록 ([§8.3](docs/ai-spec.md#83-시간-한도), [§8.5](docs/ai-spec.md#85-탐색-기록)).
- `axw bench --suite eval`: M9 라이브러리 정리 160개로 만든 평가 모음. 같은 Theory의 그 정리와 뒤의 정리는 보조 정리 후보에서 뺀다 ([§8.2](docs/ai-spec.md#82-두-모음)). `--timeout`(기본 60초), `--trace PATH`(JSON Lines).
- 결과: `dev` 모음 전체 실행 약 500초 → 200.6초 (provable 75문제 모두 해결, 경보 없음). `eval` 모음에서 `prove`는 17/160(10.6%).

## 0.5.0 - 2026-11-30

### 언어

- `thy.define_sum(name, args, body)`: 유한합 $s(\bar{x}, n) = \sum_{i<n} \mathrm{body}(\bar{x}, i)$을 `define_rec`으로 정의한다 ([language-spec.md §17.1](docs/language-spec.md#171-선언)).

### 라이브러리 (M9)

정리 140개에서 300개로 늘어 M9의 완료 기준을 채웠다. 새 Theory는 모두 표준 `arith` 공리만 쓰며, 다항식 등식은 SymPy 없이 `ring`의 정규화기로 닫는다.

- `arith.mod`: `pred`, 절단 뺄셈 `sub`, `sg`, 경우 함수 `ite`, `eqb`, `mod`, `div`, `dvdb`와 정리 45개 ($d \mid a \leftrightarrow a \bmod d = 0$, `div_mod_spec`, `mod_unique` 등) ([§14.11](docs/language-spec.md#1411-뺄셈-경우-함수-나머지)).
- `arith.gcd`: 유계 탐색으로 정의한 `gcd`가 `is_gcd`를 만족함(`gcd_spec`), 호제법 `gcd_rec`, `coprime`, 정리 24개 ([§14.12](docs/language-spec.md#1412-함수로서의-최대공약수)).
- `arith.congruence`: 합동 `cong(a, b, n)`과 덧셈·곱셈·거듭제곱과의 호환, 정리 18개 ([§14.13](docs/language-spec.md#1413-합동식)).
- `arith.sum`: `tri`, `odd_sum`, `square_sum`, `cube_sum`, `geom_sum`과 가우스·니코마코스 등 닫힌 꼴, 정리 16개 ([§14.14](docs/language-spec.md#1414-유한합)).
- `arith.number`: 자연수 꼴의 베주 항등식, 가우스 보조정리, `lcm`과 `lcm_dvd`, 정리 14개 ([§14.15](docs/language-spec.md#1415-베주-항등식-가우스-보조정리-최소공배수)).
- `arith.factor`: 소인수의 중복도 `val(p, n)`과 `val_unique`, 가법성 `val_mul`(산술의 기본 정리의 유일성), 정리 17개 ([§14.16](docs/language-spec.md#1416-소인수의-중복도)).
- `arith.fta`: 소수 판정 `primeb`(결정 가능성 `primeb_cases`), 소수 거듭제곱의 유계 곱 `fprod`, 산술의 기본 정리의 존재 `factorization`($n \ne 0 \to \prod_{i \le n} \mathrm{fac}(n, i) = n$)과 유일성 `eq_of_val_eq`, 정리 26개 ([§14.17](docs/language-spec.md#1417-산술의-기본-정리)).

## 0.4.0 - 2026-11-30

### 커널

- 단편 L2D: 정의 선언 `definition`과 참조 노드 `def`. 명시 정의 $f(\bar{x}) = t$와 마지막 `Nat` 인자에 대한 원시 재귀 정의를 받으며, 모양(순환 정의, 재귀 호출의 꼴)을 검사한다. 원시 재귀 정의는 표준 산술 공리 7개가 환경에 있어야 하고, 그 참조는 이 7개에 의존한다 ([logic-spec.md §17](docs/logic-spec.md#17-단편-l2d-정의), [kernel-spec.md §18](docs/kernel-spec.md#18-단편-l2d-정의)). 새 오류 코드 `E_DEFINITION`. 새 검사는 변이 시험으로 점검하였다.
- 호환성: L0–L2S 번들과 선언 해시는 바뀌지 않는다.

### 언어

- `thy.define(name, args, result, body)`, `thy.define_rec(name, args, result, zero, succ)`와 `Definition` 핸들. `ctx.thm(handle)`이 정의 명제를 준다 ([language-spec.md §17](docs/language-spec.md#17-단편-l2d-dsl-정의)).

### 라이브러리

- `arith.function`: 원시 재귀 정의 `fact`, `pow`와 정리 9개 — 정의 등식, `fact_ne_zero`, `dvd_fact`($1 \le m \le n \to m \mid n!$), 팩토리얼로 증명한 소수의 무한성 `exists_prime_gt_fact`, `pow_one`, `pow_add`. 표준 `arith` 공리만 사용 ([language-spec.md §14.10](docs/language-spec.md#1410-재귀로-정의한-함수)).
- 예제 `examples/arithmetic/functions.py` ($3! = 6$, $2^3 = 8$).

### 연계

- Lean 내보내기: 정의를 `noncomputable def`(원시 재귀는 `Nat.rec`)와 `rfl`로 증명한 정의 명제 `f._def`로 옮긴다. `examples/arithmetic/functions.py`의 인증서를 Lean 4.36.0으로 교차 검증하였다 ([interop-spec.md §3.5](docs/interop-spec.md#35-선언과-증명)).

### 전술

- 계산 전술 ([language-spec.md §14.9](docs/language-spec.md#149-계산-전술)): `ctx.eval_num(t)`(닫힌 항의 값 등식), `ctx.norm_num()`(닫힌 항의 $=$, $\ne$), `ctx.decide()`(닫힌 항의 등식, `le`·`lt`·`dvd`와 명제 연결사로 된 명제를 값으로 판정하여 증명하거나, 거짓인 가정을 반박), `ctx.interval_cases(h)`(`le(x, t)`·`lt(x, t)`에서 $x$의 값마다 목표를 나눔). 새 커널 규칙이나 공리 없이 표준 `arith` 공리로 도출을 만든다. 값은 32, 경우는 16까지이다.

### 자동화

- `ctx.prove()`: 맨 앞의 `decide` 계획, 전방 연쇄에서 닫힌 등식·부등식 전제를 `decide`로 풀기, 연쇄가 닫지 못하면 `le`/`lt` 사실로 `interval_cases`한 뒤 경우마다 `decide`(또는 `auto`) ([ai-spec.md §7.4](docs/ai-spec.md#74-계획-열거)).
- 벤치마크: `prime_two`를 풀어 `portfolio`가 provable 75문제를 모두 푼다. 전체 실행 743초 → 497초.

## 0.3.0 - 2026-11-30

### 커널

- 변경 없음. 0.2.0의 인증서와 선언 해시는 그대로 검증된다.

### 명령행

- `axw axioms FILE.py`: 검사한 뒤 정리마다 커널이 확인한 공리 의존과 Theory 전체의 합집합(`uses:`)을 출력한다 ([language-spec.md §8](docs/language-spec.md#8-인증서와-명령행)).
- `axw prove FILE.py`: 증명이 없는 정리마다 `ctx.prove()`를 증명으로 삼아 검사하고, 시도한 정리마다 `found`/`open`을 출력한다. 사용자 파일은 고치지 않는다.

### 라이브러리

- `arith.divisibility`: 나누어떨어짐 축약 표기 `dvd(m, n)` (∃k. m · k = n)와 정리 24개 — 곱셈 소거·`mul_eq_zero`, 곱셈과 순서, 나누어떨어짐의 법칙(추이·반대칭·합·`le_of_dvd`), 나눗셈 정리 `exists_div_mod`와 유일성 `div_mod_unique` ([language-spec.md §14.7](docs/language-spec.md#147-곱셈-나누어떨어짐-나눗셈)).
- `arith.prime`: 축약 표기 `is_gcd(g, a, b)`, `prime(p)`와 정리 18개 — 강한 귀납 스키마, 나누어떨어짐의 결정 가능성, 최대공약수의 유일성·존재(유클리드 호제법)·배율, 소인수의 존재, 유클리드 보조정리 `prime_dvd_mul`, 소수의 무한성 `exists_prime_gt`(팩토리얼 대신 공배수 사용) ([language-spec.md §14.8](docs/language-spec.md#148-강한-귀납-최대공약수-소수)).
- 두 Theory 모두 새 상수·공리나 배중률 없이 표준 `arith` 공리만 쓴다.
- 예제 `examples/arithmetic/divisibility.py`, `examples/arithmetic/prime.py`.

### 자동화

`ctx.prove()`의 계획과 보조 정리 선택을 넓혔다 ([ai-spec.md §7.3–7.4](docs/ai-spec.md#74-계획-열거)).

- 계획: 맨 앞의 증인 + `ring`(SymPy로 증인을 고르고, 후보에 0과 1 포함), 연언 목표의 분할, 귀납 뒤의 깊은 탐색(`auto` depth 6), 정리와 전제가 있는 가정을 규칙으로 3회까지 적용하는 전방 연쇄.
- 첫 선택: 치환형 등식(`add_comm` 등)을 제외하고, 목표에 ∃가 없으면 ∃를 담은 정리를 제외한다.
- 두 번째 선택: 목표의 항에 맞는 펼침 등식(`mul_succ` 등)과, 패턴·전제·결론 맞추기 점수로 순위를 매긴 정리. 최고 점수 정리가 하나이면 그것만의 좁힌 선택도 시험한다.

### 벤치마크

- 90문제 (provable 75 · unprovable 15). 나누어떨어짐 문제 7개와 소수·최대공약수 문제 10개를 더하였다.
- `portfolio`가 provable 74/75를 풀고 경보는 없다 (0.2.0의 미해결 `iterate_4`, `add_left_cancel`, `le_add_both` 포함). 미해결은 다단계 경우 분석이 필요한 `prime_two`이다 ([ai-spec.md §5](docs/ai-spec.md#5-벤치마크)).

### 개발

- GitHub Actions CI: Ubuntu와 Windows에서 `ruff`, `mypy`, `pytest`, 벤치마크 참조 증명 검증과 명제·일차 범주의 `auto` 실행.
- 시작 안내서 [docs/tutorial.md](docs/tutorial.md).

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
