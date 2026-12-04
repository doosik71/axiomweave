# 대수 구조·이항정리 라이브러리 명세 (`axiomweave.lib.algebra`)

> 대응 소스: `src/axiomweave/lib/algebra/`. 기본 대수 구조(`alg.group`, `alg.ring`,
> `alg.field`, `alg.instances`, `alg.finite`)의 초기 명세는
> [language-spec.md §24](../language-spec.md)을 따르며, 이 문서는 그 위에 확장된 대수
> 모듈의 설계와 검증 기준을 기록한다.

## 1. `alg.binomial` (`src/axiomweave/lib/algebra/binomial.py`, M18)

기존 `alg.ring`을 수정하지 않고 `data.fin_bigop`의 `bigop`·`range_list`와 결합하여
이항계수와 일반 이항정리를 형식화한다.

### 1.1. 정의

- `choose_row : Nat → (Nat → Nat)` / `choose(n, k)`: L5 `Nat` 재귀자로 정의한 파스칼 이항계수.
- `cpow[A](mul, one, x, n)`: 임의 연산 `mul`과 항등원 `one`에 대한 거듭제곱 $x^n$.
- `nsmul[A](add, zero, x, n)`: 임의 덧셈 `add`와 영원 `zero`에 대한 자연수 배수 $n \cdot x$.

### 1.2. 주요 정리 (17개)

- **이항계수:** `choose_zero_zero`, `choose_zero_succ`, `choose_succ_zero`,
  `choose_zero_right`, `choose_succ_succ`(파스칼 항등식), `choose_eq_zero_of_lt`,
  `choose_self`.
- **거듭제곱·배수·유한합 보조 정리:** `cpow_zero`, `cpow_succ`, `nsmul_zero`,
  `nsmul_succ`, `nsmul_one`, `nsmul_add`, `mul_nsmul`, `bigop_mul_left`, `sub_succ_of_lt`.
- **일반 이항정리 (`binomial_theorem`):** 임의의 가환 반환(`CommSemiring`) 위에서
  $$(x + y)^n = \sum_{k \in \mathrm{range}(n+1)} \binom{n}{k} \cdot x^k \cdot y^{n - k}$$
  를 증명한다. `Nat`, `Int`, `Rat`, `Real`, `Complex`가 모두 `CommSemiring` 인스턴스를
  가지므로 동일한 `bigop` + `range_list` API로 즉시 인스턴스화된다.

### 1.3. 구체 수 체계 예제 및 검증

- 실행 예제: [examples/algebra/binomial.py](../../examples/algebra/binomial.py) (`Nat`, `Int`, `Real` 세 수 체계에서 같은 API로 인스턴스화).
- 거부 사례: 파스칼 항등식 증명 변이 인증서 거부(`test_mutated_pascal_proof_rejected`),
  잘못된 이항계수 값 거부(`test_wrong_binomial_value_rejected`), `STANDARD_AXIOMS` 정책 거부.
- 검증:
  - `uv run axw check examples/algebra/binomial.py --policy extensional`
  - `uv run pytest tests/unit/test_m18_finitary.py -v`

## 2. `alg.quotient` (`src/axiomweave/lib/algebra/quotient.py`, M19)

커널 L4T의 `typedef`는 단형(monomorphic) 새 종을 선언하므로, 다형적 몫 정리 스키마는
추상 몫 술어 `is_quotient(R, proj)` 위에서 한 번에 형식화하고 구체적인 `L4T typedef`
몫(`numbers.quotient.Quotient`)으로 인스턴스화한다. 기존 `alg.group`, `alg.ring`은
수정하지 않는다.

### 2.1. 추상 몫과 보편 성질

- `is_quotient(R, proj) := surjective(proj) ∧ (∀x y : A. proj(x) = proj(y) ↔ R(x, y))`
- `respects(R, f) := ∀x y. R(x, y) → f(x) = f(y)`
- `respects2(R, op) := ∀x1 x2 y1 y2. R(x1, y1) → R(x2, y2) → R(op(x1, x2), op(y1, y2))`
- 주요 정리: `quotient_lift_exists`, `quotient_lift_unique`, `quotient_lift2_exists`,
  `quotient_lift2_unique` (`hol.choice.unique_choice` 사용).

### 2.2. 몫군과 제1동형정리

- `coset_rel(mul, inv, N)(a, b) := mul(inv(a), b) ∈ N`
- 정규부분군 `N`에 대해 `coset_rel_equiv`, `coset_rel_mul_respects`, `coset_rel_inv_respects`.
- `quotient_group_exists`: `is_quotient(coset_rel(G, N), proj)`이면 `Q` 위에 몫군 연산
  `(mul_q, proj(1), inv_q)`가 유일하게 존재하여 군을 이루고 `proj`는 전사 군 준동형이며
  `ker(proj) = N`이다.
- `quotient_group_ump`: `N ⊆ ker(φ)`인 군 준동형 `φ : G → H`에 대해 `φ̄ ∘ proj = φ`인
  군 준동형 `φ̄ : Q → H`가 유일하게 존재한다.
- `group_first_isomorphism`: 전사 군 준동형 `φ : G → H`와 `ker(φ)`의 몫 `(Q, proj)`에 대해
  유도 사상 `φ̄ : Q → H`는 군 동형사상(`is_group_hom ∧ bijective`)이다.

### 2.3. 가환환의 몫환과 제1동형정리

- `ideal_rel(add, neg, I)(a, b) := add(a, neg(b)) ∈ I`
- 아이디얼 `I`에 대해 `ideal_rel_equiv`, `ideal_rel_add_respects`, `ideal_rel_mul_respects`,
  `ideal_rel_neg_respects`.
- `quotient_ring_exists`: `is_quotient(ideal_rel(R, I), proj)`이면 `Q` 위에 가환환 연산이
  유일하게 존재하고 `proj`는 전사 환 준동형이며 `ker(proj) = I`이다.
- `quotient_ring_ump`, `ring_first_isomorphism`: 몫환의 보편 성질과 제1동형정리.

### 2.4. 비가환환과 부분환

- `is_ring(add, mul, zero, one, neg)`: 곱셈의 가환성을 가정하지 않고 좌·우 분배법칙을
  모두 요구하는 일반 환 술어. `comm_ring_is_ring`, `ring_zero_mul`, `ring_mul_zero`,
  `ring_neg_mul`, `ring_mul_neg`.
- `is_subring(add, mul, zero, one, neg, S)`: `subring_univ`, `subring_inter`.

## 3. `alg.action` (`src/axiomweave/lib/algebra/action.py`, M19)

- **순환군:** `is_cyclic(mul, one, inv)` (`∃g. ∀x. ∃n:Nat. x = g^n ∨ x = (g^n)⁻¹`, 여기서
  거듭제곱은 `alg.binomial.cpow`), `cyclic_is_comm_group`(모든 순환군은 아벨군이다).
- **군 작용:** `is_group_action(mul, one, act)` (`act : G → X → X`, 항등원·결합 법칙),
  궤도 `orbit(act, x)`, 궤도 관계 `orbit_rel(act)`, 안정자 `stabilizer(act, x)`.
- 주요 정리: `orbit_rel_equiv`(궤도 관계는 동치 관계), `stabilizer_subgroup`(안정자는 부분군),
  `action_left_mul_is_action`(좌곱 작용), `action_conj_is_action`(켤레 작용).

### 3.1. 실행 예제 및 검증

- 정수의 아이디얼 몫 (`Z / 2Z`): [examples/algebra/quotient_int.py](../../examples/algebra/quotient_int.py)
- 유한 순환군과 군 작용: [examples/algebra/cyclic_group.py](../../examples/algebra/cyclic_group.py)
- 단위·거부 테스트: [tests/unit/test_m19_quotient.py](../../tests/unit/test_m19_quotient.py)
  (비정규 부분군/비아이디얼/비가환환/변이 인증서 거부 사례 포함).

