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

## 4. `alg.poly` (`src/axiomweave/lib/algebra/poly.py`, M20)

가환환 `CommRing` 위의 일변수 다항식을 유한 지지 계수 함수로 형식화한다.
`ring` 전술의 수식 정규화와 다항식 자체의 수학적 이론을 분리하며, 기존 `alg.ring`,
`alg.field`, `alg.binomial`을 수정하지 않는다.

### 4.1. 표현과 차수 규약

- `Poly(A) := Fun(Nat, A)` (계수열 `Nat → A`; 동등성은 `hol.funext`로 계수별 일치와 동치).
- `has_support(zero, p, n) := ∀k : Nat. n ≤ k → p(k) = zero`
- `is_poly(zero, p) := ∃n : Nat. has_support(zero, p, n)`
- `has_deg(zero, p, d) := p(d) ≠ zero ∧ ∀k : Nat. d < k → p(k) = zero`
- **영다항식 차수 규약:** `is_nat_deg(zero, p, d) := (p = poly_zero(zero) ∧ d = 0) ∨ has_deg(zero, p, d)`.
  모든 유한 지지 다항식 `p`는 유일한 자연수 차수 `d`를 가지며(`nat_deg(0) = 0`), 영이 아닌 상수
  다항식(`has_deg(p, 0)`)과 영다항식은 `has_deg`로 구분된다.

### 4.2. 연산

- `poly_zero`, `poly_C`, `poly_one`, `poly_X`, `poly_add`, `poly_neg`, `poly_smul`,
  `poly_shift`($X \cdot p$), `poly_mul`(코시 합성곱, `data.fin_bigop.bigop` + `range_list`).
- `poly_eval_upto(add, mul, zero, one, p, x, n)`: 지지 상한 `n`까지의 다항식 평가 $\sum_{i=0}^{n-1} p(i)\,x^i$.
- `poly_comp_upto(add, mul, zero, one, p, q, n)`: 지지 상한 `n`까지의 다항식 합성 $\sum_{i=0}^{n-1} p(i)\,q^i$.
- `poly_deriv(add, zero, p)`: 형식 미분 $(p')(k) = (k+1)\cdot p(k+1)$ (`alg.binomial.nsmul` 사용).

### 4.3. 주요 정리

- **환 구조와 유한 지지 닫힘:** `poly_is_comm_ring`, `poly_mul_X_eq_shift`,
  `is_poly_zero`, `is_poly_C`, `is_poly_X`, `is_poly_add`, `is_poly_neg`, `is_poly_mul`,
  `is_poly_deriv`, `is_poly_subring`.
- **차수 법칙:** `has_deg_unique`, `is_poly_nat_deg_exists_unique`, `has_deg_C`, `has_deg_X`.
- **평가와 평가 준동형:** `eval_upto_stable`(지지 상한 독립성), `eval_upto_zero`,
  `eval_upto_C`, `eval_upto_X`, `eval_upto_add`, `eval_upto_neg`, `eval_upto_shift`,
  `eval_upto_mul`, `poly_eval_exists`(유일한 평가 준동형 존재).
- **합성과 형식 미분:** `poly_comp_eval`($(p \circ q)(x) = p(q(x))$),
  `poly_deriv_zero`, `poly_deriv_C`, `poly_deriv_X`, `poly_deriv_add`, `poly_deriv_smul`,
  `poly_deriv_mul`(라이프니츠 곱의 미분법 $(p \cdot q)' = p' \cdot q + p \cdot q'$).

## 5. `alg.poly_field` (`src/axiomweave/lib/algebra/poly_field.py`, M20)

체 `Field` 위 일변수 다항식의 나눗셈, 나머지·인수 정리, 유클리드 최대공약수, 근 개수 상한을 형식화한다.

### 5.1. 주요 정리

- **정역성과 차수 법칙:** `poly_mul_eq_zero`, `has_deg_mul`, `has_deg_X_sub_C`.
- **다항식 나눗셈:** `poly_div_mod_exists`(임의의 $p$와 $g \neq 0$에 대해 $p = g \cdot q + r$, $r = 0 \lor \deg r < \deg g$),
  `poly_div_mod_unique`(몫과 나머지의 유일성).
- **나머지 정리와 인수 정리:** `remainder_theorem`($p = (X - C(a)) \cdot q + C(p(a))$),
  `factor_theorem`($p(a) = 0 \iff (X - C(a)) \mid p$).
- **유클리드 알고리즘과 베주 최대공약수:** `poly_dvd`, `is_poly_gcd`,
  `poly_gcd_bezout`(임의의 유한 지지 $p, q$에 대해 $d = \gcd(p, q)$와 $d = u \cdot p + v \cdot q$인 $u, v$ 존재).
- **비영 다항식의 근 개수 상한:** `roots_card_le_deg`(차수가 $d$인 비영 다항식 $p$의 중복 없는 근 리스트
  `L` (`data.finset.nodup`)은 `length(L) ≤ d`를 만족).

### 5.2. 실행 예제 및 검증

- 유리수 체 $\mathbb{Q}$ 위 다항식 예제: [examples/algebra/poly_rat.py](../../examples/algebra/poly_rat.py)
  (다항식 환·평가·나머지/인수 정리·근 개수 상한·형식 미분 검증).
- 단위·거부 테스트: [tests/unit/test_m20_poly.py](../../tests/unit/test_m20_poly.py)
  (`STANDARD_AXIOMS` 정책 거부, 변이 인증서 거부, 차수 초과 근 개수 거부 포함).

## 6. `alg.linalg` (`src/axiomweave/lib/algebra/linalg.py`, M21)

명시적인 스칼라곱을 가진 가군·벡터공간, 선형사상·부분공간·핵·상, 유한 선형결합·독립성·기저,
차원 유일성과 계수-퇴화차수 정리를 형식화한다. 임의 벡터공간의 기저 존재(선택 공리)는 전제하지
않고, 유한 기저가 주어진 경우의 정리를 증명한다.

### 6.1. 구조와 기본 술어

- `is_module(R_ops, V_add, V_zero, V_neg, smul)`: `R` 위의 좌가군 (`V`는 아벨군, 스칼라곱의
  분배법칙·결합법칙·단위원 법칙).
- `is_vector_space(F_ops, V_add, V_zero, V_neg, smul)`: 체 `F` 위의 가군.
- `is_subspace(V_add, V_zero, smul, S)`: 영원 포함, 덧셈·스칼라곱 닫힘.
- `is_linear_map(V_add, V_smul, W_add, W_smul, T)`: 덧셈과 스칼라곱을 보존하는 사상.
- `lin_ker(W_zero, T) := λv. T(v) = 0_W`, `lin_im(T) := λw. ∃v. T(v) = w`.
- 유한 선형결합 `lin_comb(V_add, V_zero, smul, n, c, b) := Σ_{i ∈ range(n)} c(i) · b(i)`.
- `is_lin_indep(n, b)`, `spans_set(S, n, b)`, `is_spanning(n, b)`, `is_basis_of(S, n, b)`,
  `is_basis(n, b)`.

### 6.2. 주요 정리

- **가군·선형사상·부분공간 기본 법칙:** `smul_zero_scalar`, `smul_zero_vec`, `smul_neg_scalar`,
  `linear_map_zero`, `linear_map_neg`, `linear_map_comp`, `linear_map_lin_comb`,
  `ker_is_subspace`, `im_is_subspace`, `linear_map_inj_iff_ker_trivial`.
- **유한 기저와 차원:** `steinitz_exchange`(슈타이니츠 교환 보조정리: 독립 벡터열의 길이는
  생성 벡터열의 길이 이하, `lin_indep_le_spanning`), `basis_card_unique`(유한 기저의 크기 유일성),
  `indep_extend_to_basis`(유한 생성 공간에서 유한 독립 벡터열을 기저로 확장).
- **계수-퇴화차수 정리 (`rank_nullity`):** 체 `F` 위 벡터공간 `V, W`와 선형사상 `T : V → W`에 대해,
  `V`의 크기 `n`인 기저와 `ker(T)`의 크기 `k`인 기저가 주어지면 `im(T)`의 크기 `r`인 기저가 존재하고
  `k + r = n`을 만족한다.

## 7. `alg.matrix` (`src/axiomweave/lib/algebra/matrix.py`, M21)

유한 지표 함수 벡터 `Vec(A) := Fun(Nat, A)`와 행렬 `Mat(A) := Fun(Nat, Fun(Nat, A))`을
`data.fin_bigop.bigop` + `range_list`와 연결하여 행렬 대수, 선형사상 대응, 라플라스 여인수
전개 기반 행렬식, 곱셈성, 수반행렬(adjugate), 가역성 동치를 형식화한다.

### 7.1. 정의

- `mat_zero`, `mat_id`, `mat_add`, `mat_neg`, `mat_smul`, `mat_transpose`,
  `mat_mul(n, A, B)` (`(A·B)(i)(k) = Σ_{j ∈ range(n)} A(i)(j)·B(j)(k)`),
  `mat_vec_mul(n, A, v)` (`(A·v)(i) = Σ_{j ∈ range(n)} A(i)(j)·v(j)`).
- `mat_eq_on(m, n, A, B) := ∀i < m. ∀j < n. A(i)(j) = B(i)(j)` (유한 부분행렬 동등성).
- 소행렬 `mat_minor(A, r, c) := λi j. A(skip(r, i))(skip(c, j))`.
- 라플라스 전개 행렬식 `det(n, A)` (`det(0, A) = 1`, `det(S(n), A) = Σ_{j ∈ range(S(n))} (-1)^j · A(0)(j) · det(n, minor(A, 0, j))`).
- 여인수·수반행렬 `cofactor(n, A, r, c)`, `adjugate(n, A)` (`adj(A)(i)(j) = cofactor(n, A, j, i)`).
- `is_invertible(n, A) := ∃B. mat_eq_on(n, n, mat_mul(n, A, B), I) ∧ mat_eq_on(n, n, mat_mul(n, B, A), I)`.

### 7.2. 주요 정리

- **행렬 대수와 선형사상 대응:** `mat_mul_assoc`, `mat_mul_id_left`, `mat_mul_id_right`,
  `mat_mul_add_left`, `mat_mul_add_right`, `vec_is_module`, `mat_vec_mul_is_linear`,
  `mat_vec_mul_comp` (`(A·B)v = A(Bv)`).
- **행렬식 성질과 곱셈성:** `det_congr`, `det_id` ($\det(I_n) = 1$), `det_row_linear`(행별 선형성),
  `det_alt`(동일한 두 행이 있으면 $\det = 0$), `det_swap_rows`(두 행 교환 시 부호 반전),
  `det_transpose` ($\det(A^T) = \det(A)$), `det_mul` ($\det(A \cdot B) = \det(A)\cdot\det(B)$).
- **수반행렬과 가역성 동치:** `mat_mul_adjugate` ($A \cdot \mathrm{adj}(A) = \det(A) \cdot I$),
  `adjugate_mul_mat` ($\mathrm{adj}(A) \cdot A = \det(A) \cdot I$),
  `det_ne_zero_iff_invertible` (체 `F` 위에서 $\det(A) \neq 0 \iff A$ 가역).

### 7.3. 실행 예제 및 검증

- 구체 선형연립방정식 풀이 예제: [examples/algebra/linear_system.py](../../examples/algebra/linear_system.py)
  (유리수 체 $\mathbb{Q}$ 위 2×2 선형연립방정식의 행렬식·가역성·수반행렬 역행렬·유일해 검증).
- 단위·거부 테스트: [tests/unit/test_m21_linalg.py](../../tests/unit/test_m21_linalg.py)
  (`STANDARD_AXIOMS` 정책 거부, 변이 인증서 거부, 특이행렬의 가역성 주장 거부 포함).



