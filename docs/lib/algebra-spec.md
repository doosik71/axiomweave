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
