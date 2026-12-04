# 자료형·유한 집합·유한합 라이브러리 명세 (`axiomweave.lib.data`)

> 대응 소스: `src/axiomweave/lib/data/`. 기본 귀납적 자료형(`data.option`, `data.sum`,
> `data.prod`, `data.list`)과 초기 `data.bigop`·`data.finset`의 명세는
> [language-spec.md §25–§26](../language-spec.md)을 따르며, 이 문서는 그 위에 확장된
> 유한 지표·유한합 API의 설계와 검증 기준을 기록한다.

## 1. `data.fin_bigop` (`src/axiomweave/lib/data/fin_bigop.py`, M18)

기존 `data.bigop`, `data.finset`, `data.prod`의 선언 해시를 유지하기 위해 별도 이론으로
확장한다. 독립적인 `Finset` 타입(`typedef`)은 도입하지 않고, 기존 술어 집합 `Set(A)`와
중복 없는 리스트 `nodup` 표현을 재사용한다.

### 1.1. 정의와 약어

- `product_list(xs, ys)` (`List(A) → List(B) → List(Prod(A, B))`): 두 리스트의 데카르트 곱.
- `prod_set(S, T)`: `λp. fst(p) ∈ S ∧ snd(p) ∈ T`.
- `finset_bigop(op, e, f, S, v)`: `S`의 중복 없는 대표 리스트 위에서 `bigop(op, e, f, ls) = v`가 성립한다는 관계.
- `range_list(n)` (`Nat → List(Nat)`): L5 `Nat` 재귀자로 정의한 `[0, 1, …, n - 1]`.

### 1.2. 주요 정리 (22개)

- **대표 리스트 독립성:** `nodup_remove_mid`, `bigop_nodup_equiv`(가환 모노이드에서
  같은 원소를 갖는 두 `nodup` 리스트의 `bigop` 값이 같음), `finset_bigop_unique`.
- **분할·필터·재색인:** `bigop_disjoint_union`, `bigop_split_filter`,
  `bigop_reindex_bij`(전단사 재색인).
- **곱·기수·이중합:** `product_nil`, `product_cons`, `length_product`, `mem_product`,
  `nodup_product`, `card_prod`(`|S × T| = |S| · |T|`), `bigop_product`,
  `bigop_swap`(가환 모노이드에서의 이중합 교환).
- **유한 구간:** `range_zero`, `range_succ`, `length_range`, `mem_range_iff`,
  `nodup_range`, `bigop_range_zero`, `bigop_range_succ`, `bigop_range_succ_shift`.

### 1.3. 공리 정책 및 검증

- 새 공리나 커널 변경 없음(`EXTENSIONAL_AXIOMS` 범위 내 검증).
- 거부 사례: 중복 원소가 있는 리스트는 `nodup`을 만족하지 못함(`test_duplicate_list_rejected_by_nodup`),
  `STANDARD_AXIOMS` 정책 거부.
- 검증: `uv run pytest tests/unit/test_m18_finitary.py -k "fin_bigop or duplicate"`.
