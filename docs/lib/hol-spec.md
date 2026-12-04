# 고차 논리·집합·관계 라이브러리 명세 (`axiomweave.lib.hol`)

> 대응 소스: `src/axiomweave/lib/hol/`. 기본 고차 논리(`hol`, `hol.function`, `hol.set`,
> `hol.nat`, `hol.choice`)의 초기 명세는 [language-spec.md §18](../language-spec.md)을
> 따르며, 이 문서는 그 위에 추가된 라이브러리 모듈의 설계·공리 정책·검증 기준을 기록한다.

## 1. `hol.relation` (`src/axiomweave/lib/hol/relation.py`, M18)

기존 `hol.set`의 선언 해시를 유지하기 위해 별도 이론으로 확장한다.

### 1.1. 정의와 약어

- **집합 연산:** 차집합 `diff(S, T)`, 서로소 `disjoint(S, T)`, 집합족의 합·교집합
  `sUnion(F)`·`sInter(F)`, 첨자 집합족의 합·교집합 `iUnion(fam)`·`iInter(fam)`.
- **동치 관계:** `Rel(A) := A → A → Prop`, `reflexive(R)`, `symmetric(R)`,
  `transitive(R)`, `is_equivalence(R)`, 동치류 `equiv_class(R, a) := λx. R(a, x)`.

### 1.2. 주요 정리 (27개)

- **차집합·집합족:** `diff_eq_inter_compl`, `diff_empty`, `diff_self`,
  `subset_sUnion`, `sInter_subset`, `subset_iUnion`, `iInter_subset`,
  `sUnion_mono`, `sInter_anti`.
- **상·역상 법칙:** `image_empty`, `image_union`, `image_comp`, `image_iUnion`,
  `preimage_union`, `preimage_compl`, `preimage_diff`, `preimage_comp`,
  `preimage_iUnion`, `preimage_iInter`, `image_preimage_subset`,
  `subset_preimage_image`.
- **동치류:** `mem_equiv_class_self`, `equiv_class_eq_of_rel`,
  `rel_of_equiv_class_eq`, `equiv_class_eq_iff`, `equiv_class_eq_of_mem`,
  `equiv_class_disjoint_or_eq`.

### 1.3. 공리 정책 및 검증

- 새 공리 없음. 집합 등식은 `hol.funext`·`hol.propext`를 사용하며,
  `equiv_class_disjoint_or_eq`는 `classical.em`을 사용한다(`EXTENSIONAL_AXIOMS`).
- 검증: `uv run pytest tests/unit/test_m18_finitary.py -k test_hol_relation_verified`.
