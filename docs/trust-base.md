# AxiomWeave 신뢰 기반 문서 (Trusted Computing Base)

> **상태:** 확정 (M15a, 2026-12-03). 관련 문서: [README §7](../README.md#7-proof-verification-and-trust-model), [kernel-spec.md](kernel-spec.md), [logic-spec.md](logic-spec.md).

이 문서는 AxiomWeave에서 `VERIFIED` 판정을 신뢰하기 위해 반드시 신뢰해야 하는 구성 요소(TCB), 신뢰하지 않아도 되는 구성 요소, 커널 코드 규모의 상한, 그리고 커널을 변경할 때의 검토 절차를 정의한다.

## 1. 신뢰 경계

AxiomWeave는 **증명 생성**과 **증명 검증**을 분리한다.

| 구분 | 구성 요소 | 신뢰 필요 여부 | 근거 |
| --- | --- | --- | --- |
| **신뢰 (TCB)** | `src/axiomweave/kernel/` (AxiomCore) | **예** | 모든 인증서와 추론 규칙을 최종 판정한다. |
| **신뢰 (TCB)** | 표준 공리 목록 (`kernel/axioms.py`) | **예** | 허용된 공리의 해시와 논리적 의미. |
| **신뢰 (TCB)** | Python 3.12+ 런타임·표준 라이브러리(`json`, `hashlib`, `zlib`, `subprocess`) | **예** | 커널 실행 환경과 파서·SHA-256 구현, gzip 인증서의 압축 해제([kernel-spec §22.4](kernel-spec.md#224-gzip-감싸기)). |
| **신뢰 불필요** | `language/` (DSL, 전술, `ring`, `linarith`, `numeric`) | 아니오 | 생성된 인증서를 커널이 다시 검사한다. |
| **신뢰 불필요** | `ai/` (`auto`, `search`, `prove`), `bench/` | 아니오 | 후보 증명을 만들 뿐 커널을 통과해야 `VERIFIED`가 된다. |
| **신뢰 불필요** | `backends/` (SymPy, Z3, Lean 내보내기) | 아니오 | 외부 도구의 응답만으로 `VERIFIED`를 부여하지 않는다. |
| **신뢰 불필요** | `knowledge/`, `interfaces/`, `display.py`, 사용자 증명 스크립트 | 아니오 | 표시·탐색·편집기 지원이며 검증 판정에 개입하지 않는다. |

## 2. 커널 모듈 목록과 코드 규모

`src/axiomweave/kernel/` 패키지는 Python 표준 라이브러리와 자기 패키지의 모듈만 임포트한다(외부 패키지 의존성 0개).

| 모듈 | 역할 | 줄 수 (2026-12-03) |
| --- | --- | ---: |
| `kernel/errors.py` | 오류 코드와 `Diagnostic` | 40 |
| `kernel/axioms.py` | 표준·외연 공리 목록과 해시 | 151 |
| `kernel/certificate.py` | JSON 파싱, gzip 해제, 형식 v2 펼침, 정규화, 해시, 자원 제한, `PropTable`, 유전 대입 | 1,278 |
| `kernel/rules.py` | 단편 L0–L5 추론 규칙, 타입·정의·자료형 검사 | 1,200 |
| `kernel/checker.py` | 번들 5단계 검사, 선언 순서 검사, 보고서 | 543 |
| `kernel/isolated.py` | 별도 프로세스 검증 래퍼 (`check_bundle_isolated`) | 136 |
| `kernel/__init__.py` | 공개 API 재노출 | 43 |
| **합계** | **AxiomCore 전체** | **3,391** |

### 커널 코드 규모 상한

- **핵심 논리 검사기 (`errors.py`, `axioms.py`, `certificate.py`, `rules.py`, `checker.py`) 상한:** **3,500줄** (현재 3,212줄).
- **`kernel/` 패키지 전체 상한:** **4,000줄** (현재 3,391줄).
- 상한을 넘는 변경은 새 단편이나 인증서 형식 버전을 위한 명세 승인 없이 병합하지 않는다. 편의 기능, 표기, 전술, 진단의 상세 안내는 커널 밖(`language/`)에 둔다.

## 3. 표준 공리와 정책

커널은 `allowed_axioms`에 이름과 선언 해시가 모두 일치하는 공리만 허용한다 ([kernel-spec §8.2](kernel-spec.md#82-검사-단계)).

- **기본 정책 (`STANDARD_AXIOMS`):** `classical.em`, `arith.add_zero`, `arith.add_succ`, `arith.mul_zero`, `arith.mul_succ`, `arith.succ_ne_zero`, `arith.succ_inj`, `arith.induction` (8개).
- **외연 정책 (`EXTENSIONAL_AXIOMS`):** 기본 정책에 `hol.funext`, `hol.propext`, `hol.choice.unique_choice`를 더한 11개.
- 공리 목록의 해시는 [kernel/axioms.py](../src/axiomweave/kernel/axioms.py)에 고정되어 있으며, 테스트(`tests/soundness/`)가 해시 불변을 검증한다.

## 4. 프로세스 분리 검증 (`isolated=True`, `axw check --isolated`)

일반 `Theory.check()`는 사용자 증명 스크립트와 같은 Python 프로세스에서 커널을 호출하므로, 악의적인 증명 코드가 메모리 내 커널 함수나 공리 표를 변조할 이론적 위험이 있다.

- `Theory.check(isolated=True)`와 `axw check --isolated`는 정교화한 인증서 바이트와 정책을 새 Python 프로세스(`python -m axiomweave.kernel.isolated`)의 표준 입력으로 넘겨 검증한다.
- 자식 프로세스는 사용자 코드를 임포트하지 않고 디스크의 `axiomweave.kernel`만 로드하므로, 부모 프로세스의 메모리 변조가 검증 결과에 영향을 줄 수 없다.
- 인증서 파일(`.axwp`)만 독립 검증할 때는 `axw verify FILE.axwp`를 사용한다.

## 5. 외부 검증 (`EXTERNAL_VERIFIED`)의 신뢰 경계

- `EXTERNAL_VERIFIED`는 자체 커널로 검증하지 않고 외부 검증기(예: Lean 4)의 검증 기록(`.axwa` 증명서 파일)에 의존하는 상태이다.
- 증명서 파일(`.axwa`)은 인증서(`.axwp`) 밖에 두므로 기존 선언 해시를 바꾸지 않는다.
- `EXTERNAL_VERIFIED`는 `VERIFIED`와 절대 섞이지 않는다:
  - `CheckReport.ok`는 모든 정리가 `VERIFIED`일 때만 `True`이다.
  - `EXTERNAL_VERIFIED` 정리를 참조하는 다른 정리의 증명 단계는 커널로 검사하되, 결과 상태는 자동으로 `EXTERNAL_VERIFIED`로 전파되며 의존하는 외부 정리 목록(`external`)을 기록한다.
  - `thy.export()`는 `EXTERNAL_VERIFIED` 정리를 `.axwp` 인증서의 검증된 정리로 내보내지 않는다.

## 6. 커널 변경 시 검토 절차

`src/axiomweave/kernel/`의 모든 변경은 다음 절차를 따른다.

1. **명세 선행:** 규칙·인코딩·제한 변경은 먼저 [logic-spec.md](logic-spec.md)와 [kernel-spec.md](kernel-spec.md)에 기록한다.
2. **단위·건전성·변이 시험:** `uv run pytest tests/soundness/`로 거부 사례와 변이 시험(커널 검사를 한 줄씩 약화시켰을 때 모두 탐지되는지)을 통과한다.
3. **하위 호환과 해시 유지:** 기존 단편(L0–L5)의 표준 라이브러리 인증서와 선언 해시가 바뀌지 않음을 확인한다.
4. **독립 재검증기와 교차 검증:** 독립 검사기(M15c)와 전체 인증서·변이 인증서에서 판정이 일치하고, Lean 4 교차 검증 및 `#print axioms`가 통과하는지 확인한다.
5. **규모 상한 확인:** `src/axiomweave/kernel/`의 줄 수가 §2의 상한을 넘지 않고 외부 의존성이 추가되지 않았는지 확인한다.

## 7. Rust 독립 재검증 (M15c)

`rust/axw-check`는 명세에서 별도로 구현한 L0–L5 검사기이다. Python 커널을 호출하지
않으며 동일한 인증서 바이트와 외부 공리 정책에서 결론·의존 공리를 다시 계산한다.
설치와 빌드는 Python 패키지와 분리되어 있고 Python의 `VERIFIED` 상태 정의는 그대로이다.

Rust 판정을 신뢰할 때에는 Rust 소스·컴파일러·실행 환경, `Cargo.lock`에 잠근 JSON
문자열 처리·SHA-256·gzip 구현과 전이 의존성을 신뢰한다. 기존 Python TCB에는 Rust
의존성을 더하지 않는다. CI는 전체 인증서와 해시를 재계산한 변이 입력에서 두 판정을
대조한다. 사용법, 대조 범위와 결과는 [rust-verifier.md](rust-verifier.md)에 기록한다.

## 8. Lean 메타 이론의 증명 범위 (M15d)

`formal/axiomcore`는 L0–L2 규칙의 표준 모형 건전성과 de Bruijn·유전 대입의 성질을
Lean 4.36.0에서 증명한다. 공리·정리의 스키마 인스턴스화, 빈 종, 양화사의 고유 변수
조건을 포함한다. 유전 대입은 타입 크기로 종료하는 전체 함수이며 타입·정규형·의미를
보존한다. 커널 선언 743개의 전이적 공리 감사에서 Lean 기반 공리 `propext`,
`Quot.sound`만 발견되었고, 미완성 증명과 사용자 추가 공리는 없다.

이 증명은 명세의 모형에 대한 것이며, JSON 디코더·해시·자원 제한과 Python·Rust
실행 코드 자체의 정제 증명은 아니다. L4–L5 전체의 건전성이나 타입 정의·자료형의
보존성까지 증명한 것으로 해석해서는 안 된다. 재현 명령과 파일·정리별 대응은
[kernel-metatheory.md](kernel-metatheory.md)에 기록한다. 이 증명을 신뢰하려면 Lean
커널과 사용한 기반 공리를 신뢰해야 하며, Python 패키지의 TCB 목록은 그대로다.
