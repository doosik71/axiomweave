# Rust 독립 재검증기 (M15c)

## 계약과 검증 기준

`rust/axw-check`는 `logic-spec.md`와 `kernel-spec.md`를 기준으로 별도로 구현한
L0–L5 인증서 검사기이다. Python 커널을 호출하거나 생성 측의 결론을 신뢰하지 않는다.
기존 Python API와 인증서 해시는 바꾸지 않는다. Rust 실행 파일은 Python 패키지의
필수 의존성이 아니며 별도로 빌드한다.

입력은 v1·v2·단일 멤버 gzip `.axwp` 바이트와 인증서 밖에서 지정한 공리 정책이다.
출력은 JSON으로 `bundle_ok`, `ok`, `bundle_error`, 선언별 `name`, `status`, `axioms`,
`error`를 기록한다. 종료 코드는 전체 수락 0, 거부 1, 사용법 오류 2이다.
기본 정책은 표준 정책이며 `--policy extensional`, `--allow NAME=HASH`를 지원한다.
`--no-standard`는 기본 정책을 비운다. 따라서 임의의 정책도 인증서 바깥에서 정확히
지정할 수 있다. 표준 공리를 요구하는 정의·자료형 규칙은 이 옵션으로 우회할 수 없다.

두 검사기는 자료구조와 진단 문구를 공유하지 않는다. 대조 대상은 번들 수락 여부와
선언별 상태·의존 공리이며, 오류 문구와 경로 및 여러 오류가 있는 입력의 첫 오류
선택은 대조하지 않는다. 자원 한도 거부는 논리적 반증과 구별한다.

완료 기준은 저장소 라이브러리·예제의 모든 Theory에서 세 전송 형식의 판정 일치,
기존 건전성 테스트 입력의 대조, 해시를 다시 계산한 구조 변이와 seed를 기록하는
퍼징에서 불일치 0건이다. 불일치 입력은 재현용 파일로 보존하고 두 구현을 조사한다.

## 실행과 재현

Rust 1.88 이상과 해당 플랫폼의 링커가 필요하다. Windows에서는 실행 파일에 `.exe`를
붙인다. 파일 대신 `-`를 주면 표준 입력에서 읽는다.

```bash
cargo build --locked --release --manifest-path rust/axw-check/Cargo.toml
rust/axw-check/target/release/axw-check proof.axwp --policy extensional
cargo test --locked --manifest-path rust/axw-check/Cargo.toml
cargo clippy --locked --all-targets --manifest-path rust/axw-check/Cargo.toml -- -D warnings
cargo fmt --manifest-path rust/axw-check/Cargo.toml --check

# Windows에서는 --rust-verifier 경로 끝에 .exe 추가
uv run pytest tests/soundness --rust-verifier rust/axw-check/target/release/axw-check
uv run python tools/rust_differential.py --corpus --cases 1000 --seed 1503
# 이미 내보낸 build/m15c/corpus를 다시 검사할 때
uv run python tools/rust_differential.py --replay-corpus --cases 1000 --seed 1503
```

`--binary`, `--output`으로 실행 파일과 결과 디렉터리를 지정한다. 결과는
`build/m15c/summary.json`에 기록한다. 불일치이면 즉시 실패하고 `.axwp`, `.policy.json`,
`.reports.json`을 저장한다. 재생은 저장한 정책을 `--no-standard --allow NAME=HASH`로
넘긴다. `tests/soundness/conftest.py`의 선택적 재생은 기존 테스트의 기본 자원 한도
바이트 입력만 대조한다. Python 객체 API의 잘못된 타입 입력, 사용자 지정 한도,
커널 변조를 시험하는 `test_trust_base.py`는 교차 언어 재생 대상이 아니다.

## 독립성과 자원 제한

Rust는 Python 모듈·프로세스·라이브러리와 연결하지 않는다. 명제는 별도 arena에서
공유하고, 타입 검사·스키마 치환·de Bruijn 이동·유전 대입·선언 순서와 공리 의존성,
정의의 보존성 조건 D8–D11·E1–E9, 타입 정의와 자료형의 법칙을 직접 계산한다.
공리 해시는 명세에 고정된 값을 내장한다.

공유 JSON은 `Rc`로 연결하며 펼친 크기·노드 수·깊이를 검사한 뒤 해시한다.
입력·압축 해제는 64 MiB, JSON 깊이는 512, 공유 표는 천만 원소,
펼친 크기는 1 GiB·1억 노드로 제한한다. 항 생성·대입 작업과 타입 대입에도 한도가
있으며 초과하면 `E_LIMIT`으로 거부한다. β-축약은 선언당 백만 회, 정규화 호출 중첩은
4,096으로 제한한다. CLI는 재귀 처리용 별도 스택을 사용한다.
정수는 해시에서 원래 십진수를 유지하며, 거대한 색인도 부동소수점으로 바꾸지 않는다.
십진수 정수의 길이는 Python 기본 파서와 같은 4,300자리로 제한한다.

Rust 실행 파일의 신뢰 기반은 Rust 구현·컴파일러·런타임과 잠근 의존성
`serde_json`(문자열 디코딩·보고서), `sha2`, `flate2` 및 전이 의존성이다.
JSON 컨테이너와 정수 파싱은 중복 키와 큰 정수를 보존하기 위해 직접 수행한다.
Rust 재검증은 구현 오류를 찾는 두 번째 수단이며 메타 이론 증명(M15d)을 대신하지 않는다.

## 확인 결과 (2026-12-03)

- 라이브러리·예제 Theory **51개, 선언 합계 8,506개**의 v1·v2·gzip **153개 입력**에서
  번들 판정, 선언별 상태, 정리별 의존 공리가 일치하였다.
- seed **1503**, **1,000회** 대조 퍼징: 수락 316, 번들 거부 381, 선언 거부 303,
  불일치 0. 모든 단편 L0·L1·L2·L2S·L2D·L4·L4T·L5와 선언 종류를 seed에 포함한다.
  해시·참조 해시를 다시 계산한 구조 변이, 논리 변이, 원시 바이트 변이와 정상 재생을 섞는다.
- 기존 건전성 테스트 260개와 추가 경계 4개, 합계 **264개**가 대조 모드에서 통과하였다. 추가 경계 테스트는
  일차 상수의 `prop` 인자 금지, L4 술어 상수 정의 금지, 큰 색인, L2S의 `prop` 종
  매개변수 하위 호환을 확인한다.
- Rust 자체 시험 7개: 결론 재계산, JSON 거부, 큰 색인, v2·gzip 동등성,
  DAG 폭탄, 결정적 바이트 퍼징 2,000회, 선언당 β-축약 백만 회 한도와 초기화.
  Rust 테스트와 Clippy가 통과하였다.
- 전체 Python 회귀 테스트 910개가 통과하였다. 이후 추가한 경계 사례 4개도 별도로 통과하였다.
- 로컬 확인 환경은 Windows이다. CI는 Ubuntu와 Windows에서 위 검증을 수행하도록 구성했다.

대조에서 발견한 Rust의 누락(원시 재귀의 영·계승이 일반 상수인지 확인,
L0의 술어 치환 금지, 이전 단편의 `prop` 이름 처리)을 수정하고 해당 거부·수락
사례를 회귀 시험으로 유지한다. 이는 검사기 코드의 변이 시험과는 별개인 **인증서 변이
대조**이며, 유한한 퍼징 결과가 가능한 모든 입력의 동등성을 증명하지는 않는다.
