# 급수와 초등 함수 (M16)

> 상태: 완료(2026-12-04). 결정(2026-12-03): exp·cos·sin은 각각 급수로 정의하고,
> 일반 오일러 공식까지 증명한다. π의 구성과 `exp(iπ) + 1 = 0`은 후속 단계로 분리한다.
> 복소수는 실수부·허수부 두 인자를 갖는 생성자 하나의 별도 `Complex` 자료형이다.

## 범위와 구현 순서

기존 커널 L5, 실수의 완비성, 귀납적 자료형의 재귀자, 일반 대수 구조를 사용한다.
새 공리나 계산 결과를 믿는 검증 규칙은 추가하지 않는다.

1. **M16a — 실수 수열·부분합 기반:** 실수값 부분합의 재귀 정의, 선형성·구간 분할·
   유한합 부등식, 부분수열과 극한, 자연수 매장·거듭제곱·팩토리얼의 보조 정리.
2. **M16b — 복소수:** 실수부·허수부, 연산·체 법칙·켤레·제곱 노름,
   수열의 극한과 완비성. 자료형 `Complex`의 생성자는 `mk(re, im)`이다.
3. **M16c — 급수 수렴:** `has_sum(a, L)`은 부분합 수열이 L로 수렴한다는 뜻이다.
   `summable(a)`는 합의 존재이다. 선형성, 비교 판정, 절대수렴, 기하급수,
   지수 급수의 팩토리얼 꼬리 추정을 증명한다.
4. **M16d — 초등 함수와 오일러 공식:** 복소 exp, 실수 cos·sin을 각각의 급수의
   유일한 합으로 정의한다. 짝수·홀수 항의 유한합 항등식에서 시작하여 극한과
   합의 유일성으로 `exp(iθ) = cos θ + i sin θ`를 얻는다.
5. **M16e — 통합 검증:** 예제와 튜토리얼, 전체 회귀·이전 인증서 해시 유지,
   Rust 독립 재검증, Lean 교차 검증과 공리 의존성 대조, 인증서 크기 측정.

발산 급수의 합을 임의 값으로 정의하지 않는다. 급수는 먼저 합 관계로 다루고,
함수 기호의 도입에는 모든 입력에서 합의 존재와 유일성을 증명한 뒤 기존 유일
선택과 상수 명세를 사용한다. 존재·수렴을 가정한 조건부 정리는 그 가정을 그대로
기록하며, 초등 함수 급수의 무조건 수렴 증명과 구별한다.

## 완료 기준

각 정리는 기존 커널이 검증한 증명 객체를 갖는다. 오일러 공식은 cos·sin을 exp의
성분으로 정의하여 얻지 않고, 서로 독립적인 급수 정의와 수렴에서 증명한다.
M16 전체 완료는 위 다섯 단계의 검증까지 통과한 때에만 표시한다.

## 라이브러리 사용

`numbers.series`는 실수 부분합과 합 관계, `power`는 자연수 매장·실수
거듭제곱·팩토리얼 매장, `geometric`은 `0 ≤ r < 1`의 기하급수,
`subseries`는 짝수·홀수 부분급수, `taylor`는 비율 판정과 팩토리얼 꼬리를
다룬다. `complex`는 체와 유클리드 절댓값, `complex_analysis`는 성분별
극한·코시 완비성·복소 급수, `complex_power`는 복소 거듭제곱,
`elementary`는 세 초등 함수와 오일러 공식을 제공한다.

```python
from axiomweave import EXTENSIONAL_AXIOMS
from axiomweave.lib.numbers.elementary import elementary, euler

report = elementary.check(allowed_axioms=EXTENSIONAL_AXIOMS)
assert report.ok
```

복소수 연산에는 `C.add`, `C.mul`, `C.neg`, `C.inv`를 사용한다. 일반
`ctx.ring(using=ctx.thm(C.complex_comm_ring))`을 적용할 수 있다.
`C.ring_eq`는 좌표를 분해하여 복소 다항식 등식을 증명하며,
`C.real_ring_eq`는 복소수의 실수부·허수부를 포함한 실수 다항식을 증명한다.
이 도우미들은 모두 기존 추론 규칙으로 증명 객체를 만든다.

극한은 실수부와 허수부가 각각 수렴한다는 뜻이다. 절댓값이 이루는 실수
급수가 수렴하면 두 성분의 절댓값을 그 급수로 지배하여 복소 급수의
수렴을 얻는다. 지수 급수에서는 아르키메데스 성질로 `|z|/(n+1) ≤ 1/2`인
꼬리를 고르고 기하급수 비교를 적용한다. 사인·코사인의 절댓값은 같은
양항 급수의 홀수·짝수 부분급수이다.

## 검증 재현

```text
uv run pytest tests/unit/test_elementary.py -q
uv run axw check examples/numbers/euler.py --policy extensional
uv run python tools/check_elementary.py --lean --rust rust/axw-check/target/release/axw-check
```

Windows에서는 Rust 실행 파일에 `.exe`를 붙인다. Rust 실행 파일은
`cargo build --locked --release --manifest-path rust/axw-check/Cargo.toml`로 만든다.
Lean은 `formal/axiomcore/lean-toolchain`의 버전을 사용한다. 결과는
`build/m16/report.json`, 인증서와 Lean 출력은 같은 디렉터리에 남긴다.

Lean 내보내기의 `share_proofs=True` 옵션은 동일한 문맥에서 반복되는
부분 증명을 `let`으로 공유하고, 명세 인자를 적용한 상수·정리의 반복도
공유한다. 바인더 문맥이 다른 증명은 서로 공유하지 않는다. 기본 출력은
종전 방식이다. 공유는 증명의 표현만 바꾸며 Lean이 전체 증명과 의존 공리를
확인한다. 큰 증명의 교차 검증에는 계산 한도 2,000,000과 재귀 깊이
10,000을 사용하며, 추가 공리나 `sorry`를 허용하지 않는다.
메모리 사용을 제한하기 위해 선언 사이에서 파일을 나누고 각 파일을 한
스레드로 컴파일한다. 앞 파일을 가져오는 방식으로 모든 증명을 검사하며,
마지막 파일에서 전체 정리의 공리 목록을 대조한다.

## 교차 검증 결과

2026-12-03에 새 정리 158개를 포함한 전체 인증서의 정리 810개·선언 863개를
검증하였다. 기존 해석학·대수·산술 이론에서 가져온 선언 690개의 해시는
단독 인증서와 결합 인증서에서 동일하다. 커널과 표준 공리 정책은 바꾸지 않았다.

| 형식 | 크기 (bytes) | Python·Rust 판정과 공리 의존성 |
| --- | ---: | --- |
| v1 | 41,909,631 | 일치 |
| v2 | 4,580,300 | 일치 |
| v2 + gzip | 511,663 | 일치 |

세 형식의 펼친 번들과 번들 해시는 동일하다. Lean 4.36.0은 전체 증명을
컴파일하고 `#print axioms` 대조를 통과하였다. Lean 출력의 크기는
76,698,039 bytes이며, 선언 사이에서 나눈 42개 파일로도 검증하였다.
오일러 공식의 Lean 공리는 `propext`, `Classical.choice`, `Quot.sound`이다.
AxiomWeave의 의존성은 산술 표준 공리 7개와 기존 `classical.em`,
`hol.funext`, `hol.propext`, `hol.choice.unique_choice`이다. 외부 검증 결과를
새 공리로 넣거나 `EXTERNAL_VERIFIED`로 대체하지 않는다.

복소수 튜토리얼 6개는 실제 Jupyter 커널에서 실행을 통과하였고,
`examples/numbers/euler.py`는 CLI의 분리 커널 검사도 통과하였다.
검증 도구는 집계에서 **선언 수**와 **정리 수**를 별도 항목으로 기록한다.

2026-12-04 최종 회귀 검사: `uv run pytest -q`의 938개 테스트가 모두
통과하였다. `ruff check .`, `ruff format --check .`, `mypy src/axiomweave`도
통과하였다. 전체 테스트 결과는 `build/m16/pytest.txt`와
`build/m16/pytest.xml`에 남겼다. 이 결과에는 오일러 공식의 잘못된 부호,
유한 항등식을 극한 증명으로 바꾼 인증서, 유일 선택을 제외한 공리 정책의
거부 사례와 기존·공유 Lean 출력의 회귀 검사도 포함된다.
