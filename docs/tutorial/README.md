# AxiomWeave 튜토리얼

AxiomWeave로 정리를 증명하고 검증하는 방법을 Jupyter 노트북으로 익힌다. 기본 과정(01–17)은 순서대로 읽도록 구성되어 있고, 주제별 폴더의 노트북은 기본 과정을 마친 뒤 필요한 주제를 골라 읽는다.

## 1. 준비

저장소 루트에서 의존성을 설치한다 (`pip`가 아니라 `uv`를 쓴다).

```powershell
uv sync
```

### Jupyter 커널 등록

노트북 파일에는 실행한 커널의 이름과 표시 이름이 저장된다. 커널을 등록하지 않으면 실행 환경마다 `python3`, `Python 3 (ipykernel)` 같은 다른 이름이 기록되어, 내용을 고치지 않았는데도 `.ipynb` 파일이 바뀐 것으로 나타난다. 이를 막기 위해 처음 한 번 프로젝트 가상 환경의 Python으로 아래 명령을 실행하여 `axiomweave` 커널을 등록한다.

```powershell
python.exe -m ipykernel install --sys-prefix --name axiomweave --display-name "axiomweave (3.12.x)"
```

- `python.exe`는 프로젝트 가상 환경(`.venv\Scripts\python.exe`)의 것이어야 한다. 가상 환경을 활성화하지 않았다면 같은 명령을 `uv run python -m ipykernel install --sys-prefix --name axiomweave --display-name "axiomweave (3.12.x)"`로 실행한다.
- `--sys-prefix`는 커널을 사용자 전역이 아니라 가상 환경 안에 등록한다.
- 표시 이름은 패치 버전에 관계없이 `axiomweave (3.12.x)`로 고정한다. 저장소의 노트북은 이 이름을 사용한다.

등록한 뒤 Jupyter를 실행하고, 노트북을 열 때 커널로 **axiomweave (3.12.x)**를 선택한다.

```powershell
uv run jupyter notebook --ServerApp.root_dir=docs/tutorial
```

노트북을 커밋하기 전에는 메타데이터의 `kernelspec`이 `"name": "axiomweave"`, `"display_name": "axiomweave (3.12.x)"`인지 확인한다. `language_info.version`에는 실행한 Python의 패치 버전이 기록되므로, 그 줄만 바뀐 변경은 커밋하지 않아도 된다.

## 2. 기본 과정

| 노트북                                                                     | 내용                                                           |
| -------------------------------------------------------------------------- | -------------------------------------------------------------- |
| **시작하기**                                                               |                                                                |
| [01 · AxiomWeave 시작하기](01-orientation.ipynb)                           | 30분 강의. 정리를 쓰고 증명하고 커널로 다시 검사하는 전체 흐름 |
| [02 · 명제 논리와 증명 전술](02-propositional-logic.ipynb)                 | 목표와 가정, 연결사별 증명 전술                                |
| **논리**                                                                   |                                                                |
| [03 · 이론, 정리 재사용과 공리 정책](03-theories-and-axioms.ipynb)         | 정리의 결합과 의존 공리 확인                                   |
| [04 · 일차 논리와 등식](04-quantifiers-and-equality.ipynb)                 | 종 선언, 양화사, 등식에 의한 변형                              |
| [05 · 자연수, 계산과 귀납](05-natural-numbers.ipynb)                       | 자연수 계산과 귀납 증명                                        |
| [06 · 나눗셈, 소수와 유한합](06-number-theory.ipynb)                       | 존재 술어, 함수, 명세 정리                                     |
| [07 · 종 다형성과 정의](07-polymorphism-and-definitions.ipynb)             | 여러 종에서 쓰는 정리와 정의 등식                              |
| [08 · 고차 논리, 함수와 집합](08-higher-order-logic.ipynb)                 | 함수와 술어를 값으로 다루기, 외연 등식                         |
| [09 · 타입 정의와 상수 명세](09-type-definitions-and-specifications.ipynb) | 새 타입과 존재 증명에서 도입한 상수                            |
| **수 체계와 해석학**                                                       |                                                                |
| [10 · 정수와 유리수](10-integers-and-rationals.ipynb)                      | 음수 곱셈, 분수 계산, 일차방정식                               |
| [11 · 실수와 다항식 항등식](11-real-numbers.ipynb)                         | 인수분해와 완전제곱식, 수 체계의 구성                          |
| [12 · 수열, 연속성, 기초 해석학](12-analysis.ipynb)                        | 극한의 양화사 구조, 수열의 법칙, 중간값 정리                   |
| [13 · 수 표기와 산술 자동화](13-arithmetic-automation.ipynb)               | `ring`과 `linarith`                                            |
| **자동화와 도구**                                                          |                                                                |
| [14 · 자동 증명과 정리 검색](14-proof-search.ipynb)                        | 추론 전술, 보조 정리 검색, 증명 탐색                           |
| [15 · 증명 인증서와 의존성 그래프](15-certificates-and-graphs.ipynb)       | 인증서 재검사와 의존 추적                                      |
| [16 · SymPy, Z3와 Lean 4](16-external-tools.ipynb)                         | 기호 계산, 반례 탐색, 교차 검증                                |
| [17 · 명령행, 벤치마크와 편집기](17-cli-benchmarks-and-lsp.ipynb)          | `axw` 명령, 벤치마크, 언어 서버 진단                           |

## 3. 주제별 노트북

각 폴더의 노트북은 한 정리를 처음부터 증명하는 독립된 예제이다. 폴더 안의 번호는 권장하는 읽는 순서이다.

| 폴더                                   | 수  | 다루는 내용                                                                                                                            | 먼저 읽을 기본 과정 |
| -------------------------------------- | --- | -------------------------------------------------------------------------------------------------------------------------------------- | ------------------- |
| [algebra/](algebra/)                   | 9   | 일차부등식과 연립방정식, 다항식 항등식, 이차방정식과 판별식, 행렬식, 군·체·격자의 법칙                                                 | 10, 11, 13          |
| [analysis/](analysis/)                 | 8   | 절댓값 부등식, 수열의 극한과 극한 법칙, 코시 완비성, 단조수렴, 연속성, 중간값 정리, 측도의 공리                                        | 12                  |
| [category-theory/](category-theory/)   | 1   | 범주의 공리, 항등 사상과 역 사상의 유일성                                                                                              | 08                  |
| [complex-analysis/](complex-analysis/) | 6   | 복소수 자료형, 절댓값과 곱셈, 켤레의 연속성, 복소 미분, 급수로 정의한 `exp`·`cos`·`sin`과 오일러 공식                                  | 12                  |
| [geometry/](geometry/)                 | 9   | 좌표로 증명하는 피타고라스·탈레스·아폴로니오스 정리, 넓이, 수심, 쌍곡 기하의 평행 공준                                                 | 11, 13              |
| [number-theory/](number-theory/)       | 11  | 나누어떨어짐, 나눗셈 정리, 유클리드 알고리즘, 최대공약수·최소공배수, 합동식, 베주 항등식, 소수의 무한성, 산술의 기본 정리, 로빈슨 산술 | 05, 06              |
| [probability/](probability/)           | 2   | 고전 확률, 콜모고로프 공리계                                                                                                           | 11                  |
| [set-theory/](set-theory/)             | 10  | 집합의 등식과 분배·드모르간 법칙, 상과 역상, 멱집합, 칸토어 정리, 정칙성 공리, 그로텐디크 우주                                         | 08                  |
| [topology/](topology/)                 | 6   | 위상의 공리, 닫힌 집합, 연속 함수의 합성, 하우스도르프 공간, 연결성과 콤팩트성의 연속상                                                | 08                  |

## 4. 기타 자료

- [axiom-timeline-map.html](axiom-timeline-map.html): 공리 체계의 역사와 의존 관계를 보여 주는 대화형 지도. 브라우저에서 연다.
