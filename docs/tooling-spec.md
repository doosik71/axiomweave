# AxiomWeave 도구 명세 (Tooling Specification)

> **문서 상태:** 초안(Draft) · §2 확정 · 구현됨 (`axiomweave.knowledge.graph`, `axw graph`) · §3 확정 · 구현됨 (`axiomweave.display`)  
> 상위 문서: [specification.md](specification.md). 이 문서는 증명 결과를 보여 주고 탐색하는 도구 계층(M6: 지식 그래프, Jupyter, IDE)을 정의한다. 첫 대상은 인증서의 의존 그래프(AxiomGraph, §2)와 Jupyter 표시(§3)이다. 규범적 표현은 [specification.md §1.1](specification.md#11-규범적-표현)을 따른다.

## 1. 범위와 원칙

| 포함                                         | 제외 (이후 개정)                                    |
| -------------------------------------------- | --------------------------------------------------- |
| 커널이 수락한 인증서의 의존 그래프와 질의 (§2) | 언어 서버(LSP), 그래프 데이터베이스 저장, 대화형 위젯 |
| Jupyter의 HTML 표시와 예제 노트북 (§3)         |                                                     |

1. **도구는 비신뢰 계층이다.** 도구는 검증 상태나 인증서를 바꾸지 않으며, 커널은 도구를 호출하지 않는다.
2. **입력은 커널이 수락한 결과이다.** 도구가 보여 주는 의존 관계는 커널이 실제로 검사한 인증서에서 얻는다. Python 증명 코드를 실행하지 않는다.
3. **출력은 결정적이다.** 같은 인증서와 같은 허용 정책에 대해 같은 출력을 내야 한다.

## 2. 지식 그래프 (AxiomGraph)

### 2.1. 목적

정리가 어떤 정리·공리를 써서 증명되었는지, 어떤 정리가 `classical.em`에 의존하는지, 어떤 선언이 특정 종이나 상수에 관한 것인지를 인증서에서 바로 볼 수 있게 한다. 의존 공리 집합([kernel-spec.md §8.4](kernel-spec.md#84-결론-재계산))이 "무엇에" 의존하는지를 알려 준다면, 그래프는 "어떤 경로로" 의존하는지를 알려 준다.

### 2.2. 입력

- 그래프는 인증서(`.axwp`)를 먼저 커널(`check_bundle`)로 검사한 뒤 만든다. 허용 정책은 `axw verify`와 같다 (표준 허용 목록과 `--allow`).
- 커널이 번들을 거부하면 그래프를 만들지 않는다. 번들 단계는 통과했으나 일부 선언이 거부되면, 수락된 선언만 노드로 두고 거부된 선언의 이름을 따로 보고한다.

### 2.3. 노드와 간선

| 노드 속성  | 정의                                                                       |
| ---------- | -------------------------------------------------------------------------- |
| `name`     | 선언의 정규 이름                                                           |
| `kind`     | `sort`, `const`, `axiom`, `theorem`                                        |
| `status`   | 커널 결과 (`ACCEPTED`, `VERIFIED`)                                          |
| `axioms`   | 정리의 의존 공리 집합 (커널이 계산한 값)                                    |
| `standard` | 표준 허용 목록의 공리이면 참 (이름과 선언 해시가 모두 일치)                 |

| 간선       | 출발 → 도착                       | 근거                                                                 |
| ---------- | --------------------------------- | -------------------------------------------------------------------- |
| `uses`     | 정리 → 정리·공리                  | 증명의 $\mathrm{Thm}$·$\mathrm{Ax}$ 노드가 참조하는 선언 (직접 참조만) |
| `mentions` | 공리·정리 → 종·상수, 상수 → 종    | 명제에 나타나는 종(양화사)과 상수(함수·술어 적용), 상수 선언의 인자·결과 종 |

- 노드는 번들의 선언 순서를, 간선은 출발 노드의 순서와 근거의 등장 순서를 따른다. 같은 간선은 한 번만 둔다.
- 증명 안의 항(예: 존재 도입의 증인)에 나타나는 상수는 `mentions`에 넣지 않는다. `mentions`는 "선언이 무엇에 관한 것인가"를 나타낸다.

### 2.4. 질의

| 질의                       | 결과                                                                           |
| -------------------------- | ------------------------------------------------------------------------------ |
| `targets(name, kind)`      | 직접 의존하는 선언 (간선 종류로 거를 수 있다)                                    |
| `dependencies(name, kind)` | 추이적으로 의존하는 모든 선언 (번들 순서)                                       |
| `dependents(name, kind)`   | 추이적으로 `name`에 의존하는 모든 선언 (번들 순서)                              |
| `why(source, target)`      | `uses` 간선만 따라 `source`에서 `target`으로 가는 가장 짧은 경로, 없으면 없음    |

- `why`의 경로가 결정적이도록, 너비 우선 탐색은 간선 순서를 따른다.

### 2.5. 명령행

```bash
axw graph FILE.axwp                          # 텍스트: 노드마다 uses·mentions 목록
axw graph FILE.axwp --format dot -o g.dot    # Graphviz DOT
axw graph FILE.axwp --format json            # JSON
axw graph FILE.axwp --why THEOREM TARGET     # uses 경로, 예: 정리 → … → classical.em
axw graph FILE.axwp --allow NAME=HASH        # 표준 외 공리 허용 (axw verify와 같음)
```

| 상황                                                     | 종료 코드 |
| -------------------------------------------------------- | --------- |
| 출력 성공, `--why`의 경로를 찾음                         | 0         |
| 커널이 번들을 거부함, `--why`의 경로가 없음              | 1         |
| 사용법 오류 (파일 없음, `--allow` 형식, `--why`의 모르는 이름) | 2         |

- **DOT:** 종은 상자, 상수는 타원, 공리는 마름모, 정리는 둥근 상자로 그린다. 표준 공리는 회색으로 채운다. `uses`는 실선, `mentions`는 점선이다. 간선은 의존하는 쪽에서 의존받는 쪽으로 향한다 (`rankdir=BT`).
- **JSON:** `{"theory", "bundle_hash", "nodes": [{name, kind, status, axioms, standard}], "edges": [{from, to, kind}], "rejected": [...]}`.

### 2.6. 예

예는 비규범적이다.

```text
$ axw graph classical.axwp
axiom    classical.em  (standard)
theorem  classical.dne  [axioms: classical.em]
    uses: classical.em
theorem  classical.peirce  [axioms: classical.em]
    uses: classical.em

$ axw graph classical.axwp --why classical.peirce classical.em
classical.peirce -> classical.em
```

### 2.7. 범위 밖

- 여러 인증서를 합친 전역 그래프, 그래프 데이터베이스 저장, 의미 기반 유사도 간선은 포함하지 않는다.
- 증명 안의 항에 나타나는 상수와, 커널이 다시 쓰기에 쓴 등식의 출처 추적은 포함하지 않는다.

## 3. Jupyter 표시

> **상태:** 확정 · 구현됨 (`axiomweave.display`, `examples/notebooks/tour.ipynb`).

### 3.1. 목적

노트북에서 증명 상태와 결과를 표로 보여 준다. 객체가 셀의 마지막 식이거나 `display(obj)`로 표시되면 Jupyter가 HTML 표현을 쓴다. 표시는 결과를 바꾸지 않으며, Jupyter나 IPython에 의존하지 않는다 (HTML 문자열만 만든다).

### 3.2. 표시하는 객체

| 객체                                   | `_repr_html_`의 내용                                                         |
| -------------------------------------- | ---------------------------------------------------------------------------- |
| `ProofContext`, `GoalView`             | 목표마다 변수·가정(이름, 종 또는 명제)과 `⊢` 목표의 표                       |
| `CheckReport`                          | 정리마다 이름, 상태, 의존 공리, 진단의 첫 줄                                 |
| `Counterexample` (interop-spec §4)     | 결과 상태, 고려한 전제, 모델의 정의역과 값, 재검산 여부                       |
| `SearchResult`, `ctx.search()`의 결과  | 이름, 인스턴스 코드, 남는 목표, 의존 공리                                    |
| `Graph` (§2)                           | 선언마다 종류, 상태, `uses`, `mentions`, 거부된 선언                          |

- `ctx.search()`는 `SearchResults`를 돌려준다. 이는 `tuple`의 하위 클래스이므로 기존의 색인·반복·비교가 그대로 동작하며, 표로 표시된다.
- 모든 문자열(이름, 명제, 진단)은 HTML로 이스케이프한다. 상태는 색으로 구분한다 (`VERIFIED`·`ACCEPTED` 녹색, `REJECTED` 빨강, `UNPROVEN` 노랑).
- 같은 객체에 대해 같은 HTML을 만든다.

### 3.3. 예제 노트북

- `examples/notebooks/tour.ipynb`는 `auto`, `ring`, `prove`로 증명한 Theory의 검사 결과, 증명 상태, 정리 검색, 반례, 의존 그래프를 보여 준다.
- 저장소에는 출력 없이 둔다 (`outputs`가 비어 있음). 테스트는 노트북의 형식(nbformat 4.5, 셀 `id`)을 확인하고, 코드 셀을 차례로 실행하여 각 결과가 표로 표시되는지 확인한다. 따라서 API가 바뀌어 노트북이 깨지면 테스트가 실패한다.
- 노트북을 열려면 Jupyter가 필요하다 (`uv run --with jupyterlab jupyter lab`). Jupyter는 프로젝트 의존성에 넣지 않는다.

### 3.4. 범위 밖

- 대화형 위젯(증명 단계 실행 버튼), 그래프 그림(SVG) 표시, 노트북 셀 단위의 증명 작성 모드는 포함하지 않는다.
