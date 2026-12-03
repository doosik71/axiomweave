# AxiomWeave 도구 명세 (Tooling Specification)

> **문서 상태:** 초안(Draft) · §2 확정 · 구현됨 (`axiomweave.knowledge.graph`, `axw graph`) · §3 확정 · 구현됨 (`axiomweave.display`) · §4 확정 · 구현됨 (`axw lsp`) · §5 확정 · 구현됨 (`axiomweave.language.latex`, `axiomweave.language.trace`)  
> 상위 문서: [specification.md](specification.md). 이 문서는 증명 결과를 보여 주고 탐색하는 도구 계층(M6: 지식 그래프, Jupyter, IDE)을 정의한다. 인증서의 의존 그래프(AxiomGraph, §2), Jupyter 표시(§3), 언어 서버(§4), 증명 과정의 수식 표시(§5)를 다룬다. 규범적 표현은 [specification.md §1.1](specification.md#11-규범적-표현)을 따른다.

## 1. 범위와 원칙

| 포함                                            | 제외 (이후 개정)                                   |
| ----------------------------------------------- | -------------------------------------------------- |
| 커널이 수락한 인증서의 의존 그래프와 질의 (§2)  | 그래프 데이터베이스 저장, 대화형 위젯, 편집기 확장 |
| Jupyter의 HTML 표시와 예제 노트북 (§3)          |                                                    |
| 표준 입출력 언어 서버와 `axw check --json` (§4) |                                                    |
| 명제의 LaTeX 표기와 증명 과정의 기록·표시 (§5)  |                                                    |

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

| 노드 속성  | 정의                                                                           |
| ---------- | ------------------------------------------------------------------------------ |
| `name`     | 선언의 정규 이름                                                               |
| `kind`     | `sort`, `const`, `axiom`, `theorem`, `definition`(L2D), `typedef`, `spec`(L4T) |
| `status`   | 커널 결과 (`ACCEPTED`, `VERIFIED`)                                             |
| `axioms`   | 정리의 의존 공리 집합 (커널이 계산한 값)                                       |
| `standard` | 표준 허용 목록의 공리이면 참 (이름과 선언 해시가 모두 일치)                    |

| 간선       | 출발 → 도착                                                        | 근거                                                                                                                                                     |
| ---------- | ------------------------------------------------------------------ | -------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `uses`     | 정리 → 정리·공리·정의·타입 정의·명세, 명세 → 정리                  | 증명의 `thm`·`ax`·`def`·`spec`·`typedef_pred`·`typedef_inj`·`typedef_lift` 노드가 참조하는 선언 (직접 참조만). 명세는 자기를 정당화하는 존재 정리를 쓴다 |
| `mentions` | 공리·정리·정의 → 종·상수, 상수·정의·명세 → 종, 타입 정의 → 종·상수 | 명제에 나타나는 종(양화사)과 상수(함수·술어 적용), 선언의 인자·결과 종, 타입 정의의 바탕 타입과 술어. `T.rep`은 타입 정의 `T`를 가리킨다                 |

- 노드는 번들의 선언 순서를, 간선은 출발 노드의 순서와 근거의 등장 순서를 따른다. 같은 간선과 자기 자신으로의 간선은 두지 않는다.
- `--format dot`의 노드 모양은 종 `box`, 상수 `ellipse`, 공리 `diamond`, 정리 둥근 `box`, 정의 `octagon`, 타입 정의 `box3d`, 명세 `hexagon`이다.
- 증명 안의 항(예: 존재 도입의 증인)에 나타나는 상수는 `mentions`에 넣지 않는다. `mentions`는 "선언이 무엇에 관한 것인가"를 나타낸다.

### 2.4. 질의

| 질의                       | 결과                                                                          |
| -------------------------- | ----------------------------------------------------------------------------- |
| `targets(name, kind)`      | 직접 의존하는 선언 (간선 종류로 거를 수 있다)                                 |
| `dependencies(name, kind)` | 추이적으로 의존하는 모든 선언 (번들 순서)                                     |
| `dependents(name, kind)`   | 추이적으로 `name`에 의존하는 모든 선언 (번들 순서)                            |
| `why(source, target)`      | `uses` 간선만 따라 `source`에서 `target`으로 가는 가장 짧은 경로, 없으면 없음 |

- `why`의 경로가 결정적이도록, 너비 우선 탐색은 간선 순서를 따른다.

### 2.5. 명령행

```bash
axw graph FILE.axwp                          # 텍스트: 노드마다 uses·mentions 목록
axw graph FILE.axwp --format dot -o g.dot    # Graphviz DOT
axw graph FILE.axwp --format json            # JSON
axw graph FILE.axwp --why THEOREM TARGET     # uses 경로, 예: 정리 → … → classical.em
axw graph FILE.axwp --allow NAME=HASH        # 표준 외 공리 허용 (axw verify와 같음)
axw graph FILE.axwp --policy extensional    # 외연 정책 (hol.funext, hol.propext 허용)
```

| 상황                                                           | 종료 코드 |
| -------------------------------------------------------------- | --------- |
| 출력 성공, `--why`의 경로를 찾음                               | 0         |
| 커널이 번들을 거부함, `--why`의 경로가 없음                    | 1         |
| 사용법 오류 (파일 없음, `--allow` 형식, `--why`의 모르는 이름) | 2         |

- **DOT:** 종은 상자, 상수는 타원, 공리는 마름모, 정리는 둥근 상자, 정의는 팔각형, 타입 정의는 입체 상자, 명세는 육각형으로 그린다 (§2.3). 표준 공리는 회색으로 채운다. `uses`는 실선, `mentions`는 점선이다. 간선은 의존하는 쪽에서 의존받는 쪽으로 향한다 (`rankdir=BT`).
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

| 객체                                  | `_repr_html_`의 내용                                                                    |
| ------------------------------------- | --------------------------------------------------------------------------------------- |
| `ProofContext`, `GoalView`            | 목표마다 변수·가정(이름, 종 또는 명제)과 `⊢` 목표의 표                                  |
| `CheckReport`                         | 정리마다 이름, 상태, 의존 공리, 진단의 첫 줄. 거부된 선언(`rejected`)은 그 뒤에 한 줄씩 |
| `Counterexample` (interop-spec §4)    | 결과 상태, 고려한 전제, 모델의 정의역과 값, 재검산 여부                                 |
| `SearchResult`, `ctx.search()`의 결과 | 이름, 인스턴스 코드, 남는 목표, 의존 공리                                               |
| `Graph` (§2)                          | 선언마다 종류, 상태, `uses`, `mentions`, 거부된 선언                                    |

- `ctx.search()`는 `SearchResults`를 돌려준다. 이는 `tuple`의 하위 클래스이므로 기존의 색인·반복·비교가 그대로 동작하며, 표로 표시된다.
- 모든 문자열(이름, 명제, 진단)은 HTML로 이스케이프한다. 상태는 색으로 구분한다 (`VERIFIED`·`ACCEPTED` 녹색, `REJECTED` 빨강, `UNPROVEN` 노랑).
- 같은 객체에 대해 같은 HTML을 만든다.

### 3.3. 예제 노트북

- `examples/notebooks/tour.ipynb`는 `auto`, `ring`, `prove`로 증명한 Theory의 검사 결과, 증명 상태, 정리 검색, 반례, 의존 그래프를 보여 준다.
- 저장소에는 출력 없이 둔다 (`outputs`가 비어 있음). 테스트는 노트북의 형식(nbformat 4.5, 셀 `id`)을 확인하고, 코드 셀을 차례로 실행하여 각 결과가 표로 표시되는지 확인한다. 따라서 API가 바뀌어 노트북이 깨지면 테스트가 실패한다.
- 노트북을 열려면 Jupyter가 필요하다 (`uv run jupyter lab`). Jupyter는 개발 의존성 그룹 `dev`에만 있고, 패키지의 필수·선택 의존성에는 넣지 않는다.

### 3.4. 범위 밖

- 대화형 위젯(증명 단계 실행 버튼), 그래프 그림(SVG) 표시, 노트북 셀 단위의 증명 작성 모드는 포함하지 않는다.
- 이 절의 표는 명제를 유니코드 평문으로 보인다. 수식(LaTeX) 표기와 증명 과정의 표시는 §5에서 다룬다.

## 4. 언어 서버 (LSP)

> **상태:** 확정 · 구현됨 (`axiomweave.interfaces.lsp`, `axw lsp`, `axw check --json`).

### 4.1. 목적과 지위

편집기에서 증명 파일을 저장하면 검증 결과가 해당 줄에 진단으로 표시되고, 그 줄에 마우스를 올리면 증명 상태(목표)나 정리의 상태가 표시된다. 서버는 [Language Server Protocol](https://microsoft.github.io/language-server-protocol/)의 일부만 구현한다.

- 서버는 표준 라이브러리만 쓴다 (외부 의존성 없음). 필요한 메시지가 적고, 의존성을 늘리지 않기 위해서이다.
- 사용자 Python 코드는 서버 프로세스 안에서 실행하지 않는다. 검사는 매번 자식 프로세스의 `axw check --json`으로 한다 (§4.3). 따라서 사용자 코드의 상태가 서버에 남지 않으며, 검사 결과는 명령행과 같다.

### 4.2. 프로토콜

전송은 표준 입출력의 `Content-Length` 헤더와 JSON-RPC 2.0이다.

| 메시지                            | 동작                                                                                                    |
| --------------------------------- | ------------------------------------------------------------------------------------------------------- |
| `initialize`                      | 능력: 문서 열기·닫기와 저장 알림(`textDocumentSync`: `openClose`, `change: 0`, `save`), `hoverProvider` |
| `textDocument/didOpen`, `didSave` | `.py` 파일이면 디스크의 파일을 검사하고 `textDocument/publishDiagnostics`를 보낸다                      |
| `textDocument/didClose`           | 그 문서의 진단을 지운다                                                                                 |
| `textDocument/hover`              | 그 줄의 표시 내용(§4.4), 없으면 `null`                                                                  |
| `shutdown`, `exit`                | `shutdown` 뒤의 `exit`이면 종료 코드 0, 그렇지 않으면 1                                                 |
| 그 밖의 요청                      | 오류 `-32601` (MethodNotFound). `initialize` 전의 요청은 `-32002`. 그 밖의 알림은 무시                  |

- 검사는 저장된 파일을 대상으로 하며, 편집 중인(저장하지 않은) 내용은 검사하지 않는다 (`change: 0`).
- 문서 URI는 `file:` 스킴만 검사한다 (`untitled:`, `git:` 등은 무시). 퍼센트 인코딩을 풀고, Windows에서는 VS Code가 보내는 `file:///d%3A/...`의 드라이브와 UNC 경로(`file://server/share/...`)를 처리한다.
- 헤더나 본문을 읽을 수 없는 메시지(음수·숫자가 아닌 `Content-Length`, 잘못된 JSON)에는 `-32700`(ParseError)으로, 처리 중 예외가 난 요청에는 `-32603`(InternalError)으로 답하고 다음 메시지를 계속 처리한다. `shutdown` 뒤의 요청에는 `-32600`(InvalidRequest)으로 답한다 (`exit`만 받는다).
- `axw lsp --policy extensional`은 검사에 `axw check --policy extensional`을 쓴다 (기본값 `standard`). `hol`이나 `num.*`을 가져오는 파일에 필요하다.
- 서버는 열거나 저장한 파일을 자식 프로세스에서 실행한다 (§4.1). 신뢰하지 않는 작업 공간에서는 서버를 켜지 않는다.
- 한 번의 검사에는 120초의 시간 제한이 있다. 넘으면 그 사실을 진단으로 보고한다.

### 4.3. `axw check --json`

`axw check FILE.py --json`은 검사 결과를 JSON 한 줄로 표준 출력에 쓴다. 종료 코드는 `axw check`와 같다 ([language-spec.md §8](language-spec.md#8-인증서와-명령행)).

```json
{"file": "...", "error": null,
 "theories": [{"theory": "demo", "ok": false,
   "theorems": [{"name": "demo.t", "status": "REJECTED", "axioms": [],
                 "file": "/abs/proofs.py", "line": 10,
                 "diagnostics": [{"stage": "elaboration", "message": "...", "code": null,
                                  "file": "/abs/proofs.py", "line": 14, "goals": "goal 1/1 ..."}]}],
   "rejected": [{"name": "demo.bad", "kind": "const", "stage": "kernel",
                 "message": "...", "code": "E_DEFINITION"}]}]}
```

- 정리의 `file`, `line`은 정리를 선언한 함수의 위치이다 (데코레이터가 있으면 첫 데코레이터의 줄). 이를 위해 `Theorem` 핸들은 `source`(파일, 줄)를 기록한다.
- 진단의 `file`, `line`은 Elaboration 오류가 난 증명 코드의 위치이다 (`Diagnostic.location`). 커널·환경 단계의 진단에는 없다.
- `rejected`는 `CheckReport.rejected`이다 (language-spec §5.6): 커널이 거부한 정리 아닌 선언과 거부된 번들(종류 `bundle`). 선언 위치는 기록하지 않는다.
- 파일을 가져오는 중 예외가 나면 `error`에 메시지와, 그 파일 안에서 예외가 난 줄을 둔다.
- 사용자 코드가 표준 출력에 쓴 내용(예: `print(ctx)`)은 표준 오류로 보낸다. 표준 출력에는 JSON 한 줄만 나온다.
- 같은 Theory가 파일의 두 이름에 묶여 있어도 한 번만 검사하고 보고한다.

### 4.4. 진단과 표시 내용

| 결과                                        | 진단 위치                 | 심각도  | 표시 내용(hover)           |
| ------------------------------------------- | ------------------------- | ------- | -------------------------- |
| 파일 가져오기 오류                          | 예외가 난 줄 (없으면 1행) | Error   | 오류 메시지                |
| Elaboration 오류 (같은 파일의 위치가 있음)  | 오류가 난 증명 코드의 줄  | Error   | 정리 상태와 목표 상태      |
| 커널·환경 단계 오류                         | 정리 선언 줄              | Error   | 정리 상태                  |
| 정리 아닌 선언이나 번들의 거부 (`rejected`) | 1행                       | Error   | 선언 이름과 종류           |
| 증명이 닫히지 않은 `UNPROVEN`               | 오류가 난 줄 또는 선언 줄 | Warning | 정리 상태와 목표 상태      |
| 증명이 없는 `UNPROVEN`                      | 정리 선언 줄              | Warning | 정리 상태                  |
| `VERIFIED`                                  | (진단 없음)               | —       | 선언 줄에 상태와 의존 공리 |

- 가져온 Theory의 정리(다른 파일에 선언됨)는 진단이 없으면 표시하지 않는다. 진단이 있으면 그 줄 번호는 다른 파일의 것이므로 1행에 표시한다.
- 진단 메시지는 `정리 이름: [단계] 오류 코드 메시지`이고, 목표 상태가 있으면 다음 줄부터 덧붙인다.

### 4.5. 편집기 설정

`axw lsp`를 표준 입출력 언어 서버로 실행하도록 편집기를 설정한다. 이 저장소는 편집기 확장을 제공하지 않는다. 예 (비규범):

```lua
-- Neovim (nvim-lspconfig 없이)
vim.lsp.start({ name = "axiomweave", cmd = { "uv", "run", "axw", "lsp" },
                root_dir = vim.fs.root(0, "pyproject.toml") })
```

- VS Code에서는 임의의 언어 서버를 실행하는 일반 LSP 클라이언트 확장으로 `uv run axw lsp`를 Python 파일에 연결한다.

### 4.6. 범위 밖

- 저장하지 않은 내용의 검사, 증분 검사, 완성(completion), 정의로 이동, 증명 단계별 목표 표시(커서 위치의 목표)는 포함하지 않는다.
- VS Code 등 편집기 전용 확장은 포함하지 않는다.

## 5. 증명 과정의 수식 표시

> **상태:** 확정 · 구현됨 (`axiomweave.display.latex`, `formula`, `axiomweave.language.latex`, `axiomweave.language.trace`, `notation.typeset`, `Theory.check(trace=True)`).

### 5.1. 목적과 지위

튜토리얼 노트북에서 정리와 증명 과정을 사람이 읽는 수식으로 보여 준다. 두 가지를 더한다.

1. **명제와 항의 LaTeX 표기** (§5.2–§5.4): 수 표기([language-spec.md §23.1](language-spec.md#23-수-표기와-자동화-m12f))와 표시 등록(§5.3)으로 약어, 비교, 수 리터럴을 접어서 보인다. 예를 들어 실수의 `x < y`는 펼친 정의(`∃q:Rat. …`) 대신 $x < y$로 보인다.
2. **증명 과정의 기록과 표시** (§5.5–§5.6): `thy.check(trace=True)`가 증명 스크립트의 전술마다 적용 전후의 목표를 기록하고, 노트북은 이를 단계 목록으로 보인다.

- 둘 다 비신뢰 표시 계층이다 (§1 원칙 1). 커널, 인증서, 선언 해시, 검증 상태를 바꾸지 않는다. 증명 과정은 Elaboration 중의 관찰이며 커널이 검사하지 않는다. 증명의 정당성은 여전히 인증서가 보증한다.
- 증명 과정은 Python 증명 코드를 실행하는 `check` 중에 얻으므로 §1 원칙 2(입력은 인증서)의 예외이다. 기록은 `check`가 원래 하는 실행을 관찰할 뿐이며, 증명 코드를 따로 다시 실행하지 않는다.
- 출력은 결정적이다 (§1 원칙 3). 같은 명제, 같은 등록, 같은 증명 스크립트에 대해 같은 문자열을 낸다. Jupyter, IPython, MathJax에 의존하지 않고 문자열만 만든다.

### 5.2. 공개 API

| API                                                               | 내용                                                                                               |
| ----------------------------------------------------------------- | -------------------------------------------------------------------------------------------------- |
| `axiomweave.display.latex(x) -> str`                              | `Prop`, `Term`, `Sort`, `GoalView`, `Fact`의 LaTeX 문자열 (수식 구분 기호 `$` 없음)                |
| `axiomweave.display.formula(x)`                                   | 위 객체와 `ProofContext`를 감싸 Markdown 수식으로 보이는 표시 객체 (`_repr_markdown_`)             |
| `Prop._repr_latex_`, `Term._repr_latex_`                          | `$` + `latex(x)` + `$`. 셀의 마지막 식이 명제나 항이면 수식으로 보인다                             |
| `axiomweave.language.notation.typeset(target, template, args=())` | 종, 상수, 약어의 LaTeX 틀을 등록한다 (§5.3)                                                        |
| `Theory.check(..., trace=False)`                                  | `trace=True`이면 이 Theory에서 선언한 정리마다 증명 과정을 기록한다 (§5.5). 기본값은 기록하지 않음 |
| `TheoremResult.trace: ProofTrace \| None`                         | 기록한 증명 과정. 기록하지 않았거나 증명 함수가 없으면 `None`                                      |
| `CheckReport.trace(theorem) -> ProofTrace`                        | 정리 핸들이나 정규 이름으로 증명 과정을 찾는다. 기록이 없으면 `KeyError`                           |
| `ProofTrace`, `ProofStep`, `DerivedFact`                          | 증명 과정, 그 한 단계, 단계가 쓴 사실 (§5.5). `_repr_markdown_`(§5.6)과 `__str__`(유니코드 평문)   |

- `TheoremResult.trace`는 마지막 필드로 더하며 기본값은 `None`이다. 기존 필드와 생성 방식은 바뀌지 않는다.
- 기존 객체의 `_repr_html_`(§3)은 그대로 둔다. HTML 출력 안의 수식은 프런트엔드에 따라(예: VS Code 노트북) 그려지지 않으므로, 수식은 Markdown(`text/markdown`)과 LaTeX(`text/latex`) 출력으로만 낸다. §3의 객체를 수식으로 보려면 `formula(ctx)`처럼 감싼다. JupyterLab, Jupyter Notebook, VS Code는 Markdown 출력의 `$…$`, `$$…$$`를 수식으로 그린다.
- `latex`는 모르는 객체에 `TypeError`를 낸다.

### 5.3. 표시 등록 (`typeset`)

```python
typeset(target, template, args=())
```

| `target`                                | 접는 대상             | 예                                                             |
| --------------------------------------- | --------------------- | -------------------------------------------------------------- |
| 종(`Sort`)                              | 종의 기호             | `typeset(Real, r"\mathbb{R}")`                                 |
| 상수(함수 상수, 술어 상수, 정의된 상수) | 그 상수의 적용        | `typeset(RE.sqrt, r"\sqrt{#1}")`, `typeset(fact, r"#1!")`      |
| 약어(명제나 항을 돌려주는 Python 함수)  | 약어를 펼친 명제나 항 | `typeset(AN.tends, r"#1 \to #2", args=(Fun(Nat, Real), Real))` |

- 틀의 `#k`는 k번째 인자의 표기이다 ($1 \le k \le$ 인자 수). `#0`이나 인자 수를 넘는 `#k`는 등록할 때 `AxwTypeError`이다 (종은 인자가 없다). 괄호는 자리에 따라 정한다.
  - 구분 기호 사이(`{#k}`, `(#k, …)`, `[…]`, `\lvert #k \rvert`, `\lfloor`·`\lceil`·`\langle`의 짝)이면 싸지 않는다.
  - 양쪽이 공백이나 틀의 끝이면, 틀의 연산보다 느슨할 때 싼다. 명제 틀에서는 `+`보다 느슨한 것(관계 이하), 항 틀에서는 `\cdot`보다 느슨한 것이다 (예: `a \mid m + n`, `(a + b) \bmod c`).
  - 그 밖(`#1!`, `#1^{-1}`처럼 기호가 붙은 자리)이면 원자가 아닐 때 싼다. 위첨자나 끝의 `!`를 만드는 항 틀(`#1^{-1}`, `#1^{#2}`, `#1!`)의 결과는 원자가 아니므로, 그런 자리에서는 싼다: $(x^{-1})^{-1}$, $(n^{m})^{k}$, $(n!)!$.
- `#k(x)`의 인자가 λ항 `λv. t`이면 `t`의 `v`를 `x`로 바꾸어 보인다 (예: `tends(λk. s(k) + t(k), L)` → $\lim_{n \to \infty} (s(n) + t(n)) = L$). `t`에 `x`라는 다른 자유 변수가 있으면 바꾸지 않는다.
- 약어는 `args`의 종으로 만든 변수에 약어를 적용해 틀을 만들고, 명제나 항이 그 틀에 맞으면 접는다. 맞춘 인자로 약어를 다시 펼친 결과가 원래 명제와 구조적으로 같을 때만 접는다. 이는 비교의 인식(`notation.comparison`, language-spec §23.1)과 같은 방법이다.
- 상수와 약어의 틀이 만든 표기는 명제이면 관계(§5.4의 비교와 같은 우선순위)로, 항이면 원자로 다룬다.
- 등록은 표시에만 쓰인다. 커널, 증명, 표기의 연산(`+`, `<` 등)에는 영향이 없다. 같은 `target`을 다시 등록하면 나중 등록이 이긴다. 약어는 등록 순서대로 맞추어 보고, 처음 맞는 것을 쓴다.
- 라이브러리는 모듈을 가져올 때 등록한다. 사용자도 자기 정의와 약어를 등록할 수 있다.

라이브러리는 다음을 등록한다.

| 라이브러리                                        | 등록                                                                                                                                                                                |
| ------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `arith` (`peano`)                                 | `Nat` $\mathbb{N}$                                                                                                                                                                  |
| `arith.divisibility`, `arith.prime`, `arith.gcd`  | `dvd` $a \mid b$, `prime` $\operatorname{prime}(p)$, `gcd` $\gcd(a, b)$, `coprime` $\gcd(a, b) = 1$                                                                                 |
| `arith.mod`, `arith.congruence`, `arith.function` | `sub` $a \mathbin{\dot{-}} b$, `mod` $a \bmod b$, `div` $\lfloor a / b \rfloor$, `cong` $a \equiv b \pmod{n}$, `fact` $n!$, `pow` $a^{n}$                                           |
| `num.int`, `num.rat`                              | `Int` $\mathbb{Z}$, `Rat` $\mathbb{Q}$, `inv` $x^{-1}$, `div` $a \cdot b^{-1}$                                                                                                      |
| `num.real`                                        | `Real` $\mathbb{R}$, `inv` $x^{-1}$, `div` $a \cdot b^{-1}$, `sqrt` $\sqrt{x}$, `of_rat` (변환을 드러내지 않고 유리수 값으로 보임)                                                  |
| `num.analysis`                                    | `abs` $\lvert x \rvert$, `tends` $\lim_{n \to \infty} a(n) = L$, `cauchy` $\operatorname{Cauchy}(a)$, `continuous_at` $\lim_{y \to c} f(y) = f(c)$, `continuous_on` $f \in C[a, b]$ |

나눗셈 `div(a, b)`는 정의대로 $a \cdot b^{-1}$로 보인다. 분수로 접으면 역원 법칙 $a \cdot a^{-1} = 1$이 $\frac{a}{a} = 1$로 보여 본문의 설명과 어긋나기 때문이다.

### 5.4. LaTeX 표기 규칙

명제와 항은 바깥에서 안으로 다음 순서로 표기한다. 먼저 등록된 약어(§5.3)를 맞추어 보고, 다음으로 비교(language-spec §23.1)를 인식하고, 다음으로 수 표기의 보기(`NumberSystem.view`)와 등록된 상수를 쓴다. 어느 것에도 맞지 않으면 구조 그대로 표기한다.

| 대상                      | 표기                                                                                                                                                                                                   |
| ------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| 거짓, 참                  | `\bot`, `\top` (`⊥ → ⊥`)                                                                                                                                                                               |
| `A → ⊥`                   | `\neg A`. `A`가 등식이면 `a \ne b`                                                                                                                                                                     |
| `(A → B) ∧ (B → A)`       | `A \leftrightarrow B`                                                                                                                                                                                  |
| `∧`, `∨`, `→`             | `\land`, `\lor`, `\to`                                                                                                                                                                                 |
| `∀`, `∃`                  | `\forall x, y \in \mathbb{R}.\ ` (연속한 같은 양화사와 같은 종은 묶는다). 종에 등록 기호가 없으면 `x : S`                                                                                              |
| 등식                      | `a = b`                                                                                                                                                                                                |
| 비교 `lt`, `le`           | `a < b`, `a \le b`                                                                                                                                                                                     |
| 수 연산                   | `a + b`, `a - b` (`a + (-b)`), `a \cdot b`, `-a`                                                                                                                                                       |
| 수 리터럴                 | 정수 `3`, `-3`. 유리수 `\frac{1}{2}`, `-\frac{1}{2}`. `Nat`의 $\mathrm{succ}^n(0)$은 `n`                                                                                                               |
| 등록된 상수와 약어        | 틀 (§5.3)                                                                                                                                                                                              |
| 등록되지 않은 상수의 적용 | `\operatorname{name}(a, b)` (짧은 이름)                                                                                                                                                                |
| 변수의 적용, λ            | `f(a)`, `\lambda x.\, t`                                                                                                                                                                               |
| 종                        | 등록 기호, 함수 종 `A \to B`, 그 밖은 `\mathrm{name}`                                                                                                                                                  |
| 변수와 가정 이름          | 끝의 숫자는 아래 첨자 (`x0` → `x_{0}`, `h12` → `h_{12}`, `r1_2` → `r_{1,2}`). 그리스 문자 이름은 기호 (`eps`, `epsilon` → `\varepsilon`, `delta` → `\delta`). 그 밖의 두 글자 이상 이름은 `\mathit{…}` |

- 우선순위는 낮은 것부터 양화사, `\leftrightarrow`, `\to`(오른쪽 결합), `\lor`, `\land`, `\neg`, 관계(`=`, `<`, `\le`, `\ne`, 등록된 명제 틀), `+`·`-`(왼쪽 결합), `\cdot`(왼쪽 결합), 단항 `-`, 위첨자·끝 `!`의 항 틀, 원자(변수, 리터럴, 적용, 그 밖의 등록된 항 틀)이다. 우선순위가 낮은 부분식은 괄호로 싼다. 양화사의 몸체는 가능한 한 오른쪽 끝까지 이어진다.
- `\neg`의 피연산자는 관계 이하이면 싸고(`\neg (x < y)`), 다시 `\neg`이면 싸지 않는다(`\neg \neg P`). `\leftrightarrow`는 `\to`보다 느슨하므로 `P \to (Q \leftrightarrow R)`이다.
- 뺄셈의 오른쪽은 `+`·`-` 이하이거나 단항 `-`이면 싼다: $x - (y + z)$, $x - (-y)$, $x - y \cdot z$.
- 같은 `\land`나 `\lor`가 오른쪽에 겹치면 현재 평문 표기(`Prop.__str__`)와 같이 괄호로 싼다.
- 수 리터럴은 수 표기의 보기가 상수로 읽는 항(`Int(3)`, `Rat` 분수)과, 정수 `n`에 대해 표기가 만드는 항(`literal(n)`, 0과 1의 이진 전개)과 정확히 같은 항만 접는다. 따라서 `Real(2) + Real(3)`은 $2 + 3$, `Rat(1, 2) + Rat(1, 3)`은 $\frac{1}{2} + \frac{1}{3}$이며 $5$, $\frac{5}{6}$으로 보이지 않는다. 오른쪽 피연산자가 음수 리터럴인 덧셈은 뺄셈으로 보인다 ($x + (-3)$ → $x - 3$). `Nat`의 `succ(t)`는 $t + 1$이다.
- 접기는 표시만 바꾼다. 접을 수 없는 명제(예: 약어를 일부만 펼친 명제)는 펼친 대로 보인다.

### 5.5. 증명 과정의 기록

`thy.check(trace=True)`는 이 Theory에서 선언한 정리(가져온 Theory의 정리는 제외)마다 증명 함수가 받은 `ProofContext`에 대한 호출을 기록한다. `trace=False`(기본값)이면 기록하지 않으며 비용도 없다.

**단계.** 증명 함수가 그 `ProofContext`에 직접 호출한, 목표를 바꾸는 전술 하나가 한 단계이다.

| 구분                      | 메서드                                                                                                                                                                                                                                             |
| ------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 단계로 기록 (목표를 바꿈) | `intro`, `split`, `left`, `right`, `cases`, `exfalso`, `apply`, `exact`, `assumption`, `have`, `exists`, `obtain`, `rfl`, `rewrite`, `induction`, `funext`, `propext`, `auto`, `prove`, `ring`, `linarith`, `norm_num`, `decide`, `interval_cases` |
| 사실로 기록 (사실을 만듦) | `thm`, `spec`, `mp`, `and_intro`, `and_left`, `and_right`, `or_inl`, `or_inr`, `absurd`, `refl`, `symm`, `trans`, `congr`, `subst`, `lift`, `ring_eq`, `eval_num`                                                                                  |
| 기록하지 않음             | `goals`, `finish`, `focus`, `search`, `counterexample`                                                                                                                                                                                             |

- 자동 전술(`auto`, `prove`, `ring`, `linarith` 등)은 한 단계이다. 그 안에서 일어나는 호출은 기록하지 않는다.
- 사실을 만드는 호출은 단계가 아니다. 단계가 사실을 인자로 쓰면, 그 사실과 그 사실을 만드는 데 쓰인 기록된 사실들 중 아직 어느 단계에도 나열되지 않은 것을 만든 순서대로 그 단계의 `facts`에 나열한다. 각 사실에는 `단계.순번` 꼴의 표지(`6.1`, `6.2`, …)가 붙고, 이후 인자에서는 `(6.2)`처럼 표지로 가리킨다. 한 사실은 한 번만 나열된다.
- 가정에서 온 사실은 가정 이름(`h1`)으로, `thm`의 인자는 선언의 짧은 이름(`add_zero`)으로, 쓰는 단계보다 먼저 기록되지 않은 사실은 `…`로 보인다. `congr`의 문맥과 `subst`의 `motive` 같은 (변수, 식) 쌍은 $z \mapsto t$로 보인다.
- `focus` 안의 단계도 차례대로 이어서 기록한다.

```python
@dataclass(frozen=True)
class ProofStep:
    index: int                        # 1부터
    tactic: str                       # 메서드 이름, 예: "intro"
    arguments: tuple[Argument, ...]   # 항·명제·(변수, 식) 쌍은 그대로, 사실은 표지나 가정 이름, 그 밖은 repr
    line: int | None                  # 증명 함수 파일에서의 호출 줄
    before: GoalView | None           # 전술이 작용한 목표 (현재 목표, 목표가 없었으면 None)
    after: tuple[GoalView, ...]       # 전술 뒤의 열린 목표 전체 (현재 목표가 먼저)
    error: str | None = None          # 이 단계에서 예외가 났으면 그 메시지
    facts: tuple[DerivedFact, ...] = ()  # 이 단계가 쓴 사실 중 처음 나열되는 것

@dataclass(frozen=True)
class DerivedFact:
    label: str                        # "6.2": 단계 6 아래의 둘째 사실
    rule: str                         # 만든 메서드, 예: "spec"
    arguments: tuple[Argument, ...]
    prop: Prop                        # 그 사실이 증명한 명제

@dataclass(frozen=True)
class ProofTrace:
    theorem: str                      # 정규 이름
    statement: Prop
    status: Status                    # 그 정리의 최종 상태
    steps: tuple[ProofStep, ...]
```

- 전술이 예외를 내면 그 호출이 마지막 단계가 되고 `error`에 메시지가 남는다 (`REJECTED`). 사실을 만드는 호출이 예외를 내도 그 호출을 실패한 단계로 남긴다. 증명이 열린 목표를 남긴 채 끝나면 마지막 단계의 `after`가 그 목표들이다 (`UNPROVEN`).
- 커널 단계에서 거부된 정리(`REJECTED`)도 기록은 남는다. 상태는 `status`로 구분한다.
- 기록은 목표 객체의 참조만 모으므로(명제는 불변) 메모리 비용은 단계 수에 비례한다.
- `ProofContext`의 전술은 기록기를 거치도록 감싸여 있다. 기록기가 없으면(`trace=False`) 속성 하나를 확인하고 원래 메서드를 부른다.

### 5.6. 노트북 표시

`ProofTrace._repr_markdown_`은 다음 형태의 Markdown을 낸다.

1. 머리: 정리 이름(코드), 상태, 그리고 정리의 명제를 블록 수식(`$$…$$`)으로 보인다.
2. 단계마다 번호 목록의 한 항목: 전술 이름(코드)과 인자, `line N`을 보이고, 그 뒤에 결과를 보인다. 인자 중 항과 명제는 인라인 수식(`$…$`)으로, 사실의 표지와 그 밖의 값은 코드로 보인다 (예: `exact` `(6.13)`, `exists` $\frac{1}{2}$).
   - `facts`가 있으면 단계 아래에 `- (6.2) `spec` `(6.1)` $a$: $a \ne 0 \to a \cdot a^{-1} = 1$` 꼴의 목록으로 보인다 (표지, 호출, 그 사실의 명제).
   - 목표 수가 줄고 새 목표가 없으면 `closes the goal`을 덧붙인다.
   - 새로 생긴 목표마다 블록 수식 `가정들 \vdash 목표`를 보인다. 가정은 `before`에 없던 것만 보인다. 새 변수는 `x \in \mathbb{R}`, 새 가정은 `h_{1} : x < y` 꼴이며 `,\ `로 잇는다.
   - `error`가 있으면 `failed:`와 메시지를 보인다.
3. 끝: 열린 목표가 없으면 `proof complete`, 있으면 `open goals:`와 남은 목표(모든 가정 포함)를, 실패한 단계에서 멈추었으면 `the proof stopped at a failed step`을 보인다.

표시 문구는 §3의 표처럼 영어이다 (`goal 1/2`, `no goals`).

`__str__`은 같은 구조를 유니코드 평문으로 보인다. `repr`은 `<ProofTrace 이름: N steps, 상태>`이다 (노트북의 `text/plain` 출력). `formula(ctx)`는 `ProofContext`의 열린 목표를 목표마다 블록 수식으로 보인다 (모든 가정 포함).

### 5.7. 예 (비규범)

```python
from axiomweave.display import latex

x, y = Var("x", Real), Var("y", Real)

@thy.theorem
def step_up() -> Prop:
    return ForAll([x, y], Implies(x < y, x < y + 1))

@thy.proof(step_up)
def _(ctx: ProofContext) -> None:
    ctx.intro()
    ctx.intro()
    ctx.intro()
    ctx.linarith()

report = thy.check(trace=True)
latex(step_up.statement)   # '\forall x, y \in \mathbb{R}.\ x < y \to x < y + 1'
report.trace(step_up)      # 셀의 마지막 식: 아래 Markdown으로 표시된다
```

```markdown
**`demo.step_up`** · VERIFIED

$$\forall x, y \in \mathbb{R}.\ x < y \to x < y + 1$$

1. `intro` · line 9

   $$x \in \mathbb{R} \vdash \forall y \in \mathbb{R}.\ x < y \to x < y + 1$$

2. `intro` · line 10

   $$y \in \mathbb{R} \vdash x < y \to x < y + 1$$

3. `intro` · line 11

   $$h_{1} : x < y \vdash x < y + 1$$

4. `linarith` · line 12 · closes the goal

proof complete
```

### 5.8. 검사

- `latex`는 논리 연결사, 양화사 묶기, 비교, 수 연산, 리터럴, 등록된 상수와 약어, 괄호 규칙, 이름 규칙마다 기대 문자열을 비교하는 단위 테스트로 확인한다 (`tests/unit/test_latex.py`).
- 증명 과정은 수동 증명, 자동 전술, 실패한 전술, 열린 목표가 남는 증명에 대해 단계 수, 전술 이름, 목표, 상태를 확인한다. `trace=False`이면 모든 `TheoremResult.trace`가 `None`이고 검사 결과와 인증서가 `trace=True`일 때와 같음을 확인한다 (`tests/unit/test_trace.py`).

### 5.9. 범위 밖

- 자연 연역 증명 트리나 인증서의 규칙 단위 표시, 자동 전술 내부 단계의 표시는 포함하지 않는다.
- HTML 표(§3) 안의 수식, PDF·이미지 내보내기, 명령행(`axw check`)과 언어 서버(§4)의 단계 표시는 포함하지 않는다.
- 긴 수식의 줄바꿈은 프런트엔드에 맡긴다.
