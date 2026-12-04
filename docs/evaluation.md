# AxiomWeave 구현 점검 및 개선 방향 (Evaluation Report)

> **점검 일시:** 2026-12-02  
> **점검 기준:** `HEAD` `856abf9` (v0.7.0 + M12 진행분, 총 72개 소스 파일 / 33,037 LOC)  
> **점검 환경:** Windows, Python 3.12 (`uv`), SymPy·Z3 설치, Lean 4 툴체인 미설치  
> **참고:** 점검 시점의 워킹 트리에 LaTeX 표시·증명 추적 관련 미커밋 작업(`language/latex.py`, `language/trace.py`, `display.py`, `notation.py` 등)이 진행 중이었다. 본 문서는 커밋된 구현(`856abf9`)에서 확인된 사실을 기준으로 정리하며, 미커밋 파일에 대한 소견은 별도로 구분하여 표기한다.

---

## 1. 총평 및 강점

### 1.1. 신뢰 기반(TCB)과 논리 설계
- **최소 신뢰 커널 유지:** 전체 33,037 LOC 중 신뢰 커널([`src/axiomweave/kernel/`](../src/axiomweave/kernel/__init__.py))이 **2,371 LOC(6개 파일)** 로 작게 유지되며, 표준 라이브러리 외 의존이 없음을 AST 테스트([`tests/unit/test_kernel_boundary.py`](../tests/unit/test_kernel_boundary.py))로 강제한다.
  - `certificate.py` 988 LOC · `rules.py` 833 LOC · `checker.py` 354 LOC · `axioms.py` 117 LOC · `errors.py` 40 LOC · `__init__.py` 39 LOC
- **건전성 감사 결과:** L0–L4T의 추론 규칙, 해시콘싱(`PropTable`), de Bruijn 유전 대입, L4T의 보존성 조건 D8–D11 및 변이 시험([`tests/soundness/test_kernel_l4t.py`](../tests/soundness/test_kernel_l4t.py))을 점검한 결과 **커널의 논리적 건전성(soundness)을 깨뜨리는 결함은 발견되지 않았다.**
- **선택 공리 없는 수 체계·해석학 구성:** `typedef`의 승계 법칙(T4)과 닫힌 `spec`만으로 `Int`, `Rat`, `Real`, 기초 해석학(`num.analysis`)을 새 공리 없이 구성하고, `hol.funext`·`hol.propext`·`classical.em` 의존성을 정확히 추적한다.

### 1.2. 실행 검증 결과

| 검사 항목               | 명령                                                        | 결과                                | 비고                                                    |
| ----------------------- | ----------------------------------------------------------- | ----------------------------------- | ------------------------------------------------------- |
| 단위·통합·건전성 테스트 | `uv run pytest -q`                                          | **727 passed, 20 skipped** (6m 34s) | 20 skipped는 Lean 4 툴체인 등 환경 의존 테스트          |
| 벤치마크 참조 증명      | `uv run axw bench --check-references`                       | **75/75 verified**                  | 정상 통과                                               |
| 논리 예제 검증          | `uv run axw check examples/logic/*.py --policy extensional` | **전부 VERIFIED**                   | 6개 파일 모두 통과                                      |
| 정적 타입 검사          | `uv run mypy src/axiomweave`                                | 커밋 기준 **0 errors** (70 files)   | 미커밋 `latex.py` 포함 시 3 errors                      |
| 린트 검사               | `uv run ruff check .`                                       | **37 errors**                       | `docs/tutorial/**/*.ipynb` 36건 + 미커밋 `latex.py` 1건 |
| 포맷 검사               | `uv run ruff format --check .`                              | **31 files fail**                   | `docs/tutorial/**/*.ipynb` 30개 + 미커밋 `notation.py`  |

### 1.3. 환경 제약 및 미검증 범위
- Lean 4 바이너리가 설치되지 않은 환경이므로 `axw export-lean --check`의 실제 `lean` 실행 및 `#print axioms` 실출력 교차 검증은 수행하지 못했다.
- 전체 자동 증명 벤치마크(`axw bench` 전체, 수 분 이상 소요) 및 `docs/tutorial/` 40개 노트북의 일괄 실행은 수행하지 않았다.

---

## 2. 발견된 오류 및 결함

### 2.1. P0 — 치명적 결함 (거짓 통과, 대조 누락, 상태 손상, 핵심 크래시)

#### P0-1. `Theory.check()`가 비-정리 선언의 커널 거부를 무시하고 `ok=True`를 반환 *(재현 확인)*
- **위치:** [`src/axiomweave/language/theory.py`](../src/axiomweave/language/theory.py#L618-L654) (특히 626–635행)
- **원인:** `report.bundle_ok`가 `True`일 때 `r.kind != "theorem"`이면 `r.status == REJECTED` 여부를 확인하지 않고 무조건 `verified.append(by_name[r.name])`로 넘긴다.
  - `Theory.const`는 `TypeDef` 인자를 막지 않아 D9 위반 상수를 허용하고, `Theory.define_rec`도 D10(확장 기호 의존 원시 재귀)을 사전 차단하지 않는다.
  - 예: `T = t.typedef(...); t.const("bad_const", [T], Nat)`에 대해 커널은 `REJECTED (E_DEFINITION)`를 내지만 `t.check()`는 **`report.ok == True`** 를 반환하고 거부된 선언까지 `export()` 대상에 포함한다.
  - 또한 `not report.bundle_ok`이면서 번들에 `theorem`이 0개이면 `results`가 비어 `CheckReport.ok`가 `True`가 된다.

#### P0-2. Lean 교차 검증 `check_axioms()`가 사용자 정의 공리 누락을 탐지하지 못함 *(재현 확인)*
- **위치:** [`src/axiomweave/backends/lean.py`](../src/axiomweave/backends/lean.py#L147-L165), [`111-118행`](../src/axiomweave/backends/lean.py#L111-L118)
- **원인:** `own = {_plain(n) for n in export.exported} - {_plain(n) for n in standard}`로 비표준 **사용자 `axiom`** 까지 `allowed`에 미리 넣는다.
  - 커널 기록상 `axioms == ()`인 정리가 Lean 출력에서 `depends on axioms: [demo.bad_ax]`를 보고해도 `check_axioms()`가 문제 없음(`[]`)을 반환한다. `own`은 Lean에서 `axiom`으로 선언되지만 커널 `result.axioms`에 들어가지 않는 `sort`·`const`만 포함해야 한다.
- **관련 결함:** `lean.py:111-118`의 표준 공리 판별이 `EXTENSIONAL_AXIOMS`가 아니라 호출자의 `allowed_axioms`를 비교하므로, `--allow classical.em=<다른해시>` 사용 시 실제 해시가 다른 공리에 표준 증명을 강제 출력한다.

#### P0-3. Z3 수 체계 반례 탐색에서 동명·이종 변수(`Rat` vs `Real`)가 충돌해 거짓 `none` 반환 *(재현 확인)*
- **위치:** [`src/axiomweave/backends/smt_numbers.py`](../src/axiomweave/backends/smt_numbers.py#L174-L180)
- **원인:** `self.variables` 딕셔너리 키는 `(term.name, term.sort.name)`으로 구분하지만 `z3.Const(term.name, self._sort(system))`에 정렬을 포함하지 않는다. `Rat`과 `Real`은 모두 `z3.RealSort()`로 인코딩되므로 `counterexample(Eq(Var("x", Real), Real(1)), using=[Eq(Var("x", Rat), Rat(1, 1))])`에서 두 변수가 동일한 Z3 변수로 합쳐져 명백히 거짓인 목표에 **`status="none"`** 을 반환한다.

#### P0-4. `core/expressions.py` `_rebind()`가 치환 대상의 바운드 변수(`_names`)를 무시해 `AxwTypeError` 크래시 *(재현 확인)*
- **위치:** [`src/axiomweave/core/expressions.py`](../src/axiomweave/core/expressions.py#L1180-L1228) (관련: [`expressions.py:53-68`](../src/axiomweave/core/expressions.py#L53-L68))
- **원인:** `_merge_sorts`는 한 명제/항 안의 자유·바운드 변수 전체(`_names`)에서 동명이종을 금지하지만, `_rebind()`는 들어오는 식의 자유 변수(`_free`)만 `incoming`에 수집한다.
  - 재현: `ForAll(Var("x", A), P).substitute({"P": ForAll(Var("x", B), Eq(Var("x", B), Var("x", B)))})` → `AxwTypeError: variable name 'x' is used with sorts A and B`.
- **관련 결함:**
  - [`core/expressions.py:415-420, 1230-1247`](../src/axiomweave/core/expressions.py#L1230-L1247)의 `_abstract`는 `var`가 내부 바운드 변수와 겹칠 때 α-이름바꾸기 없이 치환하여 변수 포획(`(∀x:A. x = a).abstract(a, x)` → `∀x:A. x = x`) 또는 `_merge_sorts` 크래시가 발생한다.
  - [`language/typedef.py:80-83, 110-125, 172-174`](../src/axiomweave/language/typedef.py#L110-L125)의 하드코딩 변수명(`x1`, `g`, `t`, `u`)과 `ring.py`·`linform.py`·`linarith.py`·`numeric.py`의 `_fresh`/`_hole`도 `free_vars()`만 피해 타 정렬 바운드 변수와 충돌할 수 있다.

#### P0-5. `ctx.linarith()` 및 `ProofContext.focus()` 실패 시 증명 목표와 스택 영구 손상 *(재현 확인)*
- **위치:** [`src/axiomweave/language/linarith.py`](../src/axiomweave/language/linarith.py#L301-L328), [`src/axiomweave/language/proof.py`](../src/axiomweave/language/proof.py#L616-L624)
- **원인:**
  - `linarith._prove()`가 Fourier–Motzkin 소거 가능 여부를 먼저 판정하지 않고 `ctx.cases`·`ctx.have`·`ctx.exact`·`ctx.exfalso`로 목표를 먼저 변형한 뒤 `with ctx.focus():` 내부에서 `_refute()`를 호출한다. 증명 불가 시 `TacticError`가 발생해도 목표가 `⊥`로 깨진 채 남는다.
  - `ProofContext.focus()`의 `yield` 주변에 `try/finally`가 없어, 블록 내부 예외를 호출자가 포착하면 `self._stack`에 포커스 프레임이 영구 잔류하여 이후 교착 상태(`no goals left`)에 빠진다.

#### P0-6. `LinearNormalizer.congr()`가 반사 등식에서 잘못된 `Fact` 반환
- **위치:** [`src/axiomweave/language/linform.py`](../src/axiomweave/language/linform.py#L170-L176)
- **원인:** `if left == right: return fact`로 인해 `build(left) = build(left)` 대신 `left = left`를 반환한다(`self.refl(build(left))`이어야 함). `normalize(neg(one))` 등에서 `t = canon(form)` 불변식을 위반한다.

#### P0-7. Windows VS Code에서 `axw lsp`가 모든 파일을 무시하고, 외연 정책 파일은 항상 실패 *(실측 확인)*
- **위치:** [`src/axiomweave/interfaces/lsp.py`](../src/axiomweave/interfaces/lsp.py#L61-L63), [`72-84행`](../src/axiomweave/interfaces/lsp.py#L72-L84), [`src/axiomweave/cli.py`](../src/axiomweave/cli.py#L86)
- **원인:**
  - `uri_to_path`가 VS Code Windows 표준 URI `file:///d%3A/dev/.../foo.py`를 `WindowsPath('/d:/dev/.../foo.py')`로 변환해 `path.is_file()`이 항상 `False`가 된다. UNC 경로(`file://server/share/...`)와 비-`file://` 스킴(`untitled:`, `git:`)도 처리하지 못한다.
  - `run_check`가 `--policy extensional`을 전달하지 않고 `axw lsp`에도 `--policy` 옵션이 없어 `hol`·`num.*` 파일은 항상 `E_AXIOM_NOT_ALLOWED`로 실패한다.

---

### 2.2. P1 — 높은 심각도 결함 (기능 크래시, L4/L4T 미지원, 오분류)

| ID    | 위치                                                                                                                                           | 결함 내용                                                                                                                                                                                 | 확인 방식 |
| ----- | ---------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | --------- |
| P1-1  | [`ring.py:60-66`](../src/axiomweave/language/ring.py#L60-L66) (공유: `linarith.py`, `linform.py`, `symbolic.py`)                               | `atom_key()`가 `var`/`app`만 가정해 L4의 `lam`(`TypeError`), `prop`(`IndexError`) 항에서 크래시                                                                                           | 재현 확인 |
| P1-2  | [`ai/prove.py:439-455`](../src/axiomweave/ai/prove.py#L439-L455)                                                                               | `_shape()`/`_permutative()`가 `lam`/`prop`을 처리하지 못해 `hol`·`num.analysis` 임포트 이론에서 `ctx.prove()`가 `TypeError`로 크래시                                                      | 재현 확인 |
| P1-3  | [`ai/search.py:114-146`](../src/axiomweave/ai/search.py#L114-L146), [`83-88`](../src/axiomweave/ai/search.py#L83-L88)                          | `_Matcher.prop()`가 L4 `tag == "term"`을 분기하지 않아 `AttributeError` 크래시; `_sort()`가 `Fun` 내부 `SortParam`을 재귀 매칭하지 못함                                                   | 재현 확인 |
| P1-4  | [`language/proof.py:678-686, 119-124`](../src/axiomweave/language/proof.py#L678-L686)                                                          | `ctx.spec()`이 다형 `SchemaFact`에 상수·복합 항(`zero` 등)을 넘기면 `unify_sorts`의 태그 비교(`"var" != "app"`) 때문에 무조건 실패                                                        | 재현 확인 |
| P1-5  | [`knowledge/graph.py:118-127, 192-230`](../src/axiomweave/knowledge/graph.py#L118-L127)                                                        | `to_dot()`이 `definition`/`typedef`/`spec`에서 `KeyError` 크래시; `_references()`와 `build_graph()`가 `"def"`/`"spec"`/`"typedef_*"`/`T.rep`를 누락해 `uses`/`mentions`·`why()` 파손      | 재현 확인 |
| P1-6  | [`backends/smt.py:150-161, 183-191`](../src/axiomweave/backends/smt.py#L150-L161)                                                              | (a) `reader.display()`가 `try/except _NotEvaluable` 밖에 있어 미사용 미해석 sort에서 미포착 크래시; (b) `Definition` 상수를 미해석 함수로 취급해 참 정리에 거짓 반례(`checked=True`) 보고 | 재현 확인 |
| P1-7  | [`ai/prove.py:182-189, 815-837`](../src/axiomweave/ai/prove.py#L182-L189)                                                                      | `_forward()`가 연언 가설 `A ∧ B`에서 추출한 `A`로 `Plan("interval", on=A)`를 만들지만 `goal.context`에 `A`가 없어 `StopIteration` 크래시                                                  | 재현 확인 |
| P1-8  | [`ai/prove.py:308-310, 345-351`](../src/axiomweave/ai/prove.py#L308-L310), [`ai/search.py:167-172`](../src/axiomweave/ai/search.py#L167-L172)  | 다변수 인스턴스화에 동시 치환 대신 순차 `subst_var`를 사용해 교차 치환 `(a, b) := (b, a)`가 `(a, a)`로 왜곡됨                                                                             | 재현 확인 |
| P1-9  | [`cli.py:338-343`](../src/axiomweave/cli.py#L338-L343)                                                                                         | `axw prove`가 `"prove: no plan found"` 접두사만 예외 처리해 M10의 반례 발견·시간 초과를 `UNPROVEN`이 아닌 `REJECTED`로 오분류                                                             | 코드 확인 |
| P1-10 | [`language/proof.py:1238-1273`](../src/axiomweave/language/proof.py#L1238-L1273), [`theory.py:611`](../src/axiomweave/language/theory.py#L611) | (a) `ctx.thm(MyTypeDef)`가 잘못된 `"ax"` 노드를 생성; (b) `Sort` 없이 0-ary `Const`만 선언한 이론을 `"L0"`으로 판별해 커널이 `E_FRAGMENT`로 거부                                          | 코드 확인 |

---

### 2.3. P2 — 중간 심각도 결함 (보안·견고성·엣지 케이스·문서/CI 정합성)

#### 보안·프로토콜·CLI 견고성
- **임의 코드 자동 실행 ([`lsp.py:199-200`](../src/axiomweave/interfaces/lsp.py#L199-L200)):** `textDocument/didOpen`만으로 임의 `.py` 파일의 최상위 Python 코드가 `exec_module`로 즉시 실행된다.
- **사용자 `print()`의 JSON 프로토콜 파괴 ([`cli.py:209-266`](../src/axiomweave/cli.py#L209-L266), [`lsp.py:88-91`](../src/axiomweave/interfaces/lsp.py#L88-L91)):** 튜토리얼에서 권장하는 `print(ctx)` 등이 파일에 있으면 `axw check --json` stdout에 섞여 LSP 파싱이 실패한다.
- **LSP 프레이밍·동기 블로킹·줄 번호 오부착 ([`lsp.py:32-49, 123-138, 196-237`](../src/axiomweave/interfaces/lsp.py#L32-L49)):** `stream.read(length)` 단편 읽기 및 음수 `Content-Length` 미방어, 파싱 예외 미포착, `shutdown` 이후 요청 처리, 120초 동기 블로킹, imported 파일 진단의 줄 번호를 현재 파일에 표시하는 문제가 있다.
- **전역 `sys.path` 오염 및 stdlib 하이재킹 위험 ([`cli.py:160, 172-179`](../src/axiomweave/cli.py#L160-L179)):** `_import()`가 `sys.path.insert(0, ...)` 후 복구하지 않으며, 예외 경로의 지연 `import traceback`이 사용자 디렉터리 파일에 하이재킹될 수 있다.
- **기타 CLI/래퍼 결함:**
  - [`cli.py:457-467`](../src/axiomweave/cli.py#L457-L467) `_imports_closure()`에 `seen` 집합이 없어 다이아몬드 import DAG에서 지수적 중복 순회가 발생한다.
  - [`cli.py:567-583`](../src/axiomweave/cli.py#L567-L583) `lean` 실행 `subprocess.run`에 `timeout`/`OSError` 처리가 없다.
  - [`cli.py:348-352`](../src/axiomweave/cli.py#L348-L352) `_prove()`가 imported `Theorem._proof`를 직접 변이하고 복구하지 않으며, [`cli.py:195-197`](../src/axiomweave/cli.py#L195-L197)은 같은 `Theory`가 두 변수에 바인딩된 경우 중복 검사한다.
  - [`axw:12`](../axw#L12)는 심볼릭 링크를 해석하지 않아 `~/.local/bin/axw` 심링크 설치 시 실패한다.

#### 전역 상태 오염 및 전술/백엔드 엣지 케이스
- **전역 라이브러리 `Theorem` 오염 ([`theory.py:592, 651`](../src/axiomweave/language/theory.py#L592)):** `Theory.check()`가 imported 이론의 `Theorem` 싱글톤 객체의 `.status`와 `.axioms`를 제자리에서 덮어쓴다.
- **전역 표기 레지스트리 및 import 순서 의존 ([`notation.py:45-64`](../src/axiomweave/language/notation.py#L45-L64)):** `_SYSTEMS`가 `sort.name` 기반 전역 dict이며, `Real`의 `linarith`와 `abs` Z3 해석이 `real.py`가 아닌 `analysis.py` import 시 등록되어 import 순서에 따라 동작이 달라진다.
- **Lean 4 식별자 충돌 ([`lean.py:180-200, 280-282, 336-337, 445-629`](../src/axiomweave/backends/lean.py#L180-L200)):** `x0`·`h_a`·`False`·`True`·`Eq`·`rfl`·`f._def` 등에서 파라미터/가설/코어 식별자 섀도잉·캡처가 발생할 수 있다(`_root_.` 접두사 누락 포함).
- **전술·자동화 세부 결함:**
  - [`proof.py:790, 820`](../src/axiomweave/language/proof.py#L790): `congr`/`subst`가 L4의 `Prop`-타입 변수(`Var("p", Prop)`)를 거부하고, 명시적 모티브/술어 치환에서 동명이종 바인더 시 `to_json`이 크래시할 수 있다.
  - [`proof.py:479-480, 600-602, 872-873`](../src/axiomweave/language/proof.py#L479-L480): `cases`/`obtain`/`intro`/`funext` 실패 시 `_used_names`/`_used_vars` 누수 또는 부분 목표 변형.
  - [`proof.py:902-905, 1211, 1227-1229`](../src/axiomweave/language/proof.py#L902-L905): `ctx.lift`의 D11 선언 순서 사전 검사 누락, `_sort_args`/`_sorts_from_subst`의 `Fun` 내부 `SortParam` 미처리.
  - [`numeric.py:119-133, 262-267, 458-472`](../src/axiomweave/language/numeric.py#L458-L472): `_interval_shape`가 `∃k. k + k = 2`를 `le(k, 2)`로 오인식; `value()`가 미해석 상수 확인 전 상한 초과로 `TacticError`를 먼저 던짐; `truth()`의 비대칭 단락 평가.
  - [`ai/propositional.py:496-511`](../src/axiomweave/ai/propositional.py#L496-L511): 실패한 패턴이 `covered`에 포함되어 후속 유효 패턴을 가림; `itertools.product` 상한/`_tick()` 누락.
  - [`ai/prove.py:577-585, 769, 972`](../src/axiomweave/ai/prove.py#L577-L585): `_prop_match`의 바운드 변수 탈출 검사 누락; `Plan("ring")`이 `Nat`+SymPy에만 제한; `_refuted()`가 `timeout` 인자를 무시하고 고정 2초 사용.
  - [`bench/core.py:134-140, 170, 193-204`](../src/axiomweave/bench/core.py#L134-L140): `_count_nodes`의 깊이 512 근처 `RecursionError` 위험; `STANDARD_AXIOMS` 고정으로 L4/L4T 벤치마크 불가; `portfolio`에서 선행 솔버 시간 미차감.
  - [`display.py:67, 69`](../src/axiomweave/display.py#L67-L69): `UNPROVEN`만 있는 리포트 헤더를 빨간 `REJECTED`로 표시; 빈 진단 문자열 시 `IndexError`.

#### CI·린트·문서 불일치
- **CI 린트/포맷 실패 상태:** 최근 추가된 `docs/tutorial/**/*.ipynb` 30+개 노트북에서 `ruff check .`(36건)와 `ruff format --check .`(30개 파일)가 실패한다.
- **최소 의존성 환경 미검증 ([`.github/workflows/ci.yml:18-19`](../.github/workflows/ci.yml#L18-L19)):** CI가 항상 `sympy`·`z3-solver`를 포함한 `dev` 의존성으로만 실행되어 "필수 의존성 0개"(`pyproject.toml:12`) 보장이 검증되지 않는다. 40개 튜토리얼 노트북과 `uv build` wheel 격리 검증도 CI에 없다.
- **문서 불일치:**
  - [`README.md:16-17`](../README.md#L16-L17): 17행에 "4.2–4.3 실수 이론 예시, 고차 논리 미구현"이 남아 있으나 16행·106행·140–188행과 모순된다. 16행 목록에 `num.real`, `num.analysis`, `linarith`가 누락되었고, §4.3 실수 예제(156–186행)에 `--policy extensional` 안내가 빠져 있다. §5.6 `dev` 목록(300행)에 `jupyter`가, §6 디렉터리 구조(321–333행)에 `lib/numbers/`, `examples/numbers/`, `docs/tutorial/` 등이 누락되어 있다.
  - [당시 `docs/roadmap.md:62, 155`의 완료 이력](history.md) 및 [`CHANGELOG.md:5-13`](../CHANGELOG.md#L5-L13): 이미 커밋된 M12f 3단계(`0cf367c`, Z3 수 체계 번역)와 튜토리얼 노트북 확장이 미반영이다.
  - [`docs/tooling-spec.md:35, 66, 125`](tooling-spec.md#L125): "Jupyter는 프로젝트 의존성에 넣지 않는다"(`pyproject.toml:43`과 모순), `Graph` 노드 종류에서 L2D/L4T 누락, `axw graph --policy` 누락.
  - [`docs/specification.md:3, 168`](specification.md#L3): 상태 헤더가 `v0.1`·`L0–L3`에 머물러 있으며, 168행의 L5 의존 타입 표기가 [당시 `roadmap.md:56, 218`의 완료 이력](history.md)과 불일치한다. [`docs/tutorial.md`](tutorial.md)는 v0.2 기준으로 `docs/tutorial/` 40개 노트북을 안내하지 않는다.

#### (참고) 워킹 트리 미커밋 `src/axiomweave/language/latex.py` 점검 메모
- `mypy` 오류 3건(36, 128, 131행) 및 `ruff` `SIM905` 1건(23행).
- 렌더링 버그: `x - (-y)` → `x - -y`(325행), `inv(inv(x))` → `x^{-1}^{-1}` / `power(power(n, m), k)` → `n^{m}^{k}`(LaTeX 이중 위첨자 오류), `Rat(1, 2) + Rat(1, 3)` → `\frac{5}{6}`(식 축약 비일관성), `Not(Not(P))` → `\neg (\neg P)`, `Implies(P, Iff(Q, S))` → `P \to Q \leftrightarrow S`(우선순위 모호성), `#0` 플레이스홀더의 음수 인덱스 참조(223행).

---

## 3. 성능 및 구조적 병목

1. **가져온 라이브러리 캐싱 부재 및 인증서 크기 증가 (실측):**
   - `axiomweave.lib.numbers.analysis` 기준 `import`는 **0.27s**이나, `analysis.check(EXTENSIONAL_AXIOMS)`는 **14.55s**(528개 정리 / 564개 선언)가 소요되고 인증서 크기가 **21.73 MiB**에 달한다(커널 64 MiB 상한의 **34%**).
   - `Theory.check()`가 매번 전이적 import 전체를 재-elaborate·재직렬화·재검증하므로 `analysis` 기반 1개 정리 파일도 매 `axw check`·LSP 저장·벤치마크 측정마다 약 15초와 21.7 MiB를 반복 소모한다.
2. **Fourier–Motzkin 소거·선형 정규화 비효율:**
   - [`linarith.py:217-255`](../src/axiomweave/language/linarith.py#L217-L255): `_combine()` 결과를 양수 스칼라(GCD)로 정규화하지 않아 중복 행 제거가 실패하고 분수 계수가 급증하며, `_cost()`가 매 반복마다 `dict(r.coeffs)`를 반복 생성한다.
   - [`linarith.py:397-403`](../src/axiomweave/language/linarith.py#L397-L403): 사용하지 않은(가중치 0) 가설까지 `_fractions`로 검사해 불필요하게 `MAX_UNITS = 40` 한도의 `ops.ring`으로 폴백한다.
   - [`linform.py:421-441`](../src/axiomweave/language/linform.py#L421-L441): 비선형 곱(`a * b`)을 원자로 버리기 전에 내부 항 증명을 먼저 구축한다.
3. **그래프·비교 매칭·SymPy 오버헤드:**
   - [`graph.py:76-78, 229`](../src/axiomweave/knowledge/graph.py#L229): `edge not in edges` 선형 탐색($O(E^2)$)과 `dependents()`의 $O(V^2 \cdot E)$ 탐색.
   - [`notation.py:66-88`](../src/axiomweave/language/notation.py#L66-L88): `comparison()`이 호출마다 모든 수 체계의 `lt`/`le` 패턴 트리를 새로 조립한다.
   - [`backends/symbolic.py:40-91`](../src/axiomweave/backends/symbolic.py#L40-L91): `ring.py`의 크기 제한 전에 메모화 없는 재귀 `convert()`와 `sympy.expand()`를 실행해 거대 DAG/다항식에서 OOM 또는 `RecursionError` 위험이 있다.
4. **대형 단일 라이브러리 모듈 집중:**
   - `real.py`(3,471줄), `rational.py`(2,526줄), `analysis.py`(2,267줄), `integer.py`(1,391줄)에 모든 정의·보조정리·증명이 몰려 있어 탐색·유지보수 비용이 높다.

---

## 4. 개선 방향 및 실행 로드맵

### 4.1. 단기 (즉시 수정 — 정확성·안정성·CI 정상화)
1. **검증 결과 전파 및 대조 정확성 확보**
   - `Theory.check()`에서 모든 비-정리 선언의 `REJECTED`와 빈 번들 오류를 `CheckReport` 실패로 보고하고, `Theorem` 핸들의 전역 상태 변이를 제거한다(결과는 `CheckReport`에만 보관).
   - `lean.py`의 `check_axioms()`에서 `own`을 `sort`/`const`로 한정하고 표준 공리 판별을 `EXTENSIONAL_AXIOMS` 해시로 고정하며, Lean 코어 식별자에 `_root_.`을 일관 적용한다.
2. **핵심 런타임·전술·백엔드 버그 수정**
   - `core/expressions.py` `_rebind()`가 들어오는 식의 `_names`까지 회피하도록 수정하고, `ProofContext.focus()`에 `try/finally`를 추가하며, `linarith._prove()`가 `eliminate()` 성공 후에만 `ProofContext`를 수정하도록 변경한다.
   - `linform.py:174`(`self.refl(build(left))`), `proof.py:684`(`SchemaFact` `spec` 정렬 통일), `smt_numbers.py:179`(Z3 변수명에 정렬 포함), `smt.py:161`(`display` 예외 방어 및 `Definition` 가드), `cli.py:341`(`axw prove` 오류 분기)을 수정한다.
   - `ring.py:atom_key`, `prove.py:_shape`, `search.py:_Matcher`에 L4(`lam`/`call`/`prop`/`term`, `Fun` 내 `SortParam`) 지원을 추가하고, 다변수 치환을 동시 치환(`_replace`)으로 통일한다.
3. **도구·LSP·CI 복구**
   - `graph.py`에 L2D/L4T 선언·참조 지원과 `set` 기반 엣지 중복 제거를 반영한다.
   - `lsp.py`의 Windows URI 변환(`file:///d%3A/...`, UNC, 스킴 검증) 수정, `--policy` 지원, `axw check --json`의 `stdout` 리다이렉트 격리, `didOpen` 임의 코드 실행 완화(저장 시 실행 또는 신뢰 경로 확인)를 적용한다.
   - `docs/tutorial/**/*.ipynb` 린트·포맷 정리, CI에 **선택 의존성 없는 최소 환경(`uv sync --no-dev`) 테스트** 및 `uv build` wheel 검증 추가, `README.md`/`roadmap.md`/`tooling-spec.md`/`CHANGELOG.md` 정합성을 맞춘다.

### 4.2. 중기 (성능·자동화 — M12 완료 및 M13–M14 대비)
1. **검증 캐싱 및 인증서 v2(DAG 공유) 조기 검토**
   - 검증 완료된 `Theory`의 선언 직렬화·해시·검증 결과를 캐싱해 반복 검증 시간(현재 `analysis` 14.55초)을 대폭 단축한다.
   - `analysis` 인증서가 이미 21.73 MiB(64 MiB 상한의 34%)이므로, M13(대수 구조)·M14(귀납적 자료형) 확장 전에 M15 예정인 **구조 공유(DAG) 기반 인증서 v2** 도입 시점을 앞당기는 것을 권장한다.
2. **자동화(`linarith`, `prove`) 및 LSP 반응성 개선**
   - `linarith`: 소거 행 GCD 정규화, `_cost()` 단일 패스 집계, 실제 가중치 항에만 `_fractions` 검사 적용.
   - `prove`: M10 `eval` 성공률(10.6%)의 주요 병목인 **정의(`Definition`) 전개 계획**과 `Int`/`Rat`/`Real`용 `ring`·`linarith` 계획을 추가하고 `deadline`을 모든 내부 루프에 전파.
   - `lsp`: 120초 동기 `subprocess.run`을 비동기/워커 스레드 + 최신 요청 취소(debouncing) 구조로 전환.

### 4.3. 장기 (아키텍처·신뢰 기반 — M15 연계)
1. **검증 프로세스 분리 및 커널 재귀 제거**
   - 로드맵 M15의 `Theory.check(isolated=True)`(별도 프로세스 커널 검증)를 도입해 사용자 코드와 커널의 메모리 공간을 분리한다.
   - 커널 `PropTable.atoms`/`loose`와 `Checker.infer`를 반복문·명시적 스택 기반으로 전환해 `max_depth=512`에서 Python `RecursionError`가 발생하지 않도록 보장한다.
2. **표기 스코프화 및 `lib/numbers` 모듈화**
   - 프로세스 전역 `_SYSTEMS`/`_ABBREVIATIONS`를 `Theory` 또는 명시적 컨텍스트로 스코프화하여 이름 충돌과 import 순서 의존성을 제거한다.
   - `real.py`·`rational.py`·`analysis.py`를 정의·대수·순서·완비성/극한/연속성 하위 모듈로 분할해 가독성과 유지보수성을 높인다.

---

## 5. 검토 결과와 수정 계획

> **검토 일시:** 2026-12-02  
> **검토 기준:** `HEAD` `7421c82` (점검 기준 `856abf9` 이후 LaTeX 표시·증명 과정 기록 `7de1c90`, 튜토리얼 노트북 `7421c82`가 커밋됨)  
> **방법:** P0 7건과 `latex.py` 소견은 재현 스크립트로 직접 확인하였다. P1 10건과 P2·§3 항목은 항목마다 코드를 읽고, 가능한 것은 재현하였다. Lean 4.36.0이 설치된 환경이므로 Lean 식별자 충돌도 실제 `lean`으로 확인하였다. 재현 스크립트는 저장소 밖에 두었으며, 수정할 때 각 결함의 회귀 테스트로 옮긴다.

### 5.1. 결론

추가 개발(M13 대수 구조)을 진행하기 전에 코드 수정이 필요하다. 커널의 건전성을 깨뜨리는 결함은 없으나(§1.1의 판단과 같음), 다음 세 종류는 사용자가 결과를 잘못 믿게 하거나 이후 개발의 기반을 흔든다.

1. **거짓 통과와 대조 누락:** 커널이 거부한 비-정리 선언이 있어도 `Theory.check()`가 `ok=True`를 내고 그 선언을 내보낸다 (P0-1). Lean 대조가 사용자 공리 의존을 놓친다 (P0-2). 반례 탐색이 거짓 목표에 `none`(반례 없음)을 낸다 (P0-3).
2. **식과 증명 상태의 손상:** 치환·추상화가 이름 충돌로 실패하거나 변수를 포획한다 (P0-4). 실패한 `linarith`가 목표를 `⊥`로 바꾼 채 남긴다 (P0-5). 이는 M13에서 다형 구조와 자동화를 쌓을 때 그대로 드러난다.
3. **L4/L4T 이론에서의 크래시:** `hol`이나 `num.analysis`를 가져오면 `ring`, `prove`, `search`, 그래프가 예외로 멈춘다 (P1-1·2·3·5). M12에서 수 체계를 L4T로 만들었으므로, 이 결함은 이제 대부분의 새 이론에 해당한다.

### 5.2. 항목별 검토 결과

| 항목                               | 판정               | 비고                                                                                                                                                                                                                                                                                                                 |
| ---------------------------------- | ------------------ | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| P0-1 `check()`의 비-정리 거부 무시 | 재현됨             | `typedef` 위 상수(D9 위반)에서 `ok=True`, 그 상수가 `_export`에 포함됨                                                                                                                                                                                                                                               |
| P0-2 Lean `check_axioms()` 누락    | 코드로 확인        | `own`이 내보낸 모든 선언(사용자 공리 포함)이다. 표준 공리 판별의 해시 비교 문제도 확인                                                                                                                                                                                                                               |
| P0-3 `Rat`·`Real` 동명 변수        | 재현됨             | `x:Real = 1`을 `x:Rat = 1`에서 `none`으로 판정                                                                                                                                                                                                                                                                       |
| P0-4 `_rebind`·`_abstract`         | 재현됨             | `substitute`가 `AxwTypeError`. 하드코딩된 보조 변수 이름도 같은 위험                                                                                                                                                                                                                                                 |
| P0-5 `linarith`·`focus` 상태 손상  | 재현됨             | 실패 뒤 목표가 `⊥`, 스택 깊이 2. `focus` 누수는 확인했으나 문서의 "교착"은 예에 따라 다름                                                                                                                                                                                                                            |
| P0-6 `LinearNormalizer.congr()`    | 코드로 확인        | `left == right`일 때 `build(left) = build(left)` 대신 원래 사실을 돌려줌. 커널이 막으므로 실패로 드러남                                                                                                                                                                                                              |
| P0-7 LSP Windows URI·정책          | 재현됨             | `file:///d%3A/...` → `\d:\...`로 `is_file()` 거짓. `--policy` 전달 없음                                                                                                                                                                                                                                              |
| P1-1 – P1-10                       | 모두 재현됨        | 설명 보정 셋: P1-6(a)는 "미사용 sort"가 아니라 Z3가 모델에서 지운 sort이다. P1-8은 건전성 문제가 아니라 증명을 놓치는 문제이다. P1-9는 CLI가 시간 한도 없이 부르므로 반례 경우만 실제로 일어난다                                                                                                                     |
| `latex.py` 소견 6건                | 재현됨 (`7de1c90`) | `x - -y`, `x^{-1}^{-1}`, `n^{m}^{k}`, `\frac{5}{6}` 축약, `\neg (\neg P)`, `P \to Q \leftrightarrow S`, `#0` 인덱스. mypy 3건과 `SIM905`는 커밋 전에 고쳐짐                                                                                                                                                          |
| P2 보안·CLI                        | 대부분 확인        | 사용자 `print()`의 JSON 오염, 음수 `Content-Length`, 파싱 예외 미포착, `shutdown` 뒤 요청 처리, 다른 파일 진단의 줄 번호, `sys.path` 누수, `_imports_closure` 지수 순회(깊이 20 다이아몬드에서 약 419만 항목), `lean` 실행 시간 한도, 중복 루트, `axw` 심링크                                                        |
| P2 전역 상태·전술                  | 대부분 확인        | `Theorem` 핸들 덮어쓰기, Lean 식별자 포획(실제 `lean`으로 확인), `congr`의 Prop 변수 거부, `cases`·`obtain`·`funext`의 이름 누수, `lift`의 D11 사전 검사, `numeric.py` 3건, `propositional.py`의 빈 패턴, `_prop_match`, `_refuted`의 고정 시간, `bench`의 정책 고정과 `portfolio` 시간, UNPROVEN 보고서의 빨간 머리 |
| P2 CI·문서                         | 확인               | `ruff check .` 36건·`ruff format --check .` 30개가 모두 `docs/tutorial/**/*.ipynb`. CI에 선택 의존성 없는 환경, 노트북 실행, wheel 검증이 없음. README·tooling-spec·specification·tutorial.md 불일치                                                                                                                 |
| §3 2–3 성능                        | 확인               | 소거 행 정규화 없음, 가중치 0 가설의 분수 검사, `graph`의 $O(E^2)$, `comparison()` 패턴 재조립, SymPy 변환이 크기 검사보다 먼저 실행됨                                                                                                                                                                               |
| 추가 발견                          | 재현됨             | `axw graph --format dot`이 L2D/L4T 인증서에서 `KeyError` (P1-5와 같은 원인)                                                                                                                                                                                                                                          |

**결함이 아니거나 재현되지 않은 항목** (수정 계획에서 뺀다)

- LSP의 사용자 코드 실행: 명세대로 자식 프로세스의 `axw check`에서 실행된다 (tooling-spec §4.1). 다만 작업 공간 신뢰에 대한 안내는 없으므로 문서에 적는다 (7단계).
- 표기 레지스트리가 전역인 것과 `Real`의 `linarith`가 `num.analysis`에 있는 것: 명세된 설계이다 (language-spec §23.4). 등록은 합쳐지므로 가져오는 순서가 아니라 가져왔는지만 중요하다.
- `Plan("ring")`이 `Nat`에 한정된 것: 명세된 범위이다 (ai-spec §8).
- 표준 라이브러리 하이재킹, `stream.read` 단편 읽기, 빈 진단의 `IndexError`, `subst`의 `to_json` 크래시: 재현되지 않았다.
- M12f 3단계와 `roadmap.md`의 미반영: 작업 트리에서 반영하였다 (커밋 대기).

### 5.3. 단계별 수정 계획

각 단계는 하나의 커밋으로 마치며, 고친 결함마다 위의 재현을 회귀 테스트로 더한다. 단계마다 전체 테스트, `ruff`, `mypy`를 통과해야 다음 단계로 간다. 자동화를 바꾸는 단계(3·4단계)는 `axw bench`의 `dev` 모음에서 이전에 풀린 문제가 모두 풀리는지 확인한다. 규모는 소(반나절 이하), 중(하루 안팎)이다.

#### 1단계 — 검증 결과와 대조의 정확성 (P0-1, P0-2, P1-10) · 중

> **완료 (2026-12-02):** 선언 결과는 새 필드 `CheckReport.rejected`(`DeclarationIssue`: 이름, 종류, 진단)로 담기로 정하였다. `results`는 정리만 담는 그대로이다. 회귀 테스트는 `tests/unit/test_rejected_declarations.py`이다.

- `Theory.check()`: 비-정리 선언의 커널 거부를 `CheckReport`에 실패로 보고한다. 선언 결과를 담는 방법(예: `CheckReport.declarations` 또는 진단을 가진 결과 항목)을 정하고, 거부된 선언과 그에 의존하는 선언은 `export()`에서 뺀다. 번들 단계에서 거부되었는데 정리가 0개인 경우도 실패로 보고한다.
- 단편 판별: `Sort` 또는 `Const` 선언이 있으면 L1 이상으로 판별한다 (P1-10b).
- `ctx.thm(TypeDef)`: 잘못된 `"ax"` 노드 대신 `T.pred_law`를 안내하는 `TacticError`를 낸다 (P1-10a).
- `lean.check_axioms()`: `own`을 Lean에서 `axiom`으로 내보내는 `sort`·`const`로 한정한다. 표준 공리의 판별은 `EXTENSIONAL_AXIOMS`의 해시로 고정한다.
- 완료 조건: P0-1 재현에서 `ok=False`이고 거부된 상수가 내보내지지 않는다. 사용자 공리에 의존하는 Lean 출력을 `check_axioms()`가 문제로 보고한다.
- 결정할 것: 선언 결과를 `CheckReport`에 담는 방식은 공개 API를 바꾸므로 language-spec §5를 함께 고친다.

#### 2단계 — 식과 증명 상태의 무결성 (P0-4, P0-5, P0-6, P2 이름 누수) · 중

> **완료 (2026-12-02):** 치환은 먼저 그대로 하고, 이름이 두 종을 갖게 될 때만 묶인 변수를 바꾸어 다시 한다 (성공하던 치환의 결과와 표시는 그대로). `linarith`는 소거를 먼저 하도록 재구성하는 대신 증명 상태를 저장했다가 실패하면 되돌리는 `ProofContext._atomic()`으로 감쌌다. 회귀 테스트는 `tests/unit/test_integrity.py`이다.

- `core/expressions.py`: `_rebind()`가 들어오는 식의 자유 변수뿐 아니라 이름 전체(`_names`)를 피하도록 고친다. `_abstract()`는 내부 바인더와 겹치면 α-이름바꾸기를 한다.
- 보조 변수 이름(`typedef.py`의 `x1`·`g`·`t`·`u`, `ring.py`·`linform.py`·`linarith.py`·`numeric.py`의 `_fresh`·`_hole`)을 한 곳의 신선한 이름 생성기로 모으고, 그 생성기는 자유·바운드 이름을 모두 피한다.
- `ProofContext.focus()`에 `try/finally`를 더한다.
- `linarith`: 소거(`eliminate`)로 증명 가능함을 먼저 확인한 뒤에만 `ProofContext`를 바꾼다. 실패하면 목표가 그대로임을 보장한다.
- `LinearNormalizer.congr()`: 반사 등식에서 `refl(build(left))`를 돌려준다.
- `cases`·`obtain`·`funext`: 이름을 먼저 검사한 뒤 상태를 바꾼다.
- 완료 조건: P0-4·P0-5 재현이 예외 없이 올바른 결과를 내고, 실패한 전술 뒤 `ctx.goals`와 스택이 호출 전과 같다.

#### 3단계 — 반례 탐색과 자동 증명의 오판·크래시 (P0-3, P1-4, P1-6 – P1-9, P2 자동화) · 중

> **완료 (2026-12-02):** 동시 치환은 새 `Prop.subst_vars`로 하고, 증명을 찾지 못한 경우는 `ProofNotFound`(`TacticError`의 하위 클래스)로 구분하였다. `numeric.truth()`의 비대칭 단락 평가는 고치지 않았다: `decide`의 반박 증명(`refute_goal`)이 같은 순서로 거짓인 쪽을 고르므로, 평가만 대칭으로 바꾸면 거짓이라고 판정하고도 증명을 만들지 못한다. 지금은 판정할 수 없는 쪽이 있으면 `decide`가 거절하며 이는 일관된 동작이다. `propositional.py`에서 맞는 항이 없는 패턴이 인스턴스를 막는 동작도 고치지 않았다: 그 변수들을 모든 항으로 채우게 바꾸자 후보가 늘어 `dev` 모음의 `arith.add_left_cancel`이 풀리지 않았다 (`prove` 74 → 73). 이는 보조 정리의 관련성 필터로 보고 그대로 두고, 조합 상한만 더하였다. 회귀 테스트는 `tests/unit/test_automation_fixes.py`이다.

- `smt_numbers.py`: Z3 변수 이름에 종을 넣는다 (`x:num.rat.Rat`처럼 구분).
- `smt.py`: `display()`를 `_NotEvaluable` 처리 안으로 옮기고, `Definition` 상수가 있으면 typedef·spec처럼 `unknown`을 낸다 (정의 등식의 인코딩은 이후 과제).
- `prove.py`: 연언 가정에서 꺼낸 한계를 문맥에 넣은 뒤 `interval_cases`를 쓴다 (P1-7). 다변수 인스턴스화는 동시 치환으로 바꾼다 (P1-8, `search.py`도 같음). `_prop_match`의 바운드 변수 탈출을 검사한다. `_refuted()`가 `timeout`을 따르게 한다.
- `proof.spec()`: 다형 `SchemaFact`에 상수·복합 항을 줄 때 종 매개변수만 통합한다 (P1-4).
- `cli.py` `axw prove`: 반례와 시간 초과를 `UNPROVEN`으로 분류한다. 이를 위해 `TacticError`의 하위 클래스(예: `ProofNotFound`)를 둔다 (P1-9).
- `numeric.py` 3건, `propositional.py`의 빈 패턴과 조합 상한.
- 완료 조건: 각 재현이 올바른 상태(`found`/`unknown`, 증명 성공, `UNPROVEN`)를 내고, `dev` 모음 결과가 줄지 않는다.

#### 4단계 — L4/L4T 이론에서의 자동화와 그래프 (P1-1, P1-2, P1-3, P1-5, P2 전술) · 중

> **완료 (2026-12-03):** `call`·`lam`·`prop` 항은 α-동치 키의 원자로 다루고, 그래프는 정의·타입 정의·명세 노드와 `uses`·`mentions`를 만든다 (`T.rep`은 `T`로). `ctx.lift`의 D11 선언 순서 사전 검사는 하지 않았다: `ProofContext`는 선언 사이의 순서를 모르며 (해석 결과 `DeclRef`에 순서가 없다), 위반은 커널이 거부하므로 진단 품질만의 문제이다. 해석 인터페이스를 넓힐 때 함께 다룬다. 회귀 테스트는 `tests/unit/test_l4_automation.py`이다.

- `ring.atom_key`, `prove._shape`·`_permutative`, `search._Matcher`가 `call`·`lam`·`prop`(명제의 `term`)을 다루게 한다. `lam`·`prop`은 α-불변 키를 쓴다. `search._sort`는 `Fun` 안의 종 매개변수까지 맞춘다.
- `knowledge/graph.py`: `definition`·`typedef`·`spec` 노드 모양과, `def`·`spec`·`typedef_*` 규칙의 `uses`, 그 선언들과 `T.rep`의 `mentions`를 더한다. 간선 중복 제거를 집합으로 바꾼다. tooling-spec §2.3의 노드 종류를 고친다.
- `congr`·`subst`가 Prop 종 변수를 받게 한다. `lift`의 D11 선언 순서를 미리 검사한다. `_sorts_from_subst`·`_sort_args`가 `Fun` 안의 종 매개변수를 본다.
- 완료 조건: `hol`과 `num.analysis`를 가져온 이론에서 `ring`·`prove`·`search`가 크래시 없이 동작하고, `axw graph --format dot`이 `examples/logic/type_definitions.py`와 `examples/arithmetic/functions.py`의 인증서에서 동작한다. 기존 `ctx.prove()` 테스트를 `hol`을 가져온 이론으로도 실행한다.

#### 5단계 — 도구·LSP·CLI 견고성 (P0-7, P2 보안·CLI, Lean 식별자) · 중

> **완료 (2026-12-03):** Lean의 생성 이름은 AxiomWeave 이름에 없는 `:`을 넣어(`«var:d»`, `«hyp:h»`) 겹칠 수 없게 하고, 코어 상수는 `_root_.`으로 한정하였다 (명세 interop-spec §3.3·§3.5 개정, 실제 `lean`으로 두 재현을 확인). `sys.path`는 증명 함수가 실행 중에 사용자 모듈을 가져올 수 있으므로 불러온 직후가 아니라 명령이 끝날 때 되돌린다. `axw` 스크립트의 심링크 처리는 이 환경(Windows)에서 심링크를 만들 수 없어 실제로 확인하지 못했다 (직접 실행과 `sh -n` 구문 검사만 확인). 회귀 테스트는 `tests/unit/test_tooling_robustness.py`이다.

- `lsp.uri_to_path`: Windows 드라이브(`/d%3A/`), UNC, `file` 이외 스킴을 처리한다. `axw lsp --policy`를 더해 `axw check`에 전달한다.
- `axw check --json`: 사용자 코드를 불러오고 검사하는 동안 표준 출력을 표준 오류로 돌린다.
- LSP: `Content-Length` 검증, 메시지마다 예외 처리, `shutdown` 뒤 요청 거부(`InvalidRequest`), 다른 파일의 진단은 1행에 둔다.
- `cli.py`: `_import`의 `sys.path`를 `finally`에서 복구, `_imports_closure`에 방문 집합, `lean` 실행의 시간 한도와 `OSError` 처리, 같은 Theory의 중복 검사 제거, `_prove`가 바꾼 `_proof` 복구. `axw` 스크립트의 심링크 해석.
- `lean.py`: Lean 코어 이름(`False`, `True`, `Eq`, `rfl`, `And.intro` 등)에 `_root_.`을 붙이고, 바인더와 가정 이름을 사용자 이름과 겹치지 않게 만든다.
- `display.report_html`: `UNPROVEN`만 있는 보고서의 머리를 `REJECTED`로 칠하지 않는다.
- 완료 조건: Windows에서 VS Code 형식 URI의 파일이 검사되고, `print(ctx)`가 있는 파일의 `--json` 출력이 JSON으로 읽히며, Lean 식별자 재현 두 건이 Lean에서 통과한다.

#### 6단계 — LaTeX 표시 보완 (`latex.py` 소견) · 소

> **완료 (2026-12-03):** 우선순위에 `\leftrightarrow`(가장 느슨한 연결사)와 위첨자 단계를 더하고, 뺄셈의 오른쪽 괄호, 이중 부정, 분수 리터럴 접기, `typeset`의 자리 표시 검사를 고쳤다. 회귀 테스트는 `tests/unit/test_latex.py`의 `test_parentheses_and_literals`, `test_typeset_rejects_placeholders_without_an_argument`이다.

- 뺄셈의 오른쪽 음수에 괄호(`x - (-y)`), 위첨자 자리의 위첨자 인자에 괄호(`(x^{-1})^{-1}`, `(n^{m})^{k}`), 이중 부정은 괄호 없이(`\neg \neg P`), `\leftrightarrow`를 `\to`보다 느슨한 우선순위로 둔다.
- 수 리터럴은 보기의 상수이거나 정수 리터럴일 때만 접는다 (`\frac{1}{2} + \frac{1}{3}`이 `\frac{5}{6}`이 되지 않게).
- `typeset`이 틀의 `#0`과 인자 수를 넘는 `#k`를 등록할 때 거부한다.
- 완료 조건: `tests/unit/test_latex.py`에 위 경우를 더하고, tooling-spec §5.4 규칙을 맞춘다.

#### 7단계 — CI와 문서 정합성 (P2 CI·문서) · 소–중

> **완료 (2026-12-03):** 튜토리얼 노트북은 `ruff` 대상에서 빼기로 하였다 (권장안). CI에 `minimal`(`uv sync --no-dev`에 pytest·hypothesis만 더한 환경)과 `wheel` 작업을 더하고, 지적된 문서 불일치를 고쳤다. 노트북 일괄 실행은 시간이 길어 CI에 넣지 않았다.

- 튜토리얼 노트북의 `ruff` 결과를 정리한다. 노트북 셀을 고칠지 `*.ipynb`를 `ruff` 대상에서 뺄지 먼저 정한다 (노트북은 학습용 코드라 import 정렬 등을 강제하지 않는 쪽이 단순하다).
- CI: 선택 의존성 없는 환경(`uv sync --no-dev`)의 테스트, `uv build` wheel 검증을 더한다. 노트북 일괄 실행은 시간이 길어 별도 작업(수동 또는 주기 실행)으로 둔다.
- 문서: README(구현 범위, §4.3의 `--policy extensional`, `jupyter`, 디렉터리 구조), tooling-spec(§3.3의 Jupyter 의존성 문장, §2.3 노드 종류, §2.5 `--policy`, §4의 작업 공간 신뢰 안내), specification.md(상태 머리말, L5 정의를 roadmap과 맞춤), tutorial.md(`docs/tutorial/` 노트북 안내), CHANGELOG(튜토리얼 노트북 항목).
- 완료 조건: CI의 `ruff check .`·`ruff format --check .`가 통과하고, 새 CI 작업이 통과한다.

#### 이후로 미루는 항목 (§3, §4.2–4.3)

성능과 구조 개선은 위 단계 뒤에 별도로 계획한다. 정확성 문제가 아니며, 효과를 측정하려면 위의 수정이 먼저 안정되어야 한다.

- 가져온 Theory의 검증 결과 캐싱과 인증서 v2(DAG 공유) 시점 검토: `analysis` 인증서 21.73 MiB(상한의 34%)를 고려하여 M13 시작 전에 결정한다.
- `linarith` 소거 행 정규화와 `_fractions` 범위, `linform`의 비선형 곱 처리 순서, `graph.dependents`, `comparison()` 패턴 캐시, SymPy 변환의 메모화와 크기 사전 검사.
- `Theorem` 핸들 상태를 `CheckReport`로만 옮기는 것(language-spec §5.7의 공개 동작을 바꿈), 표기 레지스트리의 스코프화, `lib/numbers` 모듈 분할, 별도 프로세스 검증과 커널 재귀 제거.
