# AxiomWeave 논리 명세 (Logic Specification)

> **문서 상태:** 초안(Draft) · 단편 L0, L1, L2, L2S와 단계 L3 · 대상 버전 v0.1 (L1: [§12](#12-단편-l1-일차-술어-논리), L2: [§13](#13-단편-l2-등식), L3: [§14](#14-단계-l3-자연수와-귀납), L2S: [§15](#15-단편-l2s-종-매개변수), L2D: [§17](#17-단편-l2d-정의), L4: [§18](#18-단편-l4-고차-논리), L4T: [§19](#19-단편-l4t-타입-정의와-상수-명세-m12a))  
> 상위 문서: [specification.md](specification.md). 이 문서는 AxiomCore 커널이 수용하는 타입, 항, 판단, 추론 규칙, 공리 체계를 정의한다. 규범적 표현은 [specification.md §1.1](specification.md#11-규범적-표현)을 따른다.

## 1. 범위

이 문서는 단순 타입 이론(Simple Type Theory)을 기반으로 한 논리 체계 중 **단편 L0(직관주의 명제 논리)** 를 정의한다.

§1–§11은 L0를, §12는 L0를 확장한 L1을 정의하고, §13은 L1에 등식을 더한 L2를 정의하고, §14는 L2 위에 표준 산술 공리를 더한 L3를, §15는 L2에 종 매개변수를 더한 L2S를 정의한다. 아래 표의 "제외"는 L0 기준이다.

| 포함                                           | 제외 (후속 단편)                           |
| ---------------------------------------------- | ------------------------------------------ |
| 타입 $\mathsf{Prop}$과 논리 연산자 상수의 타입 | 람다 추상, 변수 바인딩 (L1)                |
| 명제 원자와 원시 연산자로 구성된 명제          | 양화사 (L1), 등식 (L2), 자연수 (L3)        |
| 자연 연역 추론 규칙                            | 사용자 정의(Definition) 선언과 δ-전개 (L1) |
| 정리·공리의 균일 치환 인스턴스화               | β·η 변환 (L1)                              |
| 공리 스키마와 고전 원리의 등록 방식            | 증명 객체의 직렬화 형식 (`kernel-spec.md`) |

증명 객체의 구체 인코딩, 이름 표현, 검증 알고리즘은 [kernel-spec.md](kernel-spec.md)에서 정의한다. 이 문서는 커널이 **무엇을** 인정해야 하는지를 정의하고, **어떻게** 검사하는지는 정의하지 않는다.

## 2. 설계 결정 요약

[specification.md §9](specification.md#9-미결-사항)에서 이 문서에 위임한 항목은 다음과 같이 확정한다.

| 항목                                             | 결정                                                                       | 근거                                               |
| ------------------------------------------------ | -------------------------------------------------------------------------- | -------------------------------------------------- |
| β·η 변환, δ-전개                                 | L0에 포함하지 않는다. 항의 동등성은 구문적 동일성이다.                     | L0 항에는 바인더와 정의가 없다.                    |
| 파생 연산자 ($\lnot$, $\top$, $\leftrightarrow$) | 커널 밖의 축약 표기이며, 커널 입력 전에 원시 연산자로 완전히 전개한다.     | 커널의 신뢰 범위를 최소화한다.                     |
| 정의(Definition) 선언                            | L0 환경에서 지원하지 않는다.                                               | δ-전개 없이 정의는 의미가 없다.                    |
| 가정 이름                                        | 도입 시 신선한 이름이어야 하며 가림(Shadowing)을 허용하지 않는다.          | 가정 참조 검사를 단순화한다.                       |
| 약화 (Weakening)                                 | 별도 규칙 없이 $\mathrm{Hyp}$ 규칙에 내장한다.                             | 규칙 수를 최소화한다.                              |
| 정리 재사용                                      | 정리와 공리는 명제 원자에 대해 스키마적이며, 균일 치환으로 인스턴스화한다. | L0에는 명제 양화가 없다.                           |
| 고전 원리                                        | 이름 있는 공리 스키마로 등록하며, 동일한 인스턴스화 규칙을 사용한다.       | 기본 규칙을 직관주의로 유지하고 의존성을 추적한다. |

## 3. 타입과 항

### 3.1. 타입

$$
\begin{array}{rcl}
\tau & ::= & \mathsf{Prop} \mid \tau \to \tau
\end{array}
$$

L0에서 사용되는 타입은 $\mathsf{Prop}$과, 원시 연산자 상수에 부여되는 $\mathsf{Prop} \to \mathsf{Prop} \to \mathsf{Prop}$뿐이다. 함수 타입 구성자 $\to$는 우결합이다 ($\mathsf{Prop} \to \mathsf{Prop} \to \mathsf{Prop} = \mathsf{Prop} \to (\mathsf{Prop} \to \mathsf{Prop})$).

타입 수준의 $\to$와 명제 수준의 함의 상수 $\to$는 서로 다른 기호이다. 혼동이 우려되는 곳에서는 함의 상수를 $\mathsf{imp}$로 표기한다.

### 3.2. 시그니처

L0 시그니처 $\Sigma_0$는 다음 원시 상수로 구성된다.

| 상수           | 타입                                                | 다른 표기            |
| -------------- | --------------------------------------------------- | -------------------- |
| $\bot$         | $\mathsf{Prop}$                                     | `false`, `Falsehood` |
| $\mathsf{and}$ | $\mathsf{Prop} \to \mathsf{Prop} \to \mathsf{Prop}$ | $\land$, `And`       |
| $\mathsf{or}$  | $\mathsf{Prop} \to \mathsf{Prop} \to \mathsf{Prop}$ | $\lor$, `Or`         |
| $\mathsf{imp}$ | $\mathsf{Prop} \to \mathsf{Prop} \to \mathsf{Prop}$ | $\to$, `Implies`     |

- 원시 상수의 이름은 예약어이며, 명제 원자의 이름으로 사용해서는 안 된다.
- $\Sigma_0$에 상수를 추가하거나 타입을 변경하려면 이 문서를 개정해야 한다.

### 3.3. 명제 원자

명제 원자(Propositional Atom)는 타입 $\mathsf{Prop}$을 갖는 이름이다. 원자의 집합 $\mathcal{A}$는 가산 무한이며, 원자는 환경에 미리 선언하지 않고 사용할 수 있다.

- 원자는 해석이 고정되지 않은 명제를 나타낸다. 이 성질은 [6. 치환과 인스턴스화](#6-치환과-인스턴스화)의 근거가 된다.
- 원자 이름의 구문(허용 문자, 네임스페이스)은 [kernel-spec.md](kernel-spec.md)에서 정의한다.
- [specification.md §4.2](specification.md#42-v01-구현-대상-직관주의-명제-논리)의 "명제 변수"는 이 문서의 명제 원자를 뜻한다. L0에는 바인딩되는 변수가 없으므로 원자는 자유 변수도, 바인딩된 변수도 아니다.

### 3.4. 항

L0 항은 바인더와 변수가 없는 단순 타입 이론의 항이다.

$$
\begin{array}{rcll}
t & ::= & p & (p \in \mathcal{A}) \\
  & \mid & c & (c \in \Sigma_0) \\
  & \mid & t\ t & (\text{적용})
\end{array}
$$

**타입 규칙**

$$
\dfrac{p \in \mathcal{A}}{p : \mathsf{Prop}}\,(\mathrm{Atom})
\qquad\qquad
\dfrac{c : \tau \in \Sigma_0}{c : \tau}\,(\mathrm{Const})
\qquad\qquad
\dfrac{s : \tau_1 \to \tau_2 \qquad t : \tau_1}{s\ t : \tau_2}\,(\mathrm{App})
$$

**정의 (명제).** 항 $A$가 $A : \mathsf{Prop}$을 만족하면 $A$를 L0 명제라 한다. 판단 $A\ \mathsf{prop}$은 $A : \mathsf{Prop}$의 약어이다.

이 정의에 따라 다음이 성립한다.

- 모든 L0 명제는 원자, $\bot$, 또는 원시 연산자를 정확히 두 인자에 적용한 항이다. 부분 적용 항(예: $\mathsf{and}\ P$)은 타입이 $\mathsf{Prop} \to \mathsf{Prop}$이므로 명제가 아니다.
- 타입이 맞지 않는 항(예: $\mathsf{and}\ P\ Q\ R$, $P\ Q$)은 타입을 갖지 않으며, 커널은 이를 거부해야 한다.
- 람다 추상, 바운드 변수, $\mathsf{Prop}$ 이외의 기본 타입, $\Sigma_0$ 밖의 상수를 포함한 항은 L0 항이 아니며, 커널은 이를 단편 위반으로 거부해야 한다.

### 3.5. 표기 규약

이 문서와 하위 문서는 다음 중위 표기를 사용한다. 표기는 항의 구조를 바꾸지 않는다.

| 표기        | 항                   |
| ----------- | -------------------- |
| $A \land B$ | $\mathsf{and}\ A\ B$ |
| $A \lor B$  | $\mathsf{or}\ A\ B$  |
| $A \to B$   | $\mathsf{imp}\ A\ B$ |

결합 우선순위는 $\land$ > $\lor$ > $\to$ 이며, $\to$는 우결합이다. 예: $P \land Q \to R \lor S \to T = (P \land Q) \to ((R \lor S) \to T)$. 우선순위는 표기 규약일 뿐이며 커널은 트리 구조만 다룬다.

### 3.6. 항의 동등성

L0 항 $s$, $t$의 동등성 $s \equiv t$는 구문적 동일성이다. 즉, 같은 생성 규칙으로 같은 원자·상수로부터 같은 순서로 구성된 경우에만 동등하다.

- L0 항에는 바인더가 없으므로 α-동치는 구문적 동일성과 일치한다.
- L0 항에는 람다 추상과 정의가 없으므로 β·η·δ 변환은 적용 대상이 없다.
- 커널은 $\equiv$ 외의 동등성(예: 교환법칙, 결합법칙, 축약 표기 전개)을 사용해서는 안 된다.

## 4. 축약 표기

다음 연산자는 메타언어의 축약 표기이며 L0 항이 아니다.

| 표기                  | 전개 결과                   |
| --------------------- | --------------------------- |
| $\lnot A$             | $A \to \bot$                |
| $\top$                | $\bot \to \bot$             |
| $A \leftrightarrow B$ | $(A \to B) \land (B \to A)$ |

- 축약 표기는 Elaborator 등 커널 바깥에서 커널 입력 전에 완전히 전개해야 한다.
- 커널은 축약 표기를 입력으로 받아서는 안 되며, 받은 경우 L0 항이 아니므로 거부해야 한다.
- 전개는 구조적으로 재귀적이다. 예: $\lnot\lnot A = (A \to \bot) \to \bot$.
- 출력 시 원시 항을 축약 표기로 다시 표시하는 것은 비신뢰 계층에서 할 수 있으며, 검증 결과에 영향을 주어서는 안 된다.
- $\lnot$의 우선순위는 $\land$보다 높다. $\leftrightarrow$의 우선순위는 $\to$보다 낮고 비결합이다.

## 5. 문맥과 판단

### 5.1. 문맥

문맥 $\Gamma$는 가정 이름과 명제의 유한한 순서 목록이다.

$$
\begin{array}{rcl}
\Gamma & ::= & \cdot \mid \Gamma, h : A
\end{array}
$$

**정의 (문맥 적격성).** 다음을 만족하면 $\Gamma$는 적격(Well-formed)하다.

1. $\Gamma$의 모든 명제 $A$에 대해 $A\ \mathsf{prop}$이 성립한다.
2. $\Gamma$의 가정 이름은 서로 다르다.

- $\mathrm{dom}(\Gamma)$는 $\Gamma$의 가정 이름 집합이다.
- $h : A \in \Gamma$는 $\Gamma$가 이름 $h$에 명제 $A$를 대응시킨다는 뜻이다. 적격 문맥에서 이 대응은 유일하다.
- 가정 이름의 구문은 [kernel-spec.md](kernel-spec.md)에서 정의한다. 가정 이름과 명제 원자는 서로 다른 이름 공간에 속한다.

### 5.2. 판단

| 판단                   | 의미                                             |
| ---------------------- | ------------------------------------------------ |
| $A\ \mathsf{prop}$     | $A$는 L0 명제이다 ([3.4](#34-항))                |
| $\Gamma\ \mathsf{ctx}$ | $\Gamma$는 적격 문맥이다 ([5.1](#51-문맥))       |
| $E\ \mathsf{env}$      | $E$는 적격 환경이다 ([7.2](#72-환경-적격성))     |
| $E; \Gamma \vdash A$   | 환경 $E$와 문맥 $\Gamma$에서 명제 $A$가 도출된다 |

판단 $E; \Gamma \vdash A$는 $E\ \mathsf{env}$, $\Gamma\ \mathsf{ctx}$, $A\ \mathsf{prop}$을 전제로 한다. 환경이 문맥상 분명하면 $\Gamma \vdash A$로 줄여 쓴다.

## 6. 치환과 인스턴스화

### 6.1. 치환

치환(Substitution) $\sigma$는 명제 원자에서 L0 명제로 가는 유한 부분 함수이다.

$$
\sigma = [p_1 \mapsto B_1, \ldots, p_n \mapsto B_n] \qquad (p_i\ \text{는 서로 다른 원자, 각 } B_i\ \mathsf{prop})
$$

명제 $A$에 대한 치환 적용 $A[\sigma]$는 다음과 같이 **동시에** 정의한다.

$$
\begin{array}{lcll}
p[\sigma] & = & \sigma(p) & (p \in \mathrm{dom}(\sigma)) \\
p[\sigma] & = & p & (p \notin \mathrm{dom}(\sigma)) \\
\bot[\sigma] & = & \bot & \\
(c\ A\ B)[\sigma] & = & c\ A[\sigma]\ B[\sigma] & (c \in \lbrace \mathsf{and}, \mathsf{or}, \mathsf{imp} \rbrace)
\end{array}
$$

- 치환은 동시 치환이다. 예: $(P \to Q)[P \mapsto Q, Q \mapsto P] = Q \to P$.
- L0 항에는 바인더가 없으므로 변수 포획(Capture)은 발생하지 않는다.
- $A\ \mathsf{prop}$이고 $\sigma$의 모든 값이 명제이면 $A[\sigma]\ \mathsf{prop}$이다.

### 6.2. 원자 집합

$\mathrm{atoms}(A)$는 $A$에 나타나는 명제 원자의 집합이다.

$$
\begin{array}{lcl}
\mathrm{atoms}(p) & = & \lbrace p \rbrace \\
\mathrm{atoms}(\bot) & = & \emptyset \\
\mathrm{atoms}(c\ A\ B) & = & \mathrm{atoms}(A) \cup \mathrm{atoms}(B)
\end{array}
$$

### 6.3. 인스턴스화 조건

선언된 명제 $A$의 인스턴스화에 사용하는 치환 $\sigma$는 $\mathrm{dom}(\sigma) \subseteq \mathrm{atoms}(A)$를 만족해야 한다. 이 조건을 위반한 치환은 결과 명제와 무관하게 거부해야 한다.

이 조건은 결과에 영향을 주지 않는 치환 항목을 오류로 처리하여, 증명 생성기의 실수를 조기에 드러내기 위한 것이다. 치환에 나타나지 않은 원자는 그대로 유지된다.

## 7. 환경

### 7.1. 선언

환경 $E$는 선언의 유한한 순서 목록이다.

$$
\begin{array}{rcl}
E & ::= & \cdot \mid E, \mathsf{axiom}\ n : A \mid E, \mathsf{theorem}\ n : A
\end{array}
$$

| 선언                      | 의미                                                               |
| ------------------------- | ------------------------------------------------------------------ |
| $\mathsf{axiom}\ n : A$   | 이름 $n$의 공리 스키마. 증명 없이 $A$의 모든 인스턴스를 인정한다.  |
| $\mathsf{theorem}\ n : A$ | 이름 $n$의 정리. $A$의 증명이 커널에서 검증되어야 환경에 추가된다. |

- 선언된 명제 $A$의 원자는 모두 스키마 변수로 해석한다. 즉 선언은 $\mathrm{atoms}(A)$에 대한 모든 균일 치환 인스턴스를 대표한다.
- L0 환경은 정의(Definition) 선언을 포함하지 않는다.

### 7.2. 환경 적격성

다음을 만족하면 $E$는 적격하다.

1. 빈 환경 $\cdot$은 적격하다.
2. $E\ \mathsf{env}$, $A\ \mathsf{prop}$, $n$이 $E$에 선언되지 않은 이름이면 $E, \mathsf{axiom}\ n : A$는 적격하다. 단, 해당 공리가 [8.3](#83-공리-허용-정책)의 허용 정책을 만족해야 한다.
3. $E\ \mathsf{env}$, $A\ \mathsf{prop}$, $n$이 $E$에 선언되지 않은 이름이고 $E; \cdot \vdash A$이면 $E, \mathsf{theorem}\ n : A$는 적격하다.

정리는 자신보다 앞에 선언된 공리와 정리만 사용할 수 있다. 따라서 적격 환경에는 순환 참조가 존재할 수 없다.

## 8. 추론 규칙

### 8.1. 규칙

아래의 모든 규칙에서 $E\ \mathsf{env}$, 결론의 $\Gamma\ \mathsf{ctx}$, 등장하는 모든 명제의 $A\ \mathsf{prop}$이 전제된다.

**가정**

$$
\dfrac{h : A \in \Gamma}{E; \Gamma \vdash A}\,(\mathrm{Hyp})
$$

**논리곱**

$$
\dfrac{E; \Gamma \vdash A \qquad E; \Gamma \vdash B}{E; \Gamma \vdash A \land B}\,(\land\mathrm{I})
\qquad\qquad
\dfrac{E; \Gamma \vdash A \land B}{E; \Gamma \vdash A}\,(\land\mathrm{E}_1)
\qquad\qquad
\dfrac{E; \Gamma \vdash A \land B}{E; \Gamma \vdash B}\,(\land\mathrm{E}_2)
$$

**논리합**

$$
\dfrac{E; \Gamma \vdash A}{E; \Gamma \vdash A \lor B}\,(\lor\mathrm{I}_1)
\qquad\qquad
\dfrac{E; \Gamma \vdash B}{E; \Gamma \vdash A \lor B}\,(\lor\mathrm{I}_2)
$$

$$
\dfrac{E; \Gamma \vdash A \lor B \qquad E; \Gamma, h_1 : A \vdash C \qquad E; \Gamma, h_2 : B \vdash C}{E; \Gamma \vdash C}\,(\lor\mathrm{E}) \quad h_1, h_2 \notin \mathrm{dom}(\Gamma)
$$

**함의**

$$
\dfrac{E; \Gamma, h : A \vdash B}{E; \Gamma \vdash A \to B}\,(\to\mathrm{I}) \quad h \notin \mathrm{dom}(\Gamma)
$$

$$
\dfrac{E; \Gamma \vdash A \to B \qquad E; \Gamma \vdash A}{E; \Gamma \vdash B}\,(\to\mathrm{E})
$$

**거짓**

$$
\dfrac{E; \Gamma \vdash \bot}{E; \Gamma \vdash A}\,(\bot\mathrm{E})
$$

**인스턴스화**

$$
\dfrac{\mathsf{theorem}\ n : A \in E \qquad \mathrm{dom}(\sigma) \subseteq \mathrm{atoms}(A)}{E; \Gamma \vdash A[\sigma]}\,(\mathrm{Thm})
$$

$$
\dfrac{\mathsf{axiom}\ n : A \in E \qquad \mathrm{dom}(\sigma) \subseteq \mathrm{atoms}(A)}{E; \Gamma \vdash A[\sigma]}\,(\mathrm{Ax})
$$

규칙은 위의 자연 연역 규칙 10개($\mathrm{Hyp}$, $\land\mathrm{I}$, $\land\mathrm{E}_1$, $\land\mathrm{E}_2$, $\lor\mathrm{I}_1$, $\lor\mathrm{I}_2$, $\lor\mathrm{E}$, $\to\mathrm{I}$, $\to\mathrm{E}$, $\bot\mathrm{E}$)와 인스턴스화 규칙 2개($\mathrm{Thm}$, $\mathrm{Ax}$)이며, 커널은 이 외의 추론을 허용해서는 안 된다. $\mathrm{Thm}$과 $\mathrm{Ax}$는 형태가 같지만 의존성 추적을 위해 구분한다.

### 8.2. 가정 이름 규칙

- $\to\mathrm{I}$와 $\lor\mathrm{E}$에서 도입하는 가정 이름은 결론 문맥 $\Gamma$에 없는 신선한 이름이어야 한다. 이미 $\mathrm{dom}(\Gamma)$에 있는 이름을 도입하는 도출은 거부해야 한다.
- $\lor\mathrm{E}$의 두 분기는 서로 독립이므로 $h_1$과 $h_2$는 같은 이름일 수 있다.
- 도입된 가정은 해당 규칙의 전제 도출 안에서만 사용할 수 있다. 규칙의 결론에서는 해제되어 문맥에 남지 않는다.
- 정리 $\mathsf{theorem}\ n : A$의 증명은 빈 문맥 $\cdot$에서 시작해야 한다. 따라서 해제되지 않은 가정에 의존하는 도출은 정리로 등록될 수 없다.

### 8.3. 공리 허용 정책

공리 스키마는 원자가 스키마 변수이므로 매우 강력하다. 예를 들어 $\mathsf{axiom}\ \mathrm{bad} : P$를 허용하면 $\mathrm{Ax}$로 $P[P \mapsto \bot] = \bot$를 얻어 체계가 모순이 된다. 커널은 공리의 내용이 안전한지 판단하지 않는다.

- 검증 실행마다 허용 공리 목록을 명시해야 하며, 목록에 없는 공리를 포함한 환경은 거부해야 한다.
- v0.1의 표준 허용 목록은 [9. 고전 원리](#9-고전-원리)의 공리 스키마로 한정하는 것을 권장한다.
- 허용 공리 목록의 형식과 전달 방식은 [kernel-spec.md](kernel-spec.md)에서 정의한다.

### 8.4. 공리 의존성

도출 $\mathcal{D}$의 의존 공리 집합 $\mathrm{axioms}(\mathcal{D})$는 다음과 같이 정의한다.

- $\mathcal{D}$가 $\mathrm{Ax}$로 $\mathsf{axiom}\ n$을 사용하면 $n \in \mathrm{axioms}(\mathcal{D})$이다.
- $\mathcal{D}$가 $\mathrm{Thm}$으로 $\mathsf{theorem}\ m$을 사용하면 $m$의 의존 공리 집합이 $\mathrm{axioms}(\mathcal{D})$에 포함된다.
- 그 외 규칙은 전제 도출들의 의존 공리 집합의 합집합을 갖는다.

정리의 의존 공리 집합은 커널이 증명으로부터 계산해야 하며, 증명 생성기가 기록한 값을 신뢰해서는 안 된다. 의존 공리 집합이 빈 정리는 순수 직관주의 정리이다.

### 8.5. 결론 재계산에 필요한 정보 (참고)

이 절은 비규범적이다. 커널이 전제 도출로부터 결론을 재계산하려면 각 규칙 적용에 다음 정보가 필요하다. 구체 인코딩은 [kernel-spec.md](kernel-spec.md)에서 정의한다.

| 규칙                                                                         | 규칙 적용에 기록해야 하는 정보 |
| ---------------------------------------------------------------------------- | ------------------------------ |
| $\mathrm{Hyp}$                                                               | 가정 이름 $h$                  |
| $\land\mathrm{I}$, $\land\mathrm{E}_1$, $\land\mathrm{E}_2$, $\to\mathrm{E}$ | 없음 (전제에서 결정됨)         |
| $\lor\mathrm{I}_1$                                                           | 추가되는 오른쪽 명제 $B$       |
| $\lor\mathrm{I}_2$                                                           | 추가되는 왼쪽 명제 $A$         |
| $\lor\mathrm{E}$                                                             | 가정 이름 $h_1$, $h_2$         |
| $\to\mathrm{I}$                                                              | 가정 이름 $h$와 가정 명제 $A$  |
| $\bot\mathrm{E}$                                                             | 결론 명제 $A$                  |
| $\mathrm{Thm}$, $\mathrm{Ax}$                                                | 선언 이름 $n$과 치환 $\sigma$  |

## 9. 고전 원리

고전 원리는 기본 규칙에 포함하지 않으며, 다음 이름의 공리 스키마로 등록한다. 이름의 네임스페이스 `classical.`은 표준 공리임을 나타낸다.

| 이름               | 명제 (축약 표기)          | 원시 항                         |
| ------------------ | ------------------------- | ------------------------------- |
| `classical.em`     | $P \lor \lnot P$          | $P \lor (P \to \bot)$           |
| `classical.dne`    | $\lnot\lnot P \to P$      | $((P \to \bot) \to \bot) \to P$ |
| `classical.peirce` | $((P \to Q) \to P) \to P$ | $((P \to Q) \to P) \to P$       |

- 세 스키마는 직관주의 명제 논리 위에서 서로 동치이다. 하나만 허용해도 고전 명제 논리를 얻는다.
- 표준 라이브러리는 `classical.em` 하나만 공리로 등록하고 나머지는 정리로 증명하는 것을 권장한다. 이는 신뢰해야 하는 공리의 수를 줄이기 위한 것이다.
- 고전 원리를 사용한 정리는 [8.4](#84-공리-의존성)에 따라 의존 공리 집합에 해당 공리를 포함한다.

## 10. 메타 성질

이 절은 L0 체계에 대해 알려진 성질을 정리한다. 이 성질은 논리 체계에 관한 것이며, 커널 구현의 정확성을 보증하지 않는다.

| 성질                        | 내용                                                                                                                                                    |
| --------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 직관주의 명제 논리와의 일치 | 공리 없는 환경에서 $\mathrm{Hyp}$부터 $\bot\mathrm{E}$까지의 규칙은 Gentzen의 자연 연역 NJ의 명제 단편과 같다.                                          |
| 건전성 · 완전성             | 공리 없는 환경에서 $\cdot \vdash A$는 $A$가 모든 Kripke 모델에서 참인 것과 동치이다.                                                                    |
| 일관성                      | 공리 없는 환경 또는 `classical.*` 공리만 있는 환경에서 $\cdot \vdash \bot$는 도출되지 않는다.                                                           |
| 치환 닫힘                   | $E; \Gamma \vdash A$이면 $E; \Gamma[\sigma] \vdash A[\sigma]$이다. 따라서 $\mathrm{Thm}$ 규칙은 도출 가능성을 늘리지 않는다 (보존적).                   |
| 약화 허용                   | $E; \Gamma \vdash A$이고 $\Gamma \subseteq \Gamma'$인 적격 문맥 $\Gamma'$이 있으면, 도출 안의 가정 이름을 적절히 바꾸어 $E; \Gamma' \vdash A$를 얻는다. |
| 결정 가능성                 | 규칙 적용 정보가 주어진 도출의 검사는 도출 크기에 대해 다항 시간에 결정 가능하다.                                                                       |
| 고전 확장                   | `classical.em`을 허용한 환경의 정리는 고전 명제 논리의 항진명제와 일치한다.                                                                             |

치환 닫힘에서 $\Gamma[\sigma]$는 문맥의 모든 명제에 $\sigma$를 적용한 것이다. 증명 탐색(어떤 명제가 도출 가능한지 찾는 일)은 결정 가능하지만 PSPACE-완전이며, 이는 커널이 아니라 전술과 AxiomAI의 문제이다.

## 11. 예제

예제는 비규범적이다. 도출은 결론을 아래에 두는 트리 대신, 위에서 아래로 진행하는 번호 목록으로 표기한다. 각 줄은 $\text{문맥} \vdash \text{명제}\ (\text{규칙}, \text{사용한 줄})$ 형식이다.

### 11.1. 항등 함의 $P \to P$

$$
\begin{array}{lll}
1. & h : P \vdash P & (\mathrm{Hyp}\ h) \\
2. & \cdot \vdash P \to P & (\to\mathrm{I}\ h,\ 1)
\end{array}
$$

### 11.2. 함의 추이성 $(P \to Q) \to (Q \to R) \to P \to R$

README §4.1의 예제에 해당한다.

$\Gamma = h_1 : P \to Q,\ h_2 : Q \to R,\ h_3 : P$

$$
\begin{array}{lll}
1. & \Gamma \vdash P \to Q & (\mathrm{Hyp}\ h_1) \\
2. & \Gamma \vdash P & (\mathrm{Hyp}\ h_3) \\
3. & \Gamma \vdash Q & (\to\mathrm{E}\ 1,\ 2) \\
4. & \Gamma \vdash Q \to R & (\mathrm{Hyp}\ h_2) \\
5. & \Gamma \vdash R & (\to\mathrm{E}\ 4,\ 3) \\
6. & h_1, h_2 \vdash P \to R & (\to\mathrm{I}\ h_3 : P,\ 5) \\
7. & h_1 \vdash (Q \to R) \to P \to R & (\to\mathrm{I}\ h_2 : Q \to R,\ 6) \\
8. & \cdot \vdash (P \to Q) \to (Q \to R) \to P \to R & (\to\mathrm{I}\ h_1 : P \to Q,\ 7)
\end{array}
$$

### 11.3. 논리곱 교환 $P \land Q \to Q \land P$

$$
\begin{array}{lll}
1. & h : P \land Q \vdash P \land Q & (\mathrm{Hyp}\ h) \\
2. & h : P \land Q \vdash Q & (\land\mathrm{E}_2\ 1) \\
3. & h : P \land Q \vdash P & (\land\mathrm{E}_1\ 1) \\
4. & h : P \land Q \vdash Q \land P & (\land\mathrm{I}\ 2,\ 3) \\
5. & \cdot \vdash P \land Q \to Q \land P & (\to\mathrm{I}\ h : P \land Q,\ 4)
\end{array}
$$

### 11.4. 폭발 원리 $\lnot P \to P \to Q$

원시 항은 $(P \to \bot) \to P \to Q$이다.

$\Gamma = h_1 : P \to \bot,\ h_2 : P$

$$
\begin{array}{lll}
1. & \Gamma \vdash P \to \bot & (\mathrm{Hyp}\ h_1) \\
2. & \Gamma \vdash P & (\mathrm{Hyp}\ h_2) \\
3. & \Gamma \vdash \bot & (\to\mathrm{E}\ 1,\ 2) \\
4. & \Gamma \vdash Q & (\bot\mathrm{E}\ Q,\ 3) \\
5. & h_1 \vdash P \to Q & (\to\mathrm{I}\ h_2 : P,\ 4) \\
6. & \cdot \vdash (P \to \bot) \to P \to Q & (\to\mathrm{I}\ h_1 : P \to \bot,\ 5)
\end{array}
$$

### 11.5. 정리 인스턴스화

환경에 $\mathsf{theorem}\ \texttt{and\_comm} : P \land Q \to Q \land P$ (11.3)가 있을 때, 다음은 $(A \lor B) \land C \to C \land (A \lor B)$를 도출한다.

$$
\begin{array}{lll}
1. & \cdot \vdash (A \lor B) \land C \to C \land (A \lor B) & (\mathrm{Thm}\ \texttt{and\_comm},\ [P \mapsto A \lor B, Q \mapsto C])
\end{array}
$$

$[P \mapsto A \lor B, R \mapsto C]$는 $R \notin \mathrm{atoms}(P \land Q \to Q \land P)$이므로 [6.3](#63-인스턴스화-조건)에 따라 거부된다.

### 11.6. 고전 원리 사용: $\lnot\lnot P \to P$를 `classical.em`으로 증명

$\Gamma = h : (P \to \bot) \to \bot$

$$
\begin{array}{lll}
1. & \Gamma \vdash P \lor (P \to \bot) & (\mathrm{Ax}\ \texttt{classical.em},\ [\,]) \\
2. & \Gamma, a : P \vdash P & (\mathrm{Hyp}\ a) \\
3. & \Gamma, b : P \to \bot \vdash (P \to \bot) \to \bot & (\mathrm{Hyp}\ h) \\
4. & \Gamma, b : P \to \bot \vdash P \to \bot & (\mathrm{Hyp}\ b) \\
5. & \Gamma, b : P \to \bot \vdash \bot & (\to\mathrm{E}\ 3,\ 4) \\
6. & \Gamma, b : P \to \bot \vdash P & (\bot\mathrm{E}\ P,\ 5) \\
7. & \Gamma \vdash P & (\lor\mathrm{E}\ a,\ b,\ 1,\ 2,\ 6) \\
8. & \cdot \vdash ((P \to \bot) \to \bot) \to P & (\to\mathrm{I}\ h : (P \to \bot) \to \bot,\ 7)
\end{array}
$$

이 정리의 의존 공리 집합은 $\lbrace \texttt{classical.em} \rbrace$이다.

### 11.7. 거부되어야 하는 도출

| 도출                                                                                   | 거부 사유                                              |
| -------------------------------------------------------------------------------------- | ------------------------------------------------------ |
| $\cdot \vdash P$ ($\mathrm{Hyp}\ h$)                                                   | $h \notin \mathrm{dom}(\cdot)$ — 존재하지 않는 가정    |
| $h : P \vdash Q \to P$를 $\to\mathrm{I}\ h : Q$로 도출 (전제 $h : P, h : Q \vdash P$)  | $h \in \mathrm{dom}(\Gamma)$ — 신선하지 않은 가정 이름 |
| $\to\mathrm{E}$의 전제가 $\Gamma \vdash P \to Q$, $\Gamma \vdash R$ ($R \not\equiv P$) | 규칙 전제 불일치                                       |
| $\land\mathrm{E}_1$의 전제가 $\Gamma \vdash P \lor Q$                                  | 주 연결사 불일치                                       |
| 선언 명제 $P \to P$에 대한 증명의 결론이 $Q \to Q$                                     | 결론 불일치                                            |
| 선언 명제 $\lnot P$를 축약 표기 그대로 커널에 입력                                     | L0 항이 아님                                           |
| $\mathsf{and}\ P\ Q\ R$ 를 포함한 명제                                                 | 타입 오류                                              |
| $\mathrm{Thm}\ n$에서 $n$이 현재 선언보다 뒤에 있거나 자기 자신                        | 미선언 정리 참조 (순환 참조)                           |
| $\mathrm{Ax}\ \mathrm{bad}$에서 $\mathrm{bad}$가 허용 공리 목록에 없음                 | 미허용 공리                                            |

## 12. 단편 L1: 일차 술어 논리

> **상태:** 확정 · 구현됨 (커널: [kernel-spec.md §13](kernel-spec.md#13-단편-l1-인코딩과-검사), DSL: [language-spec.md §12](language-spec.md#12-단편-l1-dsl)). 이 절은 [specification.md §4.4](specification.md#44-확장-경로)의 L1 단계를 정의한다.

### 12.1. 범위

L1은 L0에 다음을 더한 직관주의 다종(Many-sorted) 일차 술어 논리이다.

| 추가                                                                       | 계속 제외 (후속 단편)                             |
| -------------------------------------------------------------------------- | ------------------------------------------------- |
| 환경에 선언하는 기본 타입(종, Sort)과 타입이 지정된 상수                   | 등식 (L2), 자연수와 귀납 원리 (L3)                |
| 개체 변수와 항, 양화사 상수 $\forall_S$, $\exists_S$와 그 인자인 람다 추상 | 명제·함수 타입에 대한 양화 (L4)                   |
| $\forall$, $\exists$의 도입·제거 규칙                                      | 종에 대한 스키마(다형성) (L5), 정의 선언과 δ-전개 |
| 인자를 받는 스키마 술어 변수와 그 인스턴스화                               | 일반 β·η 변환 규칙                                |

L1의 모든 L0 명제와 L0 도출은 L1에서도 같은 의미로 유효해야 한다 ([12.10](#1210-l0과의-관계)).

### 12.2. 설계 결정 요약

| 항목        | 결정                                                                                                                                                               | 근거                                                                                                                  |
| ----------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------ | --------------------------------------------------------------------------------------------------------------------- |
| 양화사 표현 | 상수 $\forall_S, \exists_S : (S \to \mathsf{Prop}) \to \mathsf{Prop}$를 람다 추상에 적용한다. $\forall x{:}S.\, A$는 $\forall_S\,(\lambda x{:}S.\, A)$의 표기이다. | [specification.md §4.1](specification.md#41-기반-이론-단순-타입-이론)의 결정. L4로 확장할 때 항 언어를 바꾸지 않는다. |
| 정규형      | 커널은 [12.4](#124-항과-명제)의 정규 항만 받는다. 람다는 양화사의 인자로만 나타나며 β-redex는 없다.                                                                | 일반 β·η 변환 없이 동등성을 α-동치로 유지한다.                                                                        |
| β-변환      | 별도 변환 규칙을 두지 않는다. $\forall\mathrm{E}$, $\exists\mathrm{I}$, 인스턴스화가 결과를 정규형으로 직접 계산한다.                                              | 정규 항에 개체 항을 대입한 결과는 다시 정규 항이다.                                                                   |
| 항의 동등성 | α-동치. 커널 인코딩은 de Bruijn 인덱스를 사용하므로 구문적 동일성과 같다 ([kernel-spec.md §13](kernel-spec.md#13-단편-l1-인코딩과-검사)).                          | 해시가 α-동치인 항에 대해 같다.                                                                                       |
| 변수 문맥   | 판단에 개체 변수 문맥 $\Delta$를 명시한다. 자유 변수는 $\Delta$에 선언된 것만 쓸 수 있다.                                                                          | 고유 변수(Eigenvariable) 조건이 문맥 적격성으로 보장된다.                                                             |
| 종과 상수   | 환경에 `sort`, `const` 선언으로 등록한다. 선언은 공리가 아니며 허용 정책이 필요 없다.                                                                              | 새 종과 새 상수의 선언은 보존적이다 ([12.9](#129-메타-성질)).                                                         |
| 상수의 타입 | 일차 타입 $S_1 \to \cdots \to S_n \to \rho$ ($n \ge 0$, $\rho$는 종 또는 $\mathsf{Prop}$)만 허용한다.                                                              | 일차 단편. 함수·명제를 인자로 받는 상수는 L4에서 다룬다.                                                              |
| 종의 거주성 | 종이 비어 있지 않다고 가정하지 않는다.                                                                                                                             | 공리 없이 존재를 도출하지 않는다 ([12.9](#129-메타-성질)).                                                            |
| 스키마 변수 | L0 명제 원자를 인자를 받는 스키마 술어 변수로 일반화한다. 원자는 인자가 0개인 경우이다.                                                                            | 술어에 대한 정리 재사용과 L3 귀납 공리 스키마에 필요하다.                                                             |

### 12.3. 종, 타입, 시그니처

**종(Sort).** 종은 환경의 `sort` 선언([12.7](#127-환경))으로 도입되는 기본 타입이다. 종의 이름은 선언 이름이다. 아래에서 $S$, $S_i$는 종을 나타낸다.

**타입.**

$$
\begin{array}{rcl}
\tau & ::= & \mathsf{Prop} \mid S \mid \tau \to \tau
\end{array}
$$

L1에서 실제로 나타나는 타입은 다음뿐이다.

| 대상                 | 타입                                                                                                                  |
| -------------------- | --------------------------------------------------------------------------------------------------------------------- |
| 개체 항              | 종 $S$                                                                                                                |
| 명제                 | $\mathsf{Prop}$                                                                                                       |
| 선언된 상수 $c$      | $S_1 \to \cdots \to S_n \to \rho$, $n \ge 0$, $\rho \in \lbrace \text{종} \rbrace \cup \lbrace \mathsf{Prop} \rbrace$ |
| 스키마 술어 변수 $P$ | $S_1 \to \cdots \to S_n \to \mathsf{Prop}$, $n \ge 0$                                                                 |
| 양화사 상수          | $\forall_S, \exists_S : (S \to \mathsf{Prop}) \to \mathsf{Prop}$ (선언된 각 종 $S$마다)                               |
| L0 원시 상수         | [3.2](#32-시그니처)와 같다                                                                                            |

- 결과 타입이 종인 상수를 함수 기호, $\mathsf{Prop}$인 상수를 술어 기호라 한다. $n = 0$인 함수 기호는 개체 상수, $n = 0$인 술어 기호는 해석이 고정된 명제 상수이다.
- 술어 기호는 스키마 변수가 아니다. 인스턴스화([12.6](#126-치환과-인스턴스화))의 대상이 될 수 없다.
- 양화사 상수 $\forall_S$, $\exists_S$는 종 $S$가 선언되면 시그니처에 포함되며, 따로 선언하지 않는다.

### 12.4. 항과 명제

**개체 변수 문맥.** $\Delta ::= \cdot \mid \Delta, x : S$. 변수 이름은 서로 달라야 한다. $\mathrm{dom}(\Delta)$는 $\Delta$의 변수 집합이다.

**개체 항.**

$$
\begin{array}{rcll}
t & ::= & x & (x : S \in \Delta) \\
  & \mid & f(t_1, \ldots, t_n) & (f : S_1 \to \cdots \to S_n \to S\ \text{인 함수 기호}, n \ge 0)
\end{array}
$$

$f(t_1, \ldots, t_n)$은 STT 항 $f\ t_1\ \cdots\ t_n$의 표기이다.

**명제 (정규 L1 명제).**

$$
\begin{array}{rcll}
A, B & ::= & P(t_1, \ldots, t_n) & (\text{스키마 술어 변수}, n \ge 0) \\
     & \mid & p(t_1, \ldots, t_n) & (\text{술어 기호}, n \ge 0) \\
     & \mid & \bot \mid A \land B \mid A \lor B \mid A \to B & \\
     & \mid & \forall x{:}S.\, A \mid \exists x{:}S.\, A & (\forall_S\,(\lambda x{:}S.\, A),\ \exists_S\,(\lambda x{:}S.\, A))
\end{array}
$$

$n = 0$인 $P()$는 L0 명제 원자 $P$와 같다.

**타입 규칙.** 판단 $\Delta \vdash t : S$와 $\Delta \vdash A\ \mathsf{prop}$은 환경 $E$의 시그니처에 대해 다음으로 정의한다.

$$
\dfrac{x : S \in \Delta}{\Delta \vdash x : S}
\qquad
\dfrac{f : S_1 \to \cdots \to S_n \to S \in E \qquad \Delta \vdash t_i : S_i\ (1 \le i \le n)}{\Delta \vdash f(t_1, \ldots, t_n) : S}
$$

$$
\dfrac{\Delta \vdash t_i : S_i\ (1 \le i \le n)}{\Delta \vdash P(t_1, \ldots, t_n)\ \mathsf{prop}}
\qquad
\dfrac{p : S_1 \to \cdots \to S_n \to \mathsf{Prop} \in E \qquad \Delta \vdash t_i : S_i}{\Delta \vdash p(t_1, \ldots, t_n)\ \mathsf{prop}}
$$

$$
\dfrac{\Delta, x : S \vdash A\ \mathsf{prop} \qquad x \notin \mathrm{dom}(\Delta) \qquad S \in E}{\Delta \vdash \forall x{:}S.\, A\ \mathsf{prop}}
\qquad
\dfrac{\Delta, x : S \vdash A\ \mathsf{prop} \qquad x \notin \mathrm{dom}(\Delta) \qquad S \in E}{\Delta \vdash \exists x{:}S.\, A\ \mathsf{prop}}
$$

$\bot$, $\land$, $\lor$, $\to$는 [3.4](#34-항)와 같다 (문맥 $\Delta$를 그대로 전달한다).

- **스키마 변수의 정체성.** 스키마 술어 변수는 이름과 인자 종의 열의 쌍 $(P, S_1 \cdots S_n)$으로 식별한다. 이름이 같아도 인자 종의 열이 다르면 다른 변수이다. $\mathrm{svars}(A)$는 $A$에 나타나는 스키마 변수 쌍의 집합이다 ([6.2](#62-원자-집합)의 $\mathrm{atoms}$의 일반화).
- **정규성.** 위 문법 밖의 STT 항은 L1 명제가 아니다. 즉 양화사의 인자가 아닌 곳의 람다 추상, β-redex, 람다가 아닌 인자에 적용된 양화사(예: $\forall_S\, p$), 부분 적용 항, $\mathsf{Prop}$이나 함수 타입에 대한 양화는 커널이 단편 위반 또는 타입 오류로 거부해야 한다.
- **닫힌 명제.** $\cdot \vdash A\ \mathsf{prop}$인 명제를 닫힌 명제라 한다. 선언의 명제는 닫힌 명제여야 한다. 스키마 술어 변수는 개체 변수가 아니므로 닫힌 명제에 나타날 수 있다.

### 12.5. 항의 동등성

L1 명제의 동등성 $A \equiv B$는 α-동치이다. 즉 속박 변수의 이름만 다른 명제는 같다.

- 정규 항은 β-정규형이므로, α-동치는 STT의 $\beta$-동치와 정규 항 위에서 일치한다.
- 커널은 α-동치 외의 동등성(η-변환, 정의 전개, 등식 추론 등)을 사용해서는 안 된다.

### 12.6. 치환과 인스턴스화

**개체 대입.** $A[t/x]$는 명제 $A$에서 자유 변수 $x$를 개체 항 $t$로 바꾸는 포획 회피(Capture-avoiding) 대입이다. 필요하면 $A$의 속박 변수 이름을 먼저 바꾼다. $\Delta, x : S \vdash A\ \mathsf{prop}$이고 $\Delta \vdash t : S$이면 $\Delta \vdash A[t/x]\ \mathsf{prop}$이다. $A[t/x]$는 β-redex $(\lambda x{:}S.\, A)\ t$를 줄인 결과이며 다시 정규 항이다.

**스키마 치환.** 스키마 치환 $\sigma$는 스키마 변수 쌍을 문맥 $\Delta$의 술어 추상으로 보내는 유한 부분 함수이다.

$$
\sigma = [(P_1, \bar S_1) \mapsto \lambda \bar x_1.\, B_1, \ \ldots] \qquad (\Delta, \bar x_i : \bar S_i \vdash B_i\ \mathsf{prop})
$$

$\bar x_i$의 길이와 종은 $\bar S_i$와 같아야 한다. 인자가 없는 변수의 값은 명제 $B_i$ 자체이다 (L0의 치환과 같다).

닫힌 명제 $A$에 대한 적용 $A[\sigma]$는 동시 치환이며, 다음과 같이 정의한다.

$$
\begin{array}{lcll}
P(t_1, \ldots, t_n)[\sigma] & = & B[t_1/x_1, \ldots, t_n/x_n] & (\sigma(P, \bar S) = \lambda x_1 \ldots x_n.\, B) \\
P(t_1, \ldots, t_n)[\sigma] & = & P(t_1, \ldots, t_n) & ((P, \bar S) \notin \mathrm{dom}(\sigma)) \\
(\forall y{:}S.\, A)[\sigma] & = & \forall y{:}S.\, A[\sigma] & (y \text{는 } \sigma \text{의 값에 자유롭게 나타나지 않도록 이름을 바꾼다}) \\
\end{array}
$$

$\exists$, $\bot$, 술어 기호, 이항 연산자는 구조적으로 전달한다. $\bar S$는 해당 출현의 인자 종의 열이며, $B[t_1/x_1, \ldots]$는 동시 개체 대입이다.

- $\Delta \vdash A[\sigma]\ \mathsf{prop}$이 성립한다. 스키마 변수 $P(\ldots)$를 술어 추상으로 바꾼 뒤 β-줄임을 한 번 하는 것이므로 결과는 정규 항이다.
- 인스턴스화 조건은 [6.3](#63-인스턴스화-조건)을 $\mathrm{dom}(\sigma) \subseteq \mathrm{svars}(A)$로 일반화한다.
- **선언 명제의 이름 유일성.** 선언의 명제 $A$에서 같은 이름의 스키마 변수는 한 가지 인자 종의 열로만 나타나야 한다. 따라서 선언에 대한 치환은 변수 이름만으로 정의역을 지정할 수 있다. 위반한 선언은 거부해야 한다.

### 12.7. 환경

L1 환경은 [7.1](#71-선언)의 선언에 다음 두 종류를 더한다.

$$
\begin{array}{rcl}
E & ::= & \cdots \mid E, \mathsf{sort}\ S \mid E, \mathsf{const}\ c : S_1 \to \cdots \to S_n \to \rho
\end{array}
$$

적격성 ([7.2](#72-환경-적격성)에 추가):

1. $E\ \mathsf{env}$이고 $S$가 $E$에 선언되지 않은 이름이면 $E, \mathsf{sort}\ S$는 적격하다.
2. $E\ \mathsf{env}$이고 $c$가 $E$에 선언되지 않은 이름이며, $S_1, \ldots, S_n$과 ($\rho$가 종이면) $\rho$가 $E$에 선언된 종이면 $E, \mathsf{const}\ c : \ldots$는 적격하다.
3. 공리와 정리의 명제 $A$는 $E$에서 닫힌 명제($\cdot \vdash A\ \mathsf{prop}$)여야 하며, [12.6](#126-치환과-인스턴스화)의 이름 유일성을 만족해야 한다.

- 종과 상수는 자신보다 앞에 선언된 종만 사용할 수 있다. 명제는 자신보다 앞에 선언된 종과 상수만 사용할 수 있다.
- `sort`와 `const` 선언은 허용 공리 정책([8.3](#83-공리-허용-정책))의 대상이 아니다. 상수에 관한 성질은 공리로만 도입할 수 있으며, 그 공리는 허용 정책을 따른다.
- 선언된 명제의 스키마 변수는 [7.1](#71-선언)과 같이 스키마적으로 해석한다. 종과 상수는 스키마적이지 않다.

### 12.8. 판단과 추론 규칙

**문맥.** 가정 문맥 $\Gamma$는 $\Delta$에 대해 적격해야 한다: 모든 $h : A \in \Gamma$에 대해 $\Delta \vdash A\ \mathsf{prop}$이고, 가정 이름은 서로 다르다. 판단은 $E; \Delta; \Gamma \vdash A$이며 $\Delta \vdash A\ \mathsf{prop}$을 전제로 한다. 개체 변수와 가정 이름은 서로 다른 이름 공간에 속한다.

**L0 규칙의 확장.** [8.1](#81-규칙)의 규칙 10개는 모든 판단에 같은 $\Delta$를 더해 그대로 사용한다. 규칙이 결론이나 가정으로 새로 도입하는 명제($\lor\mathrm{I}_1$의 $B$, $\lor\mathrm{I}_2$의 $A$, $\to\mathrm{I}$의 $A$, $\bot\mathrm{E}$의 $A$)는 $\Delta$에서 적격해야 한다.

**양화사 규칙.**

$$
\dfrac{E; \Delta, x : S; \Gamma \vdash A}{E; \Delta; \Gamma \vdash \forall x{:}S.\, A}\,(\forall\mathrm{I}) \quad x \notin \mathrm{dom}(\Delta)
\qquad\qquad
\dfrac{E; \Delta; \Gamma \vdash \forall x{:}S.\, A \qquad \Delta \vdash t : S}{E; \Delta; \Gamma \vdash A[t/x]}\,(\forall\mathrm{E})
$$

$$
\dfrac{\Delta \vdash t : S \qquad E; \Delta; \Gamma \vdash A[t/x]}{E; \Delta; \Gamma \vdash \exists x{:}S.\, A}\,(\exists\mathrm{I}) \quad \Delta, x : S \vdash A\ \mathsf{prop}
$$

$$
\dfrac{E; \Delta; \Gamma \vdash \exists x{:}S.\, A \qquad E; \Delta, x : S; \Gamma, h : A \vdash C}{E; \Delta; \Gamma \vdash C}\,(\exists\mathrm{E}) \quad x \notin \mathrm{dom}(\Delta),\ h \notin \mathrm{dom}(\Gamma),\ \Delta \vdash C\ \mathsf{prop}
$$

- **고유 변수 조건.** $\forall\mathrm{I}$에서 $\Gamma$는 $\Delta$에 대해 적격하므로 $x$는 $\Gamma$에 자유롭게 나타나지 않는다. $\exists\mathrm{E}$의 조건 $\Delta \vdash C\ \mathsf{prop}$은 $x$가 결론 $C$에 나타나지 않음을 뜻한다. 이 조건을 위반한 도출은 거부해야 한다.
- $\exists\mathrm{I}$의 결론은 전제의 결론만으로 결정되지 않으므로, 규칙 적용에 술어 $\lambda x.\, A$와 증인 $t$를 기록해야 한다 ([12.11](#1211-결론-재계산에-필요한-정보-참고)).

**인스턴스화.**

$$
\dfrac{\mathsf{theorem}\ n : A \in E \qquad \mathrm{dom}(\sigma) \subseteq \mathrm{svars}(A) \qquad \sigma \text{의 값이 } \Delta \text{에서 적격}}{E; \Delta; \Gamma \vdash A[\sigma]}\,(\mathrm{Thm})
$$

$\mathrm{Ax}$도 같은 형태이다. L1 규칙은 L0 규칙 12개와 양화사 규칙 4개($\forall\mathrm{I}$, $\forall\mathrm{E}$, $\exists\mathrm{I}$, $\exists\mathrm{E}$)이며, 커널은 이 외의 추론을 허용해서는 안 된다.

**공리 의존성.** [8.4](#84-공리-의존성)를 그대로 따른다. 양화사 규칙은 전제 도출들의 의존 공리 집합의 합집합을 갖는다.

**정리의 증명**은 빈 개체 문맥과 빈 가정 문맥 $E; \cdot; \cdot$에서 시작해야 한다.

### 12.9. 메타 성질

이 절은 비규범적이다.

| 성질             | 내용                                                                                                                                                                                                           |
| ---------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 체계             | 공리 없는 환경에서 L1 규칙은 문맥을 명시한 다종 직관주의 일차 자연 연역(NJ)이다.                                                                                                                               |
| 빈 정의역        | 종의 거주성을 가정하지 않으므로, 공리 없는 환경에서 일반적으로 $(\forall x{:}S.\, A) \to \exists x{:}S.\, A$와 $(\forall x{:}S.\, P) \to P$는 도출되지 않는다. $S$의 닫힌 항(예: 개체 상수)이 있으면 도출된다. |
| 일관성           | 공리 없는 환경, 또는 `classical.*` 공리만 있는 환경에서 $\cdot; \cdot \vdash \bot$는 도출되지 않는다.                                                                                                          |
| 선언의 보존성    | `sort`, `const` 선언을 추가해도 기존 시그니처의 명제 중 도출 가능한 것은 늘어나지 않는다.                                                                                                                      |
| L0에 대한 보존성 | L0 명제가 L1에서 도출 가능하면 L0에서도 도출 가능하다 (직관주의 일차 논리의 부분식 성질).                                                                                                                      |
| 치환 닫힘        | $E; \Delta; \Gamma \vdash A$이면 스키마 치환과 개체 대입에 대해 닫혀 있다. 따라서 $\mathrm{Thm}$은 보존적이다.                                                                                                 |
| 고전 확장        | `classical.em`을 허용하면 $P \mapsto$ 임의의 L1 명제로 인스턴스화할 수 있으므로 고전 일차 논리를 얻는다.                                                                                                       |

### 12.10. L0과의 관계

- L0 명제는 인자가 없는 스키마 변수만 쓰고 양화사가 없는 L1 명제이다. L0의 치환과 $\mathrm{atoms}$는 [12.6](#126-치환과-인스턴스화)의 특수한 경우이다.
- L0 도출은 $\Delta = \cdot$인 L1 도출이다. 따라서 L0에서 수락된 선언은 L1에서도 수락되어야 한다.
- [9. 고전 원리](#9-고전-원리)의 공리 스키마는 바뀌지 않는다. `classical.em`의 $P$는 인자가 없는 스키마 변수이다.

### 12.11. 결론 재계산에 필요한 정보 (참고)

이 절은 비규범적이다. [8.5](#85-결론-재계산에-필요한-정보-참고)에 다음을 더한다.

| 규칙                          | 규칙 적용에 기록해야 하는 정보                         |
| ----------------------------- | ------------------------------------------------------ |
| $\forall\mathrm{I}$           | 종 $S$ (변수 이름은 인코딩에 따라 필요 없음)           |
| $\forall\mathrm{E}$           | 개체 항 $t$                                            |
| $\exists\mathrm{I}$           | 술어 $\lambda x{:}S.\, A$, 증인 $t$                    |
| $\exists\mathrm{E}$           | 가정 이름 $h$                                          |
| $\mathrm{Thm}$, $\mathrm{Ax}$ | 선언 이름과 스키마 치환 (인자가 있는 변수는 술어 추상) |

### 12.12. 예제

예제는 비규범적이다. 환경에 $\mathsf{sort}\ U$, $\mathsf{const}\ a : U$, $\mathsf{const}\ \mathit{Even} : U \to \mathsf{Prop}$이 있고, $P$, $Q$는 인자 종이 $U$인 스키마 술어 변수라 하자.

**(1) 전칭 분배 $(\forall x{:}U.\, P(x) \land Q(x)) \to \forall x{:}U.\, P(x)$**

$\Gamma = h : \forall x{:}U.\, P(x) \land Q(x)$

$$
\begin{array}{lll}
1. & y : U;\ \Gamma \vdash \forall x{:}U.\, P(x) \land Q(x) & (\mathrm{Hyp}\ h) \\
2. & y : U;\ \Gamma \vdash P(y) \land Q(y) & (\forall\mathrm{E}\ y,\ 1) \\
3. & y : U;\ \Gamma \vdash P(y) & (\land\mathrm{E}_1\ 2) \\
4. & \cdot;\ \Gamma \vdash \forall y{:}U.\, P(y) & (\forall\mathrm{I}\ y : U,\ 3) \\
5. & \cdot;\ \cdot \vdash (\forall x{:}U.\, P(x) \land Q(x)) \to \forall x{:}U.\, P(x) & (\to\mathrm{I}\ h,\ 4)
\end{array}
$$

4의 결론은 α-동치에 따라 $\forall x{:}U.\, P(x)$와 같다.

**(2) $(\exists x{:}U.\, P(x)) \to \lnot \forall x{:}U.\, \lnot P(x)$**

$\Gamma = h_1 : \exists x{:}U.\, P(x),\ h_2 : \forall x{:}U.\, P(x) \to \bot$

$$
\begin{array}{lll}
1. & \cdot;\ \Gamma \vdash \exists x{:}U.\, P(x) & (\mathrm{Hyp}\ h_1) \\
2. & y : U;\ \Gamma, k : P(y) \vdash \forall x{:}U.\, P(x) \to \bot & (\mathrm{Hyp}\ h_2) \\
3. & y : U;\ \Gamma, k : P(y) \vdash P(y) \to \bot & (\forall\mathrm{E}\ y,\ 2) \\
4. & y : U;\ \Gamma, k : P(y) \vdash P(y) & (\mathrm{Hyp}\ k) \\
5. & y : U;\ \Gamma, k : P(y) \vdash \bot & (\to\mathrm{E}\ 3,\ 4) \\
6. & \cdot;\ \Gamma \vdash \bot & (\exists\mathrm{E}\ y, k,\ 1,\ 5) \\
7. & \cdot;\ \cdot \vdash (\exists x{:}U.\, P(x)) \to (\forall x{:}U.\, P(x) \to \bot) \to \bot & (\to\mathrm{I}\ h_2,\ \to\mathrm{I}\ h_1,\ 6)
\end{array}
$$

**(3) 증인을 사용한 존재 도입 $\mathit{Even}(a) \to \exists x{:}U.\, \mathit{Even}(x)$**

$$
\begin{array}{lll}
1. & \cdot;\ h : \mathit{Even}(a) \vdash \mathit{Even}(a) & (\mathrm{Hyp}\ h) \\
2. & \cdot;\ h : \mathit{Even}(a) \vdash \exists x{:}U.\, \mathit{Even}(x) & (\exists\mathrm{I}\ \lambda x.\, \mathit{Even}(x),\ a,\ 1) \\
3. & \cdot;\ \cdot \vdash \mathit{Even}(a) \to \exists x{:}U.\, \mathit{Even}(x) & (\to\mathrm{I}\ h,\ 2)
\end{array}
$$

**(4) 술어 인스턴스화.** 환경에 (1)이 정리 $\mathit{all\_and\_left}$로 있을 때, $\mathrm{Thm}$과 $\sigma = [P \mapsto \lambda z.\, \mathit{Even}(z),\ Q \mapsto \lambda z.\, \bot]$는 $(\forall x{:}U.\, \mathit{Even}(x) \land \bot) \to \forall x{:}U.\, \mathit{Even}(x)$를 도출한다.

**(5) 거부되어야 하는 도출**

| 도출                                                                                          | 거부 사유                                                                                 |
| --------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------- |
| $\exists\mathrm{E}$의 두 번째 전제 결론이 $P(y)$ (증인 변수 $y$가 결론으로 유출)              | 고유 변수 조건 위반 ($\Delta \nvdash C\ \mathsf{prop}$)                                   |
| $h : P(y)$를 가정한 뒤 $\forall\mathrm{I}$로 $\forall y.\, P(y)$ 도출                         | 표현 불가: $h : P(y)$를 가진 $\Gamma$는 $y \notin \mathrm{dom}(\Delta)$에서 적격하지 않음 |
| $\forall\mathrm{E}$에서 종이 $V \ne U$인 항으로 $\forall x{:}U.\, A$를 인스턴스화             | 타입 오류                                                                                 |
| $\cdot;\ \cdot \vdash \exists x{:}U.\, \top$을 증인 없이 주장 (공리 없음, $U$의 닫힌 항 없음) | 도출 불가 ($\exists\mathrm{I}$에 쓸 항이 없음)                                            |
| 선언 명제에 자유 변수 $x$가 있음 ($\mathit{Even}(x)$)                                         | 닫힌 명제가 아님                                                                          |
| 선언 명제 $P \land P(a)$ (같은 이름 $P$가 인자 0개와 1개로 쓰임)                              | 스키마 변수 이름 유일성 위반                                                              |
| $\forall_U\ \mathit{Even}$ (람다가 아닌 인자), $(\lambda x.\, \mathit{Even}(x))\ a$ (β-redex) | 정규 L1 항이 아님 (단편 위반)                                                             |
| 앞에 선언되지 않은 종 $V$나 상수를 사용                                                       | 미선언 선언 참조                                                                          |
| $\mathrm{Thm}$에서 인자 종이 $U$인 $P$에 $\lambda z{:}V.\, B$를 대입                          | 타입 오류                                                                                 |

### 12.13. 개정 기록

[specification.md §10](specification.md#10-변경-관리)에 따라 이 개정의 이유, 신뢰 기반에 미치는 영향, 추가할 실패 사례 테스트를 기록한다.

- **이유:** 로드맵 M3의 첫 단계. 산술(L2–L3)에 필요한 개체 항과 양화사를 도입한다.
- **신뢰 기반 영향:** 커널에 항의 타입 검사, de Bruijn 이동(Shift)과 대입, 4개 규칙, 스키마 술어 인스턴스화가 추가된다. L0 검사 경로와 기존 L0 인증서의 해시는 바뀌지 않아야 한다.
- **추가할 실패 사례 테스트 (커널 구현 시):** [12.12](#1212-예제) (5)의 각 행, 정의되지 않은 de Bruijn 인덱스, `forall` 노드의 잘못된 종, $\exists\mathrm{E}$의 신선하지 않은 가정 이름, L0 번들 안의 L1 구성 요소, 증인 항과 술어가 전제 결론과 맞지 않는 $\exists\mathrm{I}$.

## 13. 단편 L2: 등식

> **상태:** 확정 · 구현됨 (커널: [kernel-spec.md §14](kernel-spec.md#14-단편-l2-인코딩과-검사), DSL: [language-spec.md §13](language-spec.md#13-단편-l2-dsl)). 이 절은 [specification.md §4.4](specification.md#44-확장-경로)의 L2 단계를 정의한다. 이 절에서 정하지 않은 사항은 §12의 L1을 따른다.

### 13.1. 범위

L2는 L1에 같은 종의 개체 항 사이의 등식과, 반사·대입 두 규칙을 더한다.

| 추가                                                           | 계속 제외 (후속 단편)                              |
| -------------------------------------------------------------- | -------------------------------------------------- |
| 선언된 각 종 $S$의 등식 상수 $=_S : S \to S \to \mathsf{Prop}$ | 명제 사이의 등식 (동치는 $\leftrightarrow$로 표현) |
| 반사 규칙 $=\mathrm{I}$, 대입 규칙 $=\mathrm{E}$               | 함수 외연성, 정의에 의한 등식(δ), 계산에 의한 등식 |
| 대칭·추이·합동의 파생 규칙 (비규범)                            | 자연수와 귀납 원리 (L3)                            |

L1의 모든 명제와 도출은 L2에서도 같은 의미로 유효해야 한다.

### 13.2. 설계 결정 요약

| 항목               | 결정                                                                                                        | 근거                                                                                                  |
| ------------------ | ----------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------- |
| 등식의 표현        | 종마다 원시 상수 $=_S$를 둔다. 종이 선언되면 시그니처에 포함되며 따로 선언하지 않는다 (양화사 상수와 같다). | 일차 단편. 등식의 종이 항의 종으로 정해진다.                                                          |
| 등식의 대상        | 같은 종의 개체 항 사이에서만 쓸 수 있다. 명제 사이의 등식은 없다.                                           | $\mathsf{Prop}$에 대한 양화가 없는 L2에서 명제 등식은 동치로 충분하다.                                |
| 기본 규칙          | 반사($=\mathrm{I}$)와 Leibniz 대입($=\mathrm{E}$) 둘뿐이다.                                                 | 커널 규칙 수를 최소화한다. 대칭·추이·합동은 이 둘로 도출된다.                                         |
| 대입 위치 지정     | $=\mathrm{E}$는 대입할 위치를 술어 추상 $\lambda x{:}S.\, A$(동기, motive)로 명시한다.                      | 어느 출현을 바꾸는지 커널이 추측하지 않는다. [12.6](#126-치환과-인스턴스화)의 개체 대입을 재사용한다. |
| 항의 동등성        | 바뀌지 않는다. 커널은 등식을 변환(conversion)에 쓰지 않으며, $t \equiv u$는 계속 α-동치이다.                | 등식 추론은 항상 명시적인 규칙 적용으로만 일어난다.                                                   |
| 등식의 결정 가능성 | 가정하지 않는다. $t = u \lor \lnot(t = u)$는 `classical.em`을 인스턴스화해야 얻는다.                        | 직관주의 기본 규칙을 유지한다.                                                                        |

### 13.3. 명제와 타입 규칙

[12.4](#124-항과-명제)의 명제 문법에 다음을 더한다.

$$
\begin{array}{rcll}
A, B & ::= & \cdots \mid t =_S u & (=_S\ t\ u)
\end{array}
$$

$$
\dfrac{\Delta \vdash t : S \qquad \Delta \vdash u : S}{\Delta \vdash t =_S u\ \mathsf{prop}}
$$

- 종 첨자는 항의 종으로 정해지므로 표기에서 생략할 수 있다 ($t = u$).
- 등식은 스키마 변수가 아니다. 스키마 치환([12.6](#126-치환과-인스턴스화))은 등식 안의 개체 항을 구조적으로 대입할 뿐 등식 자체를 바꾸지 않는다.
- 개체 대입 $(t = u)[s/x] = (t[s/x] = u[s/x])$이다.

### 13.4. 추론 규칙

$$
\dfrac{\Delta \vdash t : S}{E; \Delta; \Gamma \vdash t =_S t}\,(=\mathrm{I})
\qquad\qquad
\dfrac{E; \Delta; \Gamma \vdash t =_S u \qquad E; \Delta; \Gamma \vdash A[t/x]}{E; \Delta; \Gamma \vdash A[u/x]}\,(=\mathrm{E}) \quad \Delta, x : S \vdash A\ \mathsf{prop}
$$

- $=\mathrm{E}$의 동기(motive) $\lambda x{:}S.\, A$는 $t$를 $u$로 바꿀 위치에만 $x$를 둔다. $A$에 $t$가 다른 곳에 남아 있어도 그 위치는 바뀌지 않는다.
- $=\mathrm{E}$의 결론은 전제만으로 결정되지 않으므로 규칙 적용에 동기를 기록해야 한다 ([13.8](#138-결론-재계산에-필요한-정보-참고)).
- L2 규칙은 L1 규칙 16개와 등식 규칙 2개이며, 커널은 이 외의 추론을 허용해서는 안 된다. 공리 의존성은 [8.4](#84-공리-의존성)를 따른다 (두 규칙은 전제 도출의 합집합).

### 13.5. 파생 규칙

이 절은 비규범적이다. 다음 규칙은 커널 규칙이 아니며, 증명 생성기가 $=\mathrm{I}$와 $=\mathrm{E}$로 전개한다.

| 파생 규칙   | 형태                                | 전개                                                                                |
| ----------- | ----------------------------------- | ----------------------------------------------------------------------------------- |
| 대칭        | $t = u \Rightarrow u = t$           | $=\mathrm{E}$ (동기 $\lambda x.\, x = t$, $t = u$, $=\mathrm{I}\ t$)                |
| 추이        | $t = u,\ u = v \Rightarrow t = v$   | $=\mathrm{E}$ (동기 $\lambda x.\, t = x$, $u = v$, $t = u$)                         |
| 합동        | $t = u \Rightarrow s[t/y] = s[u/y]$ | $=\mathrm{E}$ (동기 $\lambda x.\, s[t/y] = s[x/y]$, $t = u$, $=\mathrm{I}\ s[t/y]$) |
| 역방향 대입 | $u = t,\ A[t/x] \Rightarrow A[u/x]$ | 대칭 뒤 $=\mathrm{E}$                                                               |

### 13.6. 메타 성질

이 절은 비규범적이다.

| 성질             | 내용                                                                                                          |
| ---------------- | ------------------------------------------------------------------------------------------------------------- |
| 체계             | 공리 없는 환경에서 L2 규칙은 등식을 가진 다종 직관주의 일차 자연 연역이다.                                    |
| 일관성           | 공리 없는 환경, 또는 `classical.*` 공리만 있는 환경에서 $\cdot; \cdot \vdash \bot$는 도출되지 않는다.         |
| L1에 대한 보존성 | 등식을 포함하지 않는 L1 명제가 L2에서 도출 가능하면 L1에서도 도출 가능하다.                                   |
| 치환 닫힘        | 개체 대입과 스키마 치환에 대해 닫혀 있다 ([12.9](#129-메타-성질)와 같다). 따라서 $\mathrm{Thm}$은 보존적이다. |
| 서로 다른 상수   | 공리 없이는 서로 다른 상수 $a \ne b$를 도출할 수 없다. 구별이 필요하면 공리로 선언한다.                       |

### 13.7. L1과의 관계

- L1 명제와 도출은 등식을 쓰지 않는 L2 명제와 도출이다. 따라서 L1에서 수락된 선언은 L2에서도 수락되어야 한다.
- L1의 개체 대입과 스키마 치환은 등식 명제에 구조적으로 확장된다.

### 13.8. 결론 재계산에 필요한 정보 (참고)

이 절은 비규범적이다. [12.11](#1211-결론-재계산에-필요한-정보-참고)에 다음을 더한다.

| 규칙          | 규칙 적용에 기록해야 하는 정보 |
| ------------- | ------------------------------ |
| $=\mathrm{I}$ | 개체 항 $t$                    |
| $=\mathrm{E}$ | 동기 $\lambda x{:}S.\, A$      |

### 13.9. 예제

예제는 비규범적이다. 환경에 $\mathsf{sort}\ U$, $\mathsf{const}\ f : U \to U$, $\mathsf{const}\ \mathit{Even} : U \to \mathsf{Prop}$이 있다고 하자.

**(1) 대칭 $\forall x\, y{:}U.\, x = y \to y = x$**

$\Delta = x : U, y : U$, $\Gamma = h : x = y$

$$
\begin{array}{lll}
1. & \Delta;\ \Gamma \vdash x = y & (\mathrm{Hyp}\ h) \\
2. & \Delta;\ \Gamma \vdash x = x & (=\mathrm{I}\ x) \\
3. & \Delta;\ \Gamma \vdash y = x & (=\mathrm{E}\ \lambda z.\, z = x,\ 1,\ 2) \\
4. & \cdot;\ \cdot \vdash \forall x\, y{:}U.\, x = y \to y = x & (\to\mathrm{I}\ h,\ \forall\mathrm{I}\ y,\ \forall\mathrm{I}\ x,\ 3)
\end{array}
$$

3에서 $A = (z = x)$이므로 $A[x/z] = (x = x)$, $A[y/z] = (y = x)$이다.

**(2) 술어의 대입 $\forall x\, y{:}U.\, x = y \to \mathit{Even}(f(x)) \to \mathit{Even}(f(y))$**

$\Delta = x : U, y : U$, $\Gamma = h_1 : x = y,\ h_2 : \mathit{Even}(f(x))$

$$
\begin{array}{lll}
1. & \Delta;\ \Gamma \vdash \mathit{Even}(f(y)) & (=\mathrm{E}\ \lambda z.\, \mathit{Even}(f(z)),\ \mathrm{Hyp}\ h_1,\ \mathrm{Hyp}\ h_2)
\end{array}
$$

**(3) 거부되어야 하는 도출**

| 도출                                                              | 거부 사유                                        |
| ----------------------------------------------------------------- | ------------------------------------------------ |
| $a =_U b$에서 $a : U$, $b : V$ ($U \ne V$)                        | 타입 오류 (양변의 종이 다름)                     |
| $=\mathrm{E}$의 두 번째 전제 결론이 동기에 $t$를 대입한 것과 다름 | 규칙 전제 불일치                                 |
| $=\mathrm{E}$의 첫 번째 전제가 등식이 아님                        | 규칙 전제 불일치                                 |
| $=\mathrm{E}$의 동기 변수의 종이 등식의 종과 다름                 | 타입 오류                                        |
| $P = Q$ ($P$, $Q$는 명제)                                         | 단편 위반 또는 형식 오류 (명제는 개체 항이 아님) |
| L1 번들에서 등식 사용                                             | 단편 위반                                        |
| 공리 없이 $a = b \to \bot$ 또는 $f(a) = a$ 주장                   | 도출 불가                                        |

### 13.10. 개정 기록

- **이유:** 로드맵 M3의 두 번째 단계. 산술(L3)의 정의 방정식과 귀납 증명에 등식이 필요하다.
- **신뢰 기반 영향:** 커널에 명제 태그 하나와 규칙 2개가 추가된다. 두 규칙은 L1의 타입 검사와 개체 대입($\mathrm{inst}$)만 사용한다. L0·L1 검사 경로와 기존 인증서의 해시는 바뀌지 않아야 한다.
- **추가할 실패 사례 테스트 (커널 구현 시):** [13.9](#139-예제) (3)의 각 행, 동기에 범위를 벗어난 인덱스, `eq_refl`의 잘못된 항, L0·L1 번들 안의 등식, 등식을 이용한 정리의 스키마 인스턴스화.

## 14. 단계 L3: 자연수와 귀납

> **상태:** 확정 · 구현됨 (허용 목록: [kernel-spec.md §15](kernel-spec.md#15-단계-l3-표준-산술-공리), 라이브러리·전술: [language-spec.md §14](language-spec.md#14-단계-l3-dsl-자연수)). 이 절은 [specification.md §4.4](specification.md#44-확장-경로)의 L3 단계를 정의한다. 이 절에서 정하지 않은 사항은 §13의 L2를 따른다.

### 14.1. 범위

L3는 새 추론 규칙이나 새 항 구성 요소를 도입하지 않는다. L3는 **L2 위에 표준 산술 Theory `arith`의 선언과 공리를 더한 단계**이다.

| 추가                                                           | 계속 제외                                                     |
| -------------------------------------------------------------- | ------------------------------------------------------------- |
| 표준 종 `arith.Nat`, 상수 `zero`, `succ`, `add`, `mul`         | 새 커널 규칙, 새 인증서 태그나 단편 값                        |
| 페아노 공리 6개와 귀납 공리 스키마 1개 (표준 허용 목록에 등록) | 정의 선언과 원시 재귀에 의한 함수 정의 (δ-전개)               |
| 계산 규칙이 아닌 등식 공리로서의 덧셈·곱셈 정의 방정식         | 정수, 유리수, 순서 관계, 뺄셈·나눗셈 (라이브러리 정리로 이후) |

### 14.2. 설계 결정 요약

| 항목          | 결정                                                                                             | 근거                                                                                  |
| ------------- | ------------------------------------------------------------------------------------------------ | ------------------------------------------------------------------------------------- |
| 도입 방식     | 커널 규칙이 아니라 이름 있는 공리로 도입한다.                                                    | 커널 코드를 늘리지 않는다. 신뢰 대상이 검토 가능한 고정 공리 목록이 된다.             |
| 귀납 원리     | 인자 종이 `arith.Nat`인 스키마 술어 변수 $P$에 대한 공리 스키마 하나로 둔다.                     | L1의 술어 추상 인스턴스화로 모든 귀납 사례를 얻는다 ([12.6](#126-치환과-인스턴스화)). |
| 덧셈·곱셈     | 상수와 정의 방정식 공리로 둔다. 커널은 계산하지 않는다.                                          | δ-전개 없이 일차 페아노 산술(PA)을 얻는다. 계산은 등식 추론으로 한다.                 |
| 허용 정책     | 7개 공리를 `classical.em`과 함께 표준 허용 목록 `STANDARD_AXIOMS`에 이름과 선언 해시로 등록한다. | 공리 사용은 의존 공리 집합으로 추적된다 ([8.4](#84-공리-의존성)).                     |
| 직관주의/고전 | 기본 규칙만 쓰면 하이팅 산술(HA), `classical.em`을 함께 쓰면 PA이다.                             | 고전 원리의 사용이 계속 드러난다.                                                     |
| 인증서 단편   | 새 단편 값을 두지 않는다. 산술을 쓰는 인증서는 등식을 쓰므로 `"L2"`이다.                         | 커널이 받는 구성 요소가 L2와 같다.                                                    |

### 14.3. 표준 선언

`arith` Theory는 다음 순서로 선언한다. 이름은 정확히 아래와 같아야 한다 (공리의 선언 해시가 이 이름을 포함하기 때문이다).

| 선언                                                                                  | 의미          |
| ------------------------------------------------------------------------------------- | ------------- |
| $\mathsf{sort}\ \mathtt{arith.Nat}$                                                   | 자연수        |
| $\mathsf{const}\ \mathtt{arith.zero} : \mathit{Nat}$                                  | $0$           |
| $\mathsf{const}\ \mathtt{arith.succ} : \mathit{Nat} \to \mathit{Nat}$                 | 후자 $S$      |
| $\mathsf{const}\ \mathtt{arith.add} : \mathit{Nat} \to \mathit{Nat} \to \mathit{Nat}$ | 덧셈 $+$      |
| $\mathsf{const}\ \mathtt{arith.mul} : \mathit{Nat} \to \mathit{Nat} \to \mathit{Nat}$ | 곱셈 $\times$ |

아래에서 $m, n$은 $\mathit{Nat}$ 변수이고 $P$는 인자 종이 $\mathit{Nat}$인 스키마 술어 변수이다.

| 공리                 | 명제                                                             |
| -------------------- | ---------------------------------------------------------------- |
| `arith.succ_ne_zero` | $\forall n.\, \lnot(S(n) = 0)$                                   |
| `arith.succ_inj`     | $\forall m\, n.\, S(m) = S(n) \to m = n$                         |
| `arith.add_zero`     | $\forall n.\, n + 0 = n$                                         |
| `arith.add_succ`     | $\forall m\, n.\, m + S(n) = S(m + n)$                           |
| `arith.mul_zero`     | $\forall n.\, n \times 0 = 0$                                    |
| `arith.mul_succ`     | $\forall m\, n.\, m \times S(n) = m \times n + m$                |
| `arith.induction`    | $P(0) \to (\forall n.\, P(n) \to P(S(n))) \to \forall n.\, P(n)$ |

- 공리의 정확한 원시 항과 선언 해시는 [kernel-spec.md §15](kernel-spec.md#15-단계-l3-표준-산술-공리)에서 정한다.
- `arith.induction`의 $P$는 스키마 변수이므로, $P \mapsto \lambda n.\, A$로 인스턴스화하면 임의의 명제 $A$에 대한 귀납 원리를 얻는다. $A$는 현재 개체 문맥의 변수(매개변수)를 포함할 수 있다.

### 14.4. 메타 성질

이 절은 비규범적이다.

| 성질             | 내용                                                                                                         |
| ---------------- | ------------------------------------------------------------------------------------------------------------ |
| 체계             | `classical.*` 없이 `arith.*`만 허용하면 하이팅 산술(HA), `classical.em`도 허용하면 일차 페아노 산술(PA)이다. |
| 일관성           | HA와 PA의 일관성은 표준적인 결과(Gentzen 등)에 의존한다. 커널은 이를 증명하지 않는다.                        |
| 결정 가능한 등식 | HA에서 $\forall m\, n.\, m = n \lor \lnot(m = n)$은 귀납으로 증명 가능하다. `classical.em`이 필요 없다.      |
| 불완전성         | PA는 불완전하다. 커널이 도출하지 못하는 참인 산술 명제가 있다.                                               |
| 보존성           | 산술 선언과 공리를 쓰지 않는 L2 증명의 의미는 바뀌지 않는다.                                                 |

### 14.5. 예제

예제는 비규범적이다. **$\forall n.\, 0 + n = n$** (덧셈의 왼쪽 항등원)

$\mathrm{Ax}\ \mathtt{arith.induction}$을 $[P \mapsto \lambda n.\, 0 + n = n]$으로 인스턴스화하면 다음을 얻는다.

$$
(0 + 0 = 0) \to (\forall n.\, 0 + n = n \to 0 + S(n) = S(n)) \to \forall n.\, 0 + n = n
$$

- 기저: $\mathtt{arith.add\_zero}$를 $0$에서 $\forall\mathrm{E}$.
- 귀납 단계: $h : 0 + n = n$에서 $\mathtt{arith.add\_succ}$로 $0 + S(n) = S(0 + n)$을 얻고, $h$로 $S(0 + n)$을 $S(n)$으로 대입한다 ($=\mathrm{E}$, 동기 $\lambda z.\, 0 + S(n) = S(z)$).
- 두 전제에 $\to\mathrm{E}$를 적용한다. 의존 공리 집합은 $\lbrace \mathtt{arith.add\_succ}, \mathtt{arith.add\_zero}, \mathtt{arith.induction} \rbrace$이다.

**거부되어야 하는 사례**

| 사례                                                                                               | 거부 사유                             |
| -------------------------------------------------------------------------------------------------- | ------------------------------------- |
| 명제가 다른 `arith.induction` (예: 기저 없는 귀납)                                                 | 표준 해시와 불일치: 미허용 공리       |
| `arith.succ`를 $\mathit{Nat} \to \mathit{Nat} \to \mathit{Nat}$으로 선언한 번들의 `arith.succ_inj` | 공리 명제의 타입 오류                 |
| 허용 목록에서 `arith.*`를 뺀 검증에서 산술 공리 사용                                               | 미허용 공리                           |
| 공리 없이 $\lnot(1 = 0)$ 주장                                                                      | 도출 불가 (`arith.succ_ne_zero` 필요) |

### 14.6. 개정 기록

- **이유:** 로드맵 M3의 마지막 단계. 자연수와 귀납 증명을 지원한다.
- **신뢰 기반 영향:** 커널 코드는 바뀌지 않는다. 표준 허용 목록에 공리 7개가 추가되며, 이 공리의 명제가 신뢰 기반에 포함된다. 기본 정책(`STANDARD_AXIOMS`)을 쓰는 모든 검증이 이 공리를 허용하게 된다.
- **추가할 테스트 (구현 시):** `arith` Theory 검증과 공리 해시가 표준 목록과 일치하는지, 귀납을 쓴 정리(예: $0 + n = n$, 덧셈의 교환법칙)의 수락과 의존 공리, [14.5](#145-예제)의 거부 사례, 산술 공리를 허용하지 않는 정책에서의 거부.

## 15. 단편 L2S: 종 매개변수

> **상태:** 확정 · 구현됨 (커널: [kernel-spec.md §16](kernel-spec.md#16-단편-l2s-종-매개변수), DSL: [language-spec.md §15](language-spec.md#15-단편-l2s-dsl-종-매개변수)). 이 절은 L2에 **종 매개변수**(sort parameters)를 더한 L2S를 정의한다. 이 절에서 정하지 않은 사항은 §13의 L2를 따른다. 이는 [specification.md §4.4](specification.md#44-확장-경로)의 L5(다형성) 가운데 종에 대한 스키마만을 앞당긴 것이다.

### 15.1. 목적

L1·L2에서는 양화사와 등식의 법칙(예: 등식의 대칭)을 종마다 따로 증명해야 했다. L2S에서는 공리와 정리가 종 매개변수 $\alpha_1, \dots, \alpha_k$를 가질 수 있으며, 한 번 증명한 정리를 모든 종에서 인스턴스화하여 쓴다. 이는 ML 계열의 prenex 다형성(rank-1)과 같다. 종 매개변수를 양화하는 명제나 다형 상수는 없다.

### 15.2. 판단과 선언

- 공리·정리 선언은 서로 다른 종 매개변수의 목록 $\bar{\alpha} = \alpha_1, \dots, \alpha_k$ ($k \ge 1$)를 가질 수 있다. $k = 0$이면 L2의 선언과 같다.
- 매개변수 $\bar{\alpha}$를 가진 선언에서, 종이 올 수 있는 모든 자리(양화사의 종, $\forall$I의 종, 스키마 술어 변수의 인자 종, 치환 값의 매개변수 종)에는 환경의 종이나 $\bar{\alpha}$의 매개변수를 쓸 수 있다. 판단은 $E; \bar{\alpha}; \Delta; \Gamma \vdash A$로 쓴다.
- 종 매개변수는 환경의 종과 구별되는 **추상 종**이다. 상수는 여전히 단형(monomorphic)이므로, 매개변수 종의 항은 그 종에 묶인 변수뿐이며 상수 $c : S_1 \to \dots$의 인자로 쓸 수 없다 ($\alpha \ne S_i$).
- 종 이름의 동일성은 이름의 동일성이다. 매개변수 이름은 단일 식별자이고 선언된 종의 정규 이름은 둘 이상의 성분을 가지므로 둘은 겹치지 않는다.

### 15.3. 인스턴스화

$\mathrm{Thm}$·$\mathrm{Ax}$ 규칙은 참조하는 선언 $n$의 종 매개변수 $\bar{\alpha}$에 대한 **종 대입** $\theta = [\alpha_1 \mapsto S_1, \dots, \alpha_k \mapsto S_k]$를 함께 받는다.

- $\theta$는 $n$의 모든 매개변수를 정확히 한 번씩 정해야 한다 (전체 함수).
- 각 $S_i$는 환경의 종이거나 현재 선언의 종 매개변수이다.
- 결론은 먼저 $n$의 명제에 $\theta$를 적용(양화사의 종 이름을 바꿈)하고, 그다음 L1의 스키마 치환 $\sigma$를 적용한 것이다. $\sigma$의 인자 종은 $\theta$를 적용한 서명과 같아야 한다.
- 서로 다른 매개변수가 같은 종으로 인스턴스화되어도 된다.

### 15.4. 메타 성질

| 성질         | 내용                                                                                                                                                                                                                                                                                                                          |
| ------------ | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 종 대입 닫힘 | $E; \bar{\alpha}; \Delta; \Gamma \vdash A$이고 $\theta$가 $\bar{\alpha}$의 종 대입이면, 같은 도출에 $\theta$를 적용한 것은 $\theta(\Delta); \theta(\Gamma) \vdash \theta(A)$의 도출이다. 규칙이 종에 대해 검사하는 것은 종 이름의 동일성뿐이며, 동일성은 대입으로 보존되기 때문이다 (서로 다른 매개변수가 같아져도 성립한다). |
| 보존성       | L2S의 정리를 인스턴스화한 결과는 그 인스턴스를 L2에서 직접 증명할 수 있는 명제이다 (위 성질로 도출을 옮긴다). 따라서 L2S는 L2에 새 정리를 더하지 않는다.                                                                                                                                                                      |
| 거주성       | 종 매개변수도 비어 있을 수 있는 종으로 취급한다. 매개변수 종의 원소 존재를 가정하는 규칙은 없다.                                                                                                                                                                                                                              |

### 15.5. 거부 사례

| 사례                                                      | 결과 |
| --------------------------------------------------------- | ---- |
| 선언하지 않은 종 매개변수를 명제나 증명에 사용            | 거부 |
| $\theta$가 매개변수를 빠뜨리거나 없는 매개변수를 정함     | 거부 |
| $\theta$의 값이 환경에 없는 종이거나 다른 선언의 매개변수 | 거부 |
| 매개변수 종의 변수를 단형 상수의 인자로 사용              | 거부 |
| $\theta$와 맞지 않는 인스턴스로 결론을 주장               | 거부 |

## 16. 확장 시 유의 사항

이 절은 L4 이후 개정을 위한 비규범적 메모이다.

- 종에 대한 스키마는 L2S(§15)로 도입되었다. 종을 양화하는 명제(rank-2 이상), 다형 상수와 다형 종(예: `List α`)은 다형성(L5)에서 검토한다.
- 정수, 유리수, 순서 관계 등은 L3 위의 정의된 개념으로 도입할 수 있으나, 정의 선언(δ)이 없으므로 현재는 새 상수와 공리로만 표현된다. 정의적 확장(원시 재귀 정의 등)을 보존적인 선언으로 도입할지 검토한다.
- 명제 양화(L4)가 도입되면 $\mathrm{Thm}$/$\mathrm{Ax}$의 스키마적 인스턴스화는 전칭 제거 규칙으로 대체할 수 있다. 이때 L0–L3 정리를 명시적 전칭 양화 정리로 변환하는 규칙을 정의해야 한다. 양화사 인자에 람다가 아닌 항이 허용되면 η-변환을 다시 검토해야 한다.
- 정의 선언과 δ-전개가 도입되면 축약 표기([4](#4-축약-표기))를 커널 정의로 옮길지 다시 결정해야 한다. 이 경우에도 기존 L0–L3 인증서는 원시 항만 포함하므로 재검증 가능해야 한다.

## 17. 단편 L2D: 정의

> **상태:** 확정 · 구현됨 (커널: [kernel-spec.md §18](kernel-spec.md#18-단편-l2d-정의), DSL: [language-spec.md §17](language-spec.md#17-단편-l2d-dsl-정의)). 이 절은 L2S에 **정의 선언**(δ)을 더한 L2D를 정의한다. 정의는 새 함수 기호와 그 정의 등식을 함께 도입하며, 보존적 확장이므로 정의 기호가 없는 명제에 대해 새 정리를 더하지 않는다. 이 절에서 정하지 않은 사항은 §15의 L2S를 따른다. §16의 "정의적 확장을 보존적 선언으로 도입할지 검토한다"는 이 절로 결정되었다.

### 17.1. 정의의 두 꼴

$f$는 환경에 없는 새 이름, $S_1, \dots, S_k$와 $R$는 환경의 종이다 ($k \ge 0$). $x_1, \dots, x_k$는 서로 다른 변수이고 $\bar{x} = x_1, \dots, x_k$이다.

| 꼴                 | 서명                                               | 정의 명제 $D_f$                                                                                      | 조건                                                                                                                                                |
| ------------------ | -------------------------------------------------- | ---------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------- |
| **명시 정의**      | $f : S_1 \to \dots \to S_k \to R$                  | $\forall \bar{x}.\, f(\bar{x}) = t$                                                                  | $t$는 종 $R$의 항이고, 자유 변수가 $\bar{x}$에 있으며, $f$를 담지 않는다.                                                                           |
| **원시 재귀 정의** | $f : S_1 \to \dots \to S_k \to \mathit{Nat} \to R$ | $(\forall \bar{x}.\, f(\bar{x}, 0) = g) \land (\forall \bar{x}\, \forall n.\, f(\bar{x}, S(n)) = h)$ | $g$는 자유 변수가 $\bar{x}$에 있고 $f$를 담지 않는다. $h$는 자유 변수가 $\bar{x}, n$에 있고, $f$는 오직 $f(\bar{x}, n)$ 꼴(재귀 호출)로만 나타난다. |

- $\mathit{Nat}, 0, S$는 표준 산술(§14)의 `arith.Nat`, `arith.zero`, `arith.succ`이다. 원시 재귀 정의는 환경에 표준 산술 공리 7개(§14.3)가 있을 때만 허용한다.
- $t, g, h$의 상수는 모두 $f$보다 앞서 선언된 것이다. 앞선 정의의 기호도 쓸 수 있다. 스키마 변수(원자, 술어 변수)는 쓸 수 없다.
- 결과가 명제인 정의(술어 정의)는 L2D에 포함하지 않는다. 축약 표기(§4)는 계속 메타 수준에서 펼친다.

### 17.2. 규칙

| 규칙             | 전제                   | 결론                | 의존 공리                                             |
| ---------------- | ---------------------- | ------------------- | ----------------------------------------------------- |
| $\mathrm{Def}_f$ | 환경에 정의 $f$가 있다 | $\Gamma \vdash D_f$ | 명시 정의는 없음, 원시 재귀 정의는 표준 산술 공리 7개 |

- $D_f$에는 스키마 변수가 없으므로 치환을 받지 않는다. 종 매개변수도 갖지 않는다.
- 원시 재귀 정의의 의존 공리를 표준 산술 공리로 두는 것은, 그 보존성이 산술의 공리에 기대기 때문이다(아래 17.3). 따라서 정의를 쓴 정리의 공리 의존 목록은 그 정리가 어떤 산술 위에서 성립하는지를 정직하게 보여 준다.

### 17.3. 메타 성질

| 성질                    | 내용                                                                                                                                                                                                                                                                                                                                                                               |
| ----------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 명시 정의의 보존성      | $D_f$를 쓰는 도출은 $f(\bar{u})$를 $t[\bar{u}/\bar{x}]$로 바꾸어 $f$ 없는 도출로 옮길 수 있다 (제거 가능성). 어떤 이론 위에서도 성립한다.                                                                                                                                                                                                                                          |
| 원시 재귀 정의의 보존성 | 헤이팅 산술(HA)과 페아노 산술(PA)에 원시 재귀 함수 기호와 그 정의 등식을 더한 이론은 원래 이론의 보존적 확장이다. 귀납 스키마는 새 기호를 담은 명제에도 쓸 수 있다. 이는 괴델의 β 함수로 원시 재귀 함수의 그래프를 $+$, $\cdot$만으로 표현하여 증명하는 알려진 결과이며, 이 문서에서 다시 증명하지 않는다. 이 증명은 표준 산술 공리 7개를 모두 쓰므로 17.2의 의존 공리가 이것이다. |
| 일관성 보존             | 위 두 성질에서, 정의를 더해도 $\bot$의 도출 가능성은 바뀌지 않는다.                                                                                                                                                                                                                                                                                                                |
| 기존 인증서             | L0–L2S 번들은 정의를 쓰지 않으므로 그대로 검증된다. 선언 해시도 바뀌지 않는다.                                                                                                                                                                                                                                                                                                     |

### 17.4. 거부 사례

| 사례                                                                                                                           | 결과 |
| ------------------------------------------------------------------------------------------------------------------------------ | ---- |
| 이미 있는 이름의 정의, 선언되지 않은 종이나 상수의 사용                                                                        | 거부 |
| $D_f$가 17.1의 두 꼴 가운데 어느 것과도 맞지 않음 (바인더의 종·순서가 서명과 다름, 좌변이 $f(\bar{x})$가 아님, 결과 종이 다름) | 거부 |
| 명시 정의의 $t$나 원시 재귀의 $g$에 $f$가 나타남 (순환 정의)                                                                   | 거부 |
| $h$에 $f(\bar{x}, n)$이 아닌 $f$의 적용이 나타남 (예: $f(\bar{x}, S(n))$, 인자의 순서가 다름)                                  | 거부 |
| 원시 재귀 정의인데 환경에 표준 산술 공리 7개가 없음                                                                            | 거부 |
| $\mathrm{Def}_f$로 $D_f$가 아닌 명제를 주장                                                                                    | 거부 |

## 18. 단편 L4: 고차 논리

> **상태:** 확정 · 구현됨 (M11, 2026-11-30 승인). 커널 인코딩: [kernel-spec.md §19](kernel-spec.md#19-단편-l4-고차-논리), DSL: [language-spec.md §18](language-spec.md#18-단편-l4-dsl-고차-논리). 이 절은 [specification.md §4.4](specification.md#44-확장-경로)의 L4 단계를 정의하며, 이 절에서 정하지 않은 사항은 §17의 L2D를 따른다. §16의 L4 관련 메모는 18.2와 18.8로 결정되었다.

### 18.1. 범위

L4는 L2D에 함수와 명제를 값으로 다루고 양화하는 직관주의 단순 타입 고차 논리를 더한다. **새 추론 규칙은 없다.** 기존 규칙이 다루는 타입을 모든 단순 타입으로 넓히고, 항 언어에 람다 추상과 변수의 적용을 더한다.

| 추가                                                                                                              | 계속 제외                                                                                     |
| ----------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------- |
| 함수 타입 $\tau \to \sigma$와 $\mathsf{Prop}$을 포함한 모든 단순 타입에 대한 $\forall$, $\exists$ (비술어적 양화) | 타입에 대한 양화, $\mathsf{Type} : \mathsf{Type}$, 의존 타입                                  |
| 람다 추상 $\lambda x{:}\tau.\, t$와 변수의 적용 $x\ t_1 \cdots t_n$                                               | 자동적인 η-변환, 정의적 동치로서의 외연성                                                     |
| 모든 단순 타입에서의 등식 $=_\tau$ (함수 등식, 명제 등식)                                                         | 힐베르트 ε, 기술 연산자 ι, 선택 공리                                                          |
| 종 매개변수를 모든 단순 타입으로 인스턴스화하는 메타 수준 타입 스키마                                             | 고차 상수, 고차 정의, 다형 상수 (상수와 정의는 계속 일차)                                     |
| 외연성 공리 `hol.funext`, `hol.propext` (외연 정책, 18.6)                                                         | 일반 고차 단일화 (자동화는 [language-spec.md §18](language-spec.md#18-단편-l4-dsl-고차-논리)) |

L0–L2D의 모든 명제와 도출은 L4에서도 같은 의미로 유효해야 하며, 선언 해시도 바뀌지 않아야 한다 (18.10).

### 18.2. 설계 결정 요약

| 항목          | 결정                                                                                                                                                                                    | 근거                                                                                                                   |
| ------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------- |
| 기반          | 직관주의 단순 타입 이론. 명제는 타입 $\mathsf{Prop}$의 항이고, 증명은 계속 도출 판단 $E; \Delta; \Gamma \vdash A$이다. 증명은 항이 아니며 증명에 대한 양화는 없다.                      | [specification.md §4.1](specification.md#41-기반-이론-단순-타입-이론)의 결정. 명제 타입과 증명 판단의 구분을 유지한다. |
| 정규형        | 커널은 β-정규 항만 받는다 (L1의 정책 유지). 적용의 머리는 변수나 상수뿐이므로 β-redex는 표현할 수 없다.                                                                                 | 동등성을 α-동치(구조적 동일성)로 유지한다.                                                                             |
| β-정규화      | 인스턴스화와 대입이 만드는 redex는 커널이 **유전 대입**(hereditary substitution)으로 즉시 줄인다 (18.5). 인증서는 정규화 결과를 기록하지 않으며, 커널은 외부 정규화 결과를 믿지 않는다. | 결과가 다시 정규 항이며 종료가 타입으로 보장된다.                                                                      |
| η             | 정의적 동치로 두지 않는다. $f$와 $\lambda x.\, f\ x$는 다른 항이다. 외연 정책에서는 `hol.funext`로 둘의 등식을 증명할 수 있다.                                                          | 신뢰 기반을 늘리지 않는다.                                                                                             |
| 양화사의 인자 | L1과 같이 양화사는 항상 람다를 내장한다 ($\forall x{:}\tau.\, A$). $\forall_\tau\, P$ 꼴은 없다.                                                                                        | η 없이도 표현이 유일하다 (§16의 메모).                                                                                 |
| 상수          | 상수는 계속 일차이며 항상 모든 인자에 적용된다 (포화). 상수를 함수로 넘기려면 $\lambda x.\, c(x)$로 쓴다.                                                                               | 기존 `app`/`pred` 인코딩과 해시를 유지하고, 상수에 대한 η 문제가 생기지 않는다.                                        |
| 외연성        | 함수 외연성과 명제 외연성은 기존 규칙으로 도출되지 않으므로(18.9) 이름 있는 공리 `hol.funext`, `hol.propext`로 둔다. 변환 규칙으로 넣지 않는다.                                         | 공리 의존성으로 사용이 드러난다.                                                                                       |
| 공리 정책     | 최소 정책(기존 `STANDARD_AXIOMS`, 변경 없음)과 외연 정책(최소 정책 + `hol.*` 2개)을 분리한다.                                                                                           | 최소 직관주의 고차 논리와 외연적 고차 논리를 구별한다.                                                                 |
| 비술어성      | $\mathsf{Prop}$과 $\mathsf{Prop}$을 담은 모든 타입에 대한 양화를 허용한다.                                                                                                              | 술어 기반 집합과 고차 귀납 원리에 필요하다. 단순 타입이 자기 적용을 막는다.                                            |
| 타입 다형성   | 새 기능 없이 L2S의 종 매개변수를 쓴다. L4 번들에서는 매개변수를 모든 단순 타입으로 인스턴스화할 수 있다.                                                                                | 메타 수준 타입 스키마 (rank-1).                                                                                        |
| 스키마 변수   | `atom`, `pvar` 스키마와 $\mathrm{Thm}$/$\mathrm{Ax}$ 인스턴스화를 그대로 둔다. 스키마는 바깥 전칭 양화의 생략으로 해석한다 (18.8).                                                      | 기존 선언 해시와 인증서를 유지한다.                                                                                    |
| 선택 원리     | 도입하지 않는다 (18.11).                                                                                                                                                                | 외연성과 함께 배중률을 도출하기 때문이다.                                                                              |

### 18.3. 타입과 항

**타입.**

$$
\tau, \sigma ::= \mathsf{Prop} \mid S \mid \alpha \mid \tau \to \sigma
$$

$S$는 환경의 종, $\alpha$는 현재 선언의 종 매개변수(§15)이다. $\to$는 오른쪽 결합이다. 타입에는 항이 나타나지 않는다 (의존 타입 없음). 타입에 대한 변수나 양화, 타입의 타입은 없다.

**변수 문맥.** $\Delta ::= \cdot \mid \Delta, x : \tau$. L1과 달리 변수는 어떤 단순 타입이든 가질 수 있다.

**항.** L4의 항은 β-정규형만으로 정의한다.

$$
\begin{array}{rcll}
t, u, A, B & ::= & x\ t_1 \cdots t_n & (x : \tau_1 \to \cdots \to \tau_n \to \sigma \in \Delta,\ n \ge 0) \\
  & \mid & c(t_1, \ldots, t_n) & (\text{상수, 포화 적용}) \\
  & \mid & \lambda x{:}\tau.\, t & \\
  & \mid & P(t_1, \ldots, t_n) & (\text{스키마 변수}, n \ge 0) \\
  & \mid & \bot \mid A \land B \mid A \lor B \mid A \to B & \\
  & \mid & \forall x{:}\tau.\, A \mid \exists x{:}\tau.\, A \mid t =_\tau u &
\end{array}
$$

**타입 규칙.** $\Delta \vdash t : \tau$. 명제 적격성 $\Delta \vdash A\ \mathsf{prop}$은 $\Delta \vdash A : \mathsf{Prop}$이다.

$$
\dfrac{x : \tau_1 \to \cdots \to \tau_n \to \sigma \in \Delta \qquad \Delta \vdash t_i : \tau_i}{\Delta \vdash x\ t_1 \cdots t_n : \sigma}
\qquad
\dfrac{\Delta, x : \tau \vdash t : \sigma \qquad x \notin \mathrm{dom}(\Delta)}{\Delta \vdash \lambda x{:}\tau.\, t : \tau \to \sigma}
$$

$$
\dfrac{\Delta, x : \tau \vdash A : \mathsf{Prop}}{\Delta \vdash \forall x{:}\tau.\, A : \mathsf{Prop}}
\qquad
\dfrac{\Delta, x : \tau \vdash A : \mathsf{Prop}}{\Delta \vdash \exists x{:}\tau.\, A : \mathsf{Prop}}
\qquad
\dfrac{\Delta \vdash t : \tau \qquad \Delta \vdash u : \tau}{\Delta \vdash t =_\tau u : \mathsf{Prop}}
$$

- 상수 $c : S_1 \to \cdots \to S_n \to \rho$의 적용은 L1과 같이 $n$개 인자 모두에 적용해야 한다. 인자의 타입은 종이다.
- 스키마 변수 $P(t_1, \ldots, t_n)$의 정체성은 이름과 인자 **타입**의 열이다 (§12.4의 종의 열을 일반화). 인자는 어떤 타입이든 될 수 있다.
- $\bot$, $\land$, $\lor$, $\to$의 규칙은 L1과 같다.
- 타입에 쓰는 종은 환경에 선언되어 있거나 현재 선언의 종 매개변수여야 한다.

**정규성.** 적용의 머리는 변수, 상수, 스키마 변수뿐이므로 위 문법의 항에는 β-redex가 없다. 머리가 람다인 적용, 부분 적용된 상수, 람다를 인자로 받지 않는 양화사($\forall_\tau\, f$)는 L4 항이 아니다. 하나의 β-정규 항은 이 문법으로 유일하게 표현된다.

**자기 적용의 배제.** 모든 항은 유일한 단순 타입을 가지므로 $x\ x$ 같은 자기 적용은 타입 검사를 통과하지 못한다. 타입에 대한 양화가 없으므로 $\mathsf{Type} : \mathsf{Type}$ 형태의 역설도 표현할 수 없다.

### 18.4. 항의 동등성

L4 항의 동등성 $t \equiv u$는 α-동치이다. 정규 항만 다루므로 이는 정규 항 위에서 β-동치와 같다. 커널은 η-변환, 외연성, 정의 전개, 등식 추론을 동등성으로 쓰지 않는다.

### 18.5. 대입과 β-정규화

**유전 대입.** $t[s/x]$는 정규 항 $t$의 자유 변수 $x : \tau$를 정규 항 $s : \tau$로 바꾼 뒤, 그 결과로 생긴 redex를 줄인 정규 항이다. 다음 경우를 빼고는 구조적으로 정의한다 (바인더를 지날 때 포획을 피한다).

$$
(x\ t_1 \cdots t_n)[s/x] = \mathrm{app}(s,\ t_1[s/x], \ldots, t_n[s/x])
$$

$$
\begin{array}{lcl}
\mathrm{app}(s) & = & s \\
\mathrm{app}(y\ \bar u,\ \bar v) & = & y\ \bar u\ \bar v \\
\mathrm{app}(\lambda y{:}\sigma.\, b,\ v_1, \ldots, v_m) & = & \mathrm{app}(b[v_1/y],\ v_2, \ldots, v_m)
\end{array}
$$

- 머리가 상수나 스키마 변수인 항은 함수 타입을 갖지 않으므로 $\mathrm{app}$의 첫 인자가 될 수 없다.
- **종료.** $\mathrm{app}(\lambda y{:}\sigma.\, b, \ldots)$가 다시 부르는 대입 $b[v_1/y]$의 변수 타입 $\sigma$는 $\tau$의 진부분 타입이다. 따라서 대입은 타입의 크기에 대한 귀납으로 끝나며, 결과는 정규 항이다 (단순 타입 람다 계산의 정규화). 결과의 크기는 입력에 대해 지수 이상으로 커질 수 있으므로 커널은 자원 제한을 적용한다 ([kernel-spec.md §19.7](kernel-spec.md#197-자원-제한)).
- **타입 보존.** $\Delta, x : \tau \vdash t : \sigma$이고 $\Delta \vdash s : \tau$이면 $\Delta \vdash t[s/x] : \sigma$이다.

**β-정규화가 일어나는 곳.** $\forall\mathrm{E}$, $\exists\mathrm{I}$, $=\mathrm{E}$의 동기 인스턴스화, $\mathrm{Thm}$/$\mathrm{Ax}$의 스키마 치환(술어 추상을 인자에 적용)이다. 모두 커널이 계산하며 인증서에는 입력 항만 기록한다.

**스키마 치환.** §12.6의 정의에서 값의 매개변수가 어떤 타입이든 될 수 있고, $P(t_1, \ldots, t_n)[\sigma] = B[t_1/x_1, \ldots, t_n/x_n]$의 대입이 유전 대입이라는 점만 다르다. 값 $B$는 현재 문맥 $\Delta$의 변수(고차 변수 포함)를 담을 수 있다.

**타입 대입.** 종 매개변수 대입 $\theta = [\alpha_i \mapsto \tau_i]$(§15.3)의 값은 L4에서 모든 단순 타입이다. 타입 대입은 바인더와 람다의 타입 표기, 스키마 변수의 인자 타입에 구조적으로 적용된다. 항에는 타입 표기가 바인더에만 있으므로 β-정규성은 바뀌지 않는다.

### 18.6. 추론 규칙과 공리 정책

**규칙.** L4의 규칙은 L2D의 규칙(L0 12개, 양화사 4개, 등식 2개, $\mathrm{Def}$)과 같다. 다음만 일반화한다.

| 규칙                                     | L4에서의 일반화                                                                                                   |
| ---------------------------------------- | ----------------------------------------------------------------------------------------------------------------- |
| $\forall\mathrm{I}$, $\exists\mathrm{E}$ | 고유 변수의 타입 $\tau$는 모든 단순 타입이다.                                                                     |
| $\forall\mathrm{E}$, $\exists\mathrm{I}$ | 항 $t : \tau$는 람다, 명제, 고차 변수의 적용을 포함한 모든 정규 항이다. 결론은 유전 대입 $A[t/x]$이다.            |
| $=\mathrm{I}$, $=\mathrm{E}$             | 등식의 타입 $\tau$는 함수 타입과 $\mathsf{Prop}$을 포함한 모든 단순 타입이다. 동기는 $\lambda x{:}\tau.\, A$이다. |
| $\mathrm{Thm}$, $\mathrm{Ax}$            | 스키마 치환의 값과 타입 대입의 값이 18.5와 같이 넓어진다.                                                         |
| $\mathrm{Def}$                           | 바뀌지 않는다. 정의는 계속 §17.1의 일차 꼴이다.                                                                   |

고유 변수 조건과 가정 이름 규칙은 L1과 같다. 커널은 이 외의 추론을 허용해서는 안 된다.

**외연성 공리.** 다음 두 공리를 표준 이름으로 정한다. $\alpha$, $\beta$는 종 매개변수이며, L4에서는 모든 단순 타입으로 인스턴스화된다.

| 공리          | 종 매개변수     | 명제                                                                                |
| ------------- | --------------- | ----------------------------------------------------------------------------------- |
| `hol.funext`  | $\alpha, \beta$ | $\forall f\, g : \alpha \to \beta.\, (\forall x{:}\alpha.\, f\ x = g\ x) \to f = g$ |
| `hol.propext` | 없음            | $\forall A\, B : \mathsf{Prop}.\, (A \to B) \to (B \to A) \to A = B$                |

- 여러 인자의 함수에 대한 외연성은 `hol.funext`를 인자마다 적용하여 얻는다 (커리 형태). η 등식 $(\lambda x.\, f\ x) = f$는 `hol.funext`와 $=\mathrm{I}$로 도출된다.
- 반대 방향 ($f = g \to f\ x = g\ x$, $A = B \to (A \leftrightarrow B)$)은 $=\mathrm{E}$로 공리 없이 도출된다.

**공리 정책.**

| 정책                                       | 허용 공리                               | 논리                                                                |
| ------------------------------------------ | --------------------------------------- | ------------------------------------------------------------------- |
| 최소 정책 (`STANDARD_AXIOMS`, 기존과 같음) | `classical.em`, `arith.*` 7개           | `classical.*`, `arith.*`를 쓰지 않은 증명은 최소 직관주의 고차 논리 |
| 외연 정책 (`EXTENSIONAL_AXIOMS`)           | 최소 정책 + `hol.funext`, `hol.propext` | 외연적 직관주의 고차 논리 (`classical.em`을 쓰면 고전)              |

- 정책은 검증하는 쪽이 고르며 번들 단위로 적용된다 ([kernel-spec.md §8.2](kernel-spec.md#82-단계)의 5단계). 따라서 `hol.*` 공리를 선언한 번들은 외연 정책으로만 검증되고, 그렇지 않은 번들은 두 정책에서 같은 결과를 받는다. 어느 경우든 각 정리의 공리 의존 집합(§8.4)이 그 정리가 외연성에 기대는지를 정확히 보여 준다.
- 일반적인 집합 라이브러리(술어 집합의 외연성이 필요한 것)는 외연 정책으로 검증한다.

### 18.7. 판단

판단은 $E; \bar\alpha; \Delta; \Gamma \vdash A$이며 $\Delta \vdash A : \mathsf{Prop}$을 전제로 한다. $\Delta$의 변수는 어떤 단순 타입이든 가질 수 있다. 타입이 $\mathsf{Prop}$인 변수 $p$는 명제로 쓸 수 있고 ($\Gamma$에 $h : p$를 둘 수 있다), 타입이 $\tau \to \mathsf{Prop}$인 변수의 적용 $q\ t$도 명제이다.

정리의 증명은 계속 빈 문맥 $E; \bar\alpha; \cdot; \cdot$에서 시작한다.

### 18.8. 스키마와 고차 양화의 관계

**해석.** 스키마 변수 $P_1, \ldots, P_k$(인자 타입 $\bar\tau_i$)를 가진 선언 명제 $A$는 닫힌 명제 $\forall P_1 : \bar\tau_1 \to \mathsf{Prop}.\, \cdots\, \forall P_k.\, A'$의 생략으로 읽는다. $A'$는 $P_i(\bar t)$를 바인더 변수의 적용 $P_i\ \bar t$로 바꾼 것이다. $\mathrm{Thm}$/$\mathrm{Ax}$의 치환 $[P_i \mapsto \lambda \bar x.\, B_i]$는 이 닫힌 명제에 $\forall\mathrm{E}$를 $k$번 적용하고 β-정규화한 것과 같은 결론을 낸다.

**두 방향의 도출.** L4에서 두 형태는 서로 도출된다.

- 스키마에서 닫힌 명제로: 증명에서 $\forall\mathrm{I}$로 고차 변수 $p_1, \ldots, p_k$를 도입한 뒤 $\mathrm{Thm}$을 $[P_i \mapsto \lambda \bar x.\, p_i\ \bar x]$로 적용하면 $A'$가 나온다. 스키마 치환의 값이 문맥의 고차 변수를 담을 수 있기 때문이다.
- 닫힌 명제에서 인스턴스로: $\forall\mathrm{E}$에 술어 추상을 주면 된다.

**기존 선언.** 따라서 스키마 형태의 기존 정리와 공리를 고차 정리로 바꾸어 다시 선언할 필요가 없다. 스키마 인증서와 선언 해시, $\mathrm{Thm}$/$\mathrm{Ax}$ 규칙은 바뀌지 않는다. §16의 "스키마 인스턴스화를 전칭 제거로 대체"는 하지 않는다. 대체하면 기존 해시가 바뀌기 때문이다.

**고차 귀납 원리.** 귀납 공리 스키마 `arith.induction`에서 고차 귀납 원리

$$
\forall P : \mathit{Nat} \to \mathsf{Prop}.\ P\ 0 \to (\forall n.\, P\ n \to P\ (S\ n)) \to \forall n.\, P\ n
$$

가 위의 첫 방향으로 도출된다. 증명은 $\forall\mathrm{I}$ 하나와 $\mathrm{Ax}\ \mathtt{arith.induction}\ [P \mapsto \lambda n.\, p\ n]$ 하나이다 ([kernel-spec.md §19.9](kernel-spec.md#199-예제)). 따라서 고차 귀납 원리를 위한 논리 변경이나 새 공리는 필요 없으며, 라이브러리 정리로 둔다. 의존 공리는 `arith.induction` 하나이다.

### 18.9. 메타 성질

이 절은 비규범적이다.

| 성질              | 내용                                                                                                                                                                                                                                                                                            |
| ----------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 의미론            | 공리 없는 L4는 직관주의 고차 논리(IHOL)이다. 모든 토포스는 $\mathsf{Prop}$을 부분 대상 분류자 $\Omega$로, 함수 타입을 지수 대상으로 해석하여 L4와 두 외연성 공리의 모형이 된다. 고전 모형으로는 $\mathsf{Prop} = \lbrace 0, 1 \rbrace$, 함수 타입 = 모든 함수의 집합인 표준 집합론 모형이 있다. |
| 건전성            | 위 모형에서 모든 L4 규칙과 `hol.*`가 참이다. `classical.em`은 표준 모형(과 불 토포스)에서, `arith.*`는 $\mathit{Nat}$을 자연수 대상(표준 모형에서는 $\mathbb{N}$)으로 해석할 때 참이다.                                                                                                         |
| 일관성            | 표준 모형이 있으므로, 최소 정책과 외연 정책의 어느 공리 조합에서도 $\cdot \vdash \bot$는 도출되지 않는다 (ZF의 일관성을 가정).                                                                                                                                                                  |
| 외연성의 독립성   | `hol.funext`, `hol.propext`는 L4 규칙으로 도출되지 않는다. 함수 등식과 명제 등식을 외연적이지 않게 해석하는 일반 모형(Henkin 모형의 비외연 확장, Andrews 1972)에서 규칙은 건전하지만 두 공리는 거짓이다. 그래서 이름 있는 공리로 둔다.                                                          |
| 외연성과 직관주의 | 두 외연성 공리는 배중률을 도출하지 않는다 (배중률이 거짓인 토포스에서도 참이다).                                                                                                                                                                                                                |
| 정규화            | 커널의 유전 대입은 항상 끝나고 정규 항을 낸다 (18.5).                                                                                                                                                                                                                                           |
| 치환 닫힘         | 개체 대입, 스키마 치환, 타입 대입에 대해 닫혀 있다. 따라서 $\mathrm{Thm}$과 타입 인스턴스화는 보존적이다.                                                                                                                                                                                       |
| 보존성의 부재     | L4는 L2D에 대해 보존적이지 **않다**. 고차 귀납과 비술어적 양화를 쓰면 페아노 산술에서 증명할 수 없는 산술 명제(예: PA의 일관성을 산술화한 명제)를 증명할 수 있다. 이는 고차 산술의 알려진 성질이다. 산술 정리가 L4 구성을 쓰는지는 인증서의 단편과 증명으로 드러난다.                           |
| 직관주의          | `classical.em`을 쓰지 않은 증명은 직관주의적이다. 공리 의존성이 이를 보여 준다.                                                                                                                                                                                                                 |

### 18.10. 기존 단편과의 관계

- L0–L2D의 명제와 도출은 L4의 명제와 도출이다. L4 번들은 L0–L2D의 모든 구성을 쓸 수 있으며, L0–L2D 선언을 L4 번들에 넣어도 인코딩과 선언 해시가 같다. 따라서 L2D 라이브러리의 정리를 L4 Theory가 가져와 그대로 참조할 수 있다.
- L4 커널은 L0–L2D 번들을 기존 규칙 그대로 검증한다. L4가 아닌 번들에서 L4 구성은 계속 거부된다.
- 표준 정책 `STANDARD_AXIOMS`의 내용과 해시는 바뀌지 않는다. `hol.*`는 외연 정책에만 있다.

### 18.11. 선택 원리

- M11은 힐베르트 ε, 기술 연산자 ι, 선택 공리를 도입하지 않는다.
- 실수 구성과 해석학 단계에서 필요한 선택 원리의 강도(유일 선택, 가산 선택, 의존 선택, 완전한 선택 공리)를 검토한다. 도입하면 별도 공리 정책으로 제공하고, 의존 공리로 추적한다.
- **주의.** 외연성(`hol.funext`, `hol.propext`)과 선택 원리(ε 또는 선택 공리)를 함께 두면 배중률이 도출된다 (Diaconescu 1975, Goodman–Myhill 1978). 따라서 선택 정책은 외연 정책과 결합될 때 고전 논리를 함의하며, 이 사실을 정책 문서에 밝혀야 한다. ι의 강도는 부분 연산자인지 전체 연산자인지에 따라 다르므로 그때 함께 정한다.

### 18.12. 예제

예제는 비규범적이다. 환경에 표준 산술이 있고 $\mathsf{sort}\ U$가 있다고 하자.

**(1) 고차 귀납 원리.** 18.8의 증명. 결론의 $P\ 0$은 스키마 치환 $P(0)[P \mapsto \lambda n.\, p\ n] = (\lambda n.\, p\ n)\ 0$을 유전 대입으로 줄인 $p\ 0$이다.

**(2) 고차 정리의 사용.** (1)을 $\forall\mathrm{E}$로 $t = \lambda n.\, 0 + n = n$에 적용하면 결론은 $(0 + 0 = 0) \to (\forall n.\, 0 + n = n \to 0 + S(n) = S(n)) \to \forall n.\, 0 + n = n$이다. 커널이 $P\ 0$ 등을 유전 대입으로 정규화한다.

**(3) 비술어적 양화.** $\vdash (\forall A{:}\mathsf{Prop}.\, A) \to \bot$: 가정 $h : \forall A{:}\mathsf{Prop}.\, A$에 $\forall\mathrm{E}$를 $t = \bot$로 적용한다.

**(4) 함수 합성의 결합 법칙** ($\alpha, \beta, \gamma, \delta$는 종 매개변수, $\circ$는 메타 수준 축약 $g \circ f := \lambda x.\, g\ (f\ x)$): $\vdash \forall f\, g\, h.\, h \circ (g \circ f) = (h \circ g) \circ f$. 양변은 모두 정규형 $\lambda x.\, h\ (g\ (f\ x))$이므로 $=\mathrm{I}$ 하나로 증명된다. 외연성이 필요 없다.

**(5) 집합의 외연성** (외연 정책): $A, B : U \to \mathsf{Prop}$에 대해 $(\forall x.\, A\ x \leftrightarrow B\ x) \to A = B$. `hol.propext`로 각 $x$에서 $A\ x = B\ x$를 얻고 `hol.funext`($\alpha, \beta \mapsto U, \mathsf{Prop}$)를 적용한다. 의존 공리는 $\lbrace \mathtt{hol.funext}, \mathtt{hol.propext} \rbrace$이다.

**(6) 거부되어야 하는 도출**

| 도출                                                                                      | 거부 사유                             |
| ----------------------------------------------------------------------------------------- | ------------------------------------- |
| $(\lambda x.\, A)\ t$를 그대로 기록한 명제                                                | 정규 L4 항이 아님 (표현 불가)         |
| $\forall\mathrm{E}$에서 타입이 $U \to \mathsf{Prop}$인 바인더에 $\lambda x{:}V.\, B$ 적용 | 타입 오류                             |
| $f\ f$ ($f$의 타입이 무엇이든)                                                            | 타입 오류                             |
| 부분 적용 상수 $\mathit{add}(0)$을 인자로 사용                                            | 정규 L4 항이 아님                     |
| 최소 정책에서 `hol.funext` 사용                                                           | 미허용 공리                           |
| 이름이 `hol.funext`이지만 명제가 다른 공리                                                | 표준 해시와 불일치: 미허용 공리       |
| 공리 없이 $(\lambda x.\, f\ x) = f$를 $=\mathrm{I}$로 주장                                | 결론 불일치 (η는 정의적 동치가 아님)  |
| L2D 번들의 람다, 함수 타입 바인더, $\mathsf{Prop}$ 등식                                   | 단편 위반                             |
| 선언되지 않은 종이나 선언하지 않은 종 매개변수를 타입에 사용                              | 미선언 선언 참조                      |
| 정규화 결과가 자원 제한을 넘는 인스턴스화                                                 | 자원 제한 (증명이 틀렸다는 뜻은 아님) |

### 18.13. 개정 기록

- **이유:** 로드맵 M11. 함수와 술어에 대한 양화, 술어 집합, 고차 귀납 원리를 지원하고 수 체계와 해석학(장기 과제)의 기반을 만든다.
- **신뢰 기반 영향:** 새 규칙은 없다. 커널에 타입의 인코딩과 검사, 람다와 변수 적용, 유전 대입이 추가된다. 정규화의 종료는 타입 검사에 기대므로 타입 검사가 대입보다 먼저 수행되어야 한다. 외연 정책에 공리 2개가 추가되며 그 명제가 신뢰 기반에 포함된다. L0–L2D 검사 경로, 기존 인증서의 해시, `STANDARD_AXIOMS`는 바뀌지 않아야 한다.
- **추가할 실패 사례 테스트 (커널 구현 시):** 18.12 (6)의 각 행, [kernel-spec.md §19.8](kernel-spec.md#198-거부-사례)의 각 행, 각 검사를 끈 커널의 변이 시험, 기존 인증서 전체의 재검증과 선언 해시 비교, 정규화의 자원 제한.
- **구현 결과:** 위 테스트와 검증의 결과는 [kernel-spec.md §19.11](kernel-spec.md#1911-하위-호환과-검증-계획)에 기록하였다.

## 19. 단편 L4T: 타입 정의와 상수 명세 (M12a)

> **상태:** 확정 · 구현됨 (M12b, 2026-12-01). 결정 D1–D7과 개정한 D8–D11을 2026-11-30에 승인하였다 ([roadmap.md](roadmap.md)의 M12). 커널 인코딩: [kernel-spec.md §20](kernel-spec.md#20-단편-l4t-타입-정의와-상수-명세), DSL: [language-spec.md §19](language-spec.md#19-단편-l4t-dsl). 실험: [experiments/m12a](../experiments/m12a/). 단편 이름은 `L4T`이다 (D6).

### 19.1. 결론 요약

M12a의 여섯 과제에 대한 이 명세의 결론은 다음과 같다. 근거는 19.2–19.9에 있다.

| 과제                      | 결론                                                                                                                                                                                                                                                                                                                 |
| ------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 1. 곱의 사영              | 순서쌍 술어의 존재·유일성은 L4에서 증명된다 (실험 `pair_inj`). 그러나 사영 `fst`, `snd`는 L4의 항과 정의로 만들 수 없고(19.2), 아래의 타입 정의와 상수 명세로도 만들 수 없다. 사영에는 유일 선택이 필요하다. 정수·유리수·실수의 구성에는 곱이 필요 없으므로 일반 곱은 M14로 넘긴다 (19.7).                           |
| 2. 몫 위 연산             | 대표자를 고르지 않고 결과 동치류를 존재 양화로 쓴 술어가 적법한 동치류이고 대표자와 무관함을 L4에서 증명하였다 (실험 `sum_rep`, `sum_is_int`, 선택·외연성·배중률 없음). 그 술어를 새 타입의 값으로 만드는 연산은 타입 정의의 **승계 법칙**(T4)과 **상수 명세**로 선택 없이 정의된다 (19.8).                          |
| 3. 함수 도입 원리         | 유일 선택, 기술 연산자, 함수 명세는 M12에 필요하지 않다. 필요한 두 원리는 (a) 부분 타입의 보편 성질인 승계 법칙 T4와 (b) 매개변수 없는 닫힌 존재 정리에서 상수를 도입하는 상수 명세이며, 둘 다 선택 원리가 아니다 (19.4, 19.5). 고차 명시 정의는 메타 수준 축약으로 충분하므로 커널에 두지 않는 것을 권장한다.       |
| 4. `typedef`의 계약       | `abs`를 두지 않고 `rep`와 법칙 T1(술어), T2(단사), T4(승계)만 둔다. 비어 있지 않음의 증명은 필요 없다 (빈 술어는 빈 타입). 보존성은 외연 L4 위에서 뒤에서부터의 제거와 상대화 번역으로 주장하며, 조건 D8–D11(다형 공리, 일반 상수, 재귀 정의, T4의 인스턴스 범위)이 필요하다 (19.3, 19.6).                           |
| 5. 매개변수화된 타입 정의 | M12에서는 지원하지 않는다. 구체 타입별 정의만 허용하고, 일반 곱·몫 라이브러리는 M12의 완료 기준에서 제외한다 (19.7).                                                                                                                                                                                                 |
| 6. Lean 변환              | `typedef` ↦ `Subtype`, T2 ↦ `Subtype.ext`, T4 ↦ `Subtype.mk`, 상수 명세 ↦ 의존 정리의 매개변수. 실험에서 이 변환은 `Classical.choice`를 더하지 않았고, 유일 선택으로 같은 연산을 정의하면 `Classical.choice`가 더해졌다. `Quotient` 표현에서 `Subtype` 표현으로 가는 덧셈 보존 전단사도 선택 없이 증명하였다 (19.9). |

### 19.2. L4에서 함수를 만들 수 없는 경우

**명제.** 문맥이 $r : A \to B \to \mathsf{Prop}$뿐일 때, 종 $A$의 β-정규 L4 항에는 $r$가 나타나지 않는다.

*근거.* β-정규 항에서 종 타입의 항은 변수, 결과가 종인 상수의 포화 적용, 결과가 종인 함수 변수의 적용 가운데 하나이다 (logic-spec §18.3). 상수의 인자는 종 타입이고, 문맥의 함수 변수는 $r$뿐인데 그 결과는 $\mathsf{Prop}$이다. 람다는 함수 타입 자리에만 오므로 종 타입 항의 부분 항이 될 수 없다. 귀납적으로 종 타입의 항은 $r$를 담지 않는다. ∎

따라서 $\mathrm{fst}(\mathrm{pair}(a, b)) = a$를 만족하는 사영을 $r$에 대한 명시 정의($\lambda r.\, t$)로 쓸 수 없다. $t$가 $r$에 의존하지 않으므로 서로 다른 $a$에 같은 값을 낸다. L2D의 정의는 일차이므로 술어를 인자로 받지 못한다. 더구나 $A$가 종 매개변수이면, 타입 $(A \to B \to \mathsf{Prop}) \to A$의 닫힌 항은 $\lambda x\, y.\, \bot$에 적용하여 $A$의 원소를 주므로 빈 $A$의 표준 모형에서 해석될 수 없다.

같은 이유로, 술어(동치류)를 새 타입의 값으로 바꾸는 함수와, 술어에서 원소를 꺼내는 함수는 L4의 항으로 쓸 수 없다. 앞의 것은 19.4의 승계 법칙이 해결하고, 뒤의 것(사영)은 M12의 원리로 해결되지 않는다 (19.7).

### 19.3. 타입 정의 `typedef`

**선언.** $\mathsf{typedef}\ T\ \mathsf{over}\ \tau\ \mathsf{by}\ P$.

- $T$는 환경에 없는 새 종의 이름이다. 선언은 종 $T$와 상수 $\mathrm{rep}_T$를 함께 도입한다.
- 기반 타입 $\tau$는 $S_1 \to \cdots \to S_n \to \rho$ ($n \ge 0$, $S_i$는 선언된 종, $\rho$는 선언된 종 또는 $\mathsf{Prop}$) 꼴이어야 한다. 그러면 $\mathrm{rep}_T$는 인자 $(T, S_1, \ldots, S_n)$, 결과 $\rho$의 **일차** 상수가 되어 L4의 포화 적용 규칙을 그대로 쓴다. 정수($\mathit{Nat} \to \mathit{Nat} \to \mathsf{Prop}$), 유리수($\mathit{Int} \to \mathit{Int} \to \mathsf{Prop}$), 실수($\mathit{Rat} \to \mathsf{Prop}$)가 모두 이 꼴이다. 고차 기반 타입은 범위 밖이다.
- 술어 $P$는 타입 $\tau \to \mathsf{Prop}$의 닫힌 L4 항이다. 자유 변수, 스키마 변수(`atom`, `pvar`), 종 매개변수를 담을 수 없고, $T$보다 앞서 수락된 선언만 쓴다 (따라서 $T$ 자신이나 $\mathrm{rep}_T$를 쓸 수 없다: 순환 없음). 지역 가정은 선언에 존재하지 않는다.
- 비어 있지 않음의 증명은 요구하지 않는다. $P$가 아무것도 만족하지 않으면 $T$는 빈 종이며, L4는 빈 종을 허용한다 (§12.9).

아래에서 $\hat t$는 $\lambda x_1 \ldots x_n.\, \mathrm{rep}_T(t, x_1, \ldots, x_n)$ ($n = 0$이면 $\mathrm{rep}_T(t)$)를, $\bar s$는 변수 $s_1, \ldots, s_k$를 나타낸다.

**법칙.** 선언은 다음 법칙을 도입한다. 커널이 결론을 계산하며(19.10의 참조), 모두 β-정규형이다.

| 이름                                                              | 명제                                                                                                                                                                                                  |
| ----------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| T1 (술어)                                                         | $\forall t{:}T.\ P\ \hat t$                                                                                                                                                                           |
| T2 (단사)                                                         | $\forall t\, u{:}T.\ \hat t = \hat u \to t = u$                                                                                                                                                       |
| T4 (승계, 항수 $k \ge 0$와 타입 $\sigma_1, \ldots, \sigma_k$마다) | $\forall F{:}\sigma_1 \to \cdots \to \sigma_k \to \tau.\ (\forall \bar s.\ P\,(F\,\bar s)) \to \exists g{:}\sigma_1 \to \cdots \to \sigma_k \to T.\ \forall \bar s.\ \widehat{g\,\bar s} = F\,\bar s$ |

- $k = 0$인 T4는 $\forall f{:}\tau.\ P\,f \to \exists t{:}T.\ \hat t = f$이다 (`rep`의 상이 $P$). 로드맵의 셋째 법칙 $P(x) \to \mathrm{rep}(\mathrm{abs}(x)) = x$를 함수 없이 쓴 것이다.
- T4의 $\sigma_i$는 참조할 때 정한다. $\sigma_i$는 **종 매개변수를 담지 않는** L4 타입이며, 그 안의 모든 종(함수 타입의 안쪽까지)은 선언 순서상 $T$ 이전에 수락된 종이거나 $T$ 자신이어야 한다. $\mathsf{Prop}$과 함수 타입 구성은 허용한다 (D11, 19.6의 C3). 정수의 덧셈은 $k = 2$, $\sigma_1 = \sigma_2 = \mathit{Int}$이다.
- T2와 외연성에서 T4의 $g$는 유일하다.

**`abs`를 두지 않는 이유.** 전체 함수 $\mathrm{abs} : \tau \to T$는 $P$ 밖의 입력에도 값을 정해야 한다. HOL은 이를 ε로 정한다. 선택 없이 `abs`를 원시 상수로 두면 부분 대상 $T \hookrightarrow \tau$의 수축 사상을 가정하는 것이 되어, 직관주의 모형(토포스)에서는 일반적으로 성립하지 않고 빈 $T$에서는 정의될 수도 없다. T4는 `abs`가 하는 일 가운데 선택이 필요 없는 부분($P$를 만족하는 값의 승계)만 준다.

**공리 의존성.** T1, T2, T4의 참조는 `hol.funext`, `hol.propext`에 의존하며, 커널은 이 두 공리가 표준 해시로 환경에 있을 것을 요구한다 (L2D의 원시 재귀 정의가 표준 산술 공리에 의존하는 것과 같은 방식). 보존성 근거(19.6)가 외연 고차 논리의 의미론에 기대기 때문이다. 이 의존을 없애려면 외연성 없는 L4에 대한 별도 근거가 필요하다 (결정 D4).

### 19.4. 상수 명세

**선언.** $\mathsf{spec}\ c : S_1 \to \cdots \to S_n \to \rho\ \mathsf{by}\ e$. 여기서 $e$는 앞서 수락된 정리이고 그 명제가 $\exists y{:}S_1 \to \cdots \to S_n \to \rho.\ Q\,y$ 꼴이다.

- $Q$는 닫힌 명제이다. 자유 변수, 스키마 변수, 종 매개변수가 없어야 한다 ($e$에 `sort_params`가 없어야 한다).
- $c$는 새 일차 상수(인자 $S_1, \ldots, S_n$, 결과 $\rho$)이며, 법칙은 $Q\ (\lambda \bar x.\, c(\bar x))$를 β-정규화한 것이다 ($n = 0$이면 $Q\ c$).
- 법칙의 참조는 $e$의 의존 공리에 의존한다.

**매개변수를 금지하는 이유.** 매개변수가 있는 존재 정리 $\forall x.\, \exists y.\, R\,x\,y$에서 $x$마다 상수를 도입하는 것은 함수 $f$의 도입이며, 그것이 바로 (유일) 선택이다. 닫힌 정리만 허용하면 함수는 $\exists f.\, \ldots$가 먼저 증명된 경우에만 도입된다. 정수의 연산에서는 T4가 그 $\exists g$를 준다.

**고차 명시 정의.** 이미 있는 항에 이름을 붙이는 정의는 동치류의 합 같은 술어 연산에 쓰이지만, 그 결과는 커널 상수가 아니어도 된다. 실험(`experiments/m12a/classes.py`)의 `int_sum`처럼 Python 함수(메타 수준 축약, language-spec §18.9의 `union`과 같은 지위)로 충분하다. 그래서 커널에는 두지 않는 것을 권장한다 (결정 D3). 상수 명세는 $\exists y.\, y = t$로 같은 효과를 낼 수 있다.

### 19.5. 함수 도입 원리의 경계

| 원리                                                                                        | M12           | 강도와 이유                                                                                                                                    |
| ------------------------------------------------------------------------------------------- | ------------- | ---------------------------------------------------------------------------------------------------------------------------------------------- |
| 명시 정의 (L2D, 일차)                                                                       | 유지          | 보존적 (§17.3)                                                                                                                                 |
| 상수 명세 (닫힌 존재 정리)                                                                  | 도입 제안     | 보존적: ∃-제거 (19.6)                                                                                                                          |
| `typedef`의 T1, T2, T4                                                                      | 도입 제안     | 부분 대상의 보편 성질. 외연 L4 위에서 보존적 (19.6)                                                                                            |
| 유일 선택 ($\forall x.\, \exists! y.\, R\,x\,y \to \exists f.\, \forall x.\, R\,x\,(f\,x)$) | 도입하지 않음 | 모든 토포스에서 성립하고 배중률을 낳지 않지만, L4에서 도출된다는 근거가 없고 $\exists f$ 꼴의 새 정리를 낳는다. 곱의 사영에만 필요하다 (19.7). |
| 기술 연산자 ι, 힐베르트 ε, 선택 공리                                                        | 도입하지 않음 | §18.11                                                                                                                                         |
| 전체 함수 `abs`                                                                             | 도입하지 않음 | 수축 사상의 가정 (19.3)                                                                                                                        |

### 19.6. 보존성의 근거

이 절은 비규범적이다. 주장하는 범위를 정확히 한다. 아래의 논증은 증명 개요이며, L0–L2 건전성과 대입 성질을 다루는 [M15d 형식화](kernel-metatheory.md)의 범위에는 포함되지 않는다. L4T 보존성의 형식화는 후속 과제다. 2026-11-30의 외부 검토 의견(일반 상수, 재귀 정의, 선언의 결합, 주장 범위, D8의 적용)을 반영하여 개정하였다.

**확장 기호.** `typedef`의 종과 `rep` 상수, 명세 상수, 그리고 본문(정의 명제)에 확장 기호를 담은 명시 정의의 상수를 **확장 기호**라 한다 (재귀적 정의). 선언이 확장 기호에 **의존한다**는 것은 그 서명이나 명제에 확장 기호가 나타난다는 뜻이다. 명시 정의를 거친 간접 의존도 이 정의로 잡힌다.

**보존성 정리 (주장).** 번들의 선언 열에서 확장 기호에 의존하지 않는 선언들(원래의 상대 순서를 유지)을 **기초 환경** $E$라 하고, $E$는 `hol.funext`, `hol.propext`를 표준 해시로 담는다. 나머지 선언 $D_1, \ldots, D_n$(원래의 순서)은 **확장 선언**으로, 각각 `typedef`, 상수 명세, L2D 명시 정의, 정리 가운데 하나이며 아래 조건 C1–C3과 D8을 만족한다. 그러면 $E$의 언어로 쓴 명제 $\varphi$가 $E, D_1, \ldots, D_n$에서 도출될 때, $\varphi$는 $E$에서 도출된다.

- **기초 환경으로 옮기는 것:** 확장 기호에 의존하지 않는 선언은 앞선 확장 선언을 쓰지 않으므로, 선언 열에서 모든 확장 선언 앞으로 옮겨도 도출이 바뀌지 않는다. 그래서 `typedef` 뒤에 선언되었더라도 확장 기호와 무관한 종, 상수, 공리, 원시 재귀 정의는 기초 환경에 속한다. 기초 환경의 원시 재귀 정의 자체의 근거는 §17.3의 문제이다 (아래 별도 발견).

- **포함하지 않는 것:** 확장 기호에 의존하는 공리. 그런 공리가 있으면 결론은 "그 공리들의 번역을 가정하면 $\varphi$가 도출된다"는 조건부 결론일 뿐이며, 공리 의존성을 기록한 것만으로 $E$에 대한 보존성이 성립하지는 않는다. 확장 기호에 의존하는 `const`와 원시 재귀 정의는 C1, C2로 막는다.
- **기초 환경의 조건:** $E$의 공리 가운데 종 매개변수를 가진 것은 표준 공리뿐이다 (D8). 확장 선언에도 같은 조건이 적용된다.

**제거 절차: 뒤에서부터.** $D_n$부터 $D_1$까지 차례로 없앤다. 마지막 선언의 기호는 그 뒤의 어떤 선언에도 쓰이지 않고 결론 $\varphi$에도 없으므로, 각 단계는 "앞선 선언들을 기초로 한 단일 선언의 제거"가 된다. 앞선 `typedef`·명세 상수는 그 단계에서 기초 환경의 일부일 뿐이다.

| 선언          | 제거 방법                                                                                                                                      | 필요한 조건          |
| ------------- | ---------------------------------------------------------------------------------------------------------------------------------------------- | -------------------- |
| 정리          | 정리 참조를 그 증명으로 펼친다 (종 매개변수와 스키마 치환은 증명에 그대로 적용된다)                                                            | 없음                 |
| L2D 명시 정의 | 정의 등식으로 펼친다 (§17.3)                                                                                                                   | 없음                 |
| 상수 명세 $c$ | $c$를 새 변수 $z$로, 법칙의 사용을 가정 $Q(z)$로 바꾸고 존재 정리 $e$와 $\exists\mathrm{E}$로 묶는다. 구문적 변환이며 직관주의에서도 성립한다. | 매개변수 없음 (19.4) |
| `typedef` $T$ | 아래의 상대화 번역                                                                                                                             | C1–C3, D8            |

**규칙 체계 대조의 결과 (2026-11-30).** 초안의 첫 논증은 IHOL이 토포스 의미론에 대해 완전하다는 Lambek–Scott(1986)의 결과를 썼다. 두 체계를 대조한 결과, 이 논증으로는 원하는 결론이 나오지 않는다.

| 항목           | Lambek–Scott의 유형 이론                                     | L4                                           |
| -------------- | ------------------------------------------------------------ | -------------------------------------------- |
| 기본 타입 구성 | 단위, 곱, 멱 타입 $PA$(= $\Omega^A$), 자연수                 | 함수 타입 $\tau \to \sigma$, $\mathsf{Prop}$ |
| 함수           | 함수적 관계로 정의                                           | 람다와 적용 (원시)                           |
| 내포·외연성    | 내포 공리 $\lbrace x \mid \varphi \rbrace$, 멱 타입의 외연성 | 람다로 내포, `hol.funext`·`hol.propext`      |
| 유일 선택      | 함수가 함수적 관계이므로 성립                                | 도출되지 않음 (19.2, 19.5)                   |
| 빈 타입        | 함의 관계가 변수 집합을 첨자로 가지므로 건전                 | 판단이 변수 문맥 $\Delta$를 가지므로 건전    |

모든 토포스의 내부 논리에서 유일 선택이 성립하므로, L4와 외연성 공리는 토포스에 대해 건전하지만 완전하지 않다. 토포스 모형 논증이 보이는 것은 "타입 정의는 L4 + 외연성 + 유일 선택 위에서 보존적"이라는 더 약한 결과이다. 빈 타입은 문제가 아니다.

**`typedef`의 제거: 상대화 번역.** 기초 환경을 $E'$(= $E, D_1, \ldots, D_{k-1}$)라 하고 $D_k = \mathsf{typedef}\ T\ \mathsf{over}\ \tau\ \mathsf{by}\ P$를 없앤다. 번역 $(\cdot)^*$는 $T$를 $\tau$ 안의 $P$-부분으로 바꾼다 (부분 동치 관계에 의한 해석).

- 타입: $T^* = \tau$, $(\sigma \to \rho)^* = \sigma^* \to \rho^*$, 나머지는 그대로.
- 각 타입 $\sigma$에 $\sigma^*$ 위의 부분 동치 관계 $\approx_\sigma$를 둔다. 종과 $\mathsf{Prop}$에서는 $=$, $T$에서는 $a \approx_T b \iff P\,a \land a = b$, 함수 타입에서는 $f \approx_{\sigma \to \rho} g \iff \forall x\, y.\ x \approx_\sigma y \to f\,x \approx_\rho g\,y$.
- 항: $\mathrm{rep}_T(t, \bar x) \mapsto t^*\,\bar x$, 나머지는 구조적으로.
- 명제: $\forall x{:}\sigma.\, A \mapsto \forall x{:}\sigma^*.\ x \approx_\sigma x \to A^*$, $\exists$도 같이, $t =_\sigma u \mapsto t^* \approx_\sigma u^*$.

| 보조 정리        | 내용                                                                                                                                                                                                                                                                                                                                                                 | 쓰는 공리     |
| ---------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------- |
| (B1)             | $T$가 없는 타입에서 $\approx_\sigma$는 $=_\sigma$와 같다 (타입에 대한 귀납). 따라서 $T$가 없는 명제 $A$에 대해 $A^* \leftrightarrow A$이다.                                                                                                                                                                                                                          | `hol.funext`  |
| (B2) 기본 정리   | 자유 변수에 $\approx$로 관계된 값을 넣으면 모든 항의 번역은 $\approx$로 관계된 값을 낸다. 명제 값에서는 $\leftrightarrow$를 $=$로 바꾼다. $E'$의 상수는 타입에 $T$가 없으므로 (B1)로 자기 자신과 관계된다. **$T$를 타입에 담은 상수가 있으면 이 단계가 성립하지 않는다** (C1).                                                                                       | `hol.propext` |
| (B3) 규칙의 보존 | $E', T$에서의 도출 $\Delta; \Gamma \vdash A$마다, $E'$에서 $\Delta^*$와 가정 $x \approx x$ ($x \in \Delta$), $\Gamma^*$ 아래 $A^*$의 도출이 있다. $\forall\mathrm{E}$·$\exists\mathrm{I}$는 (B2), $=\mathrm{E}$는 (B2)와 `hol.propext`. 공리 참조는 종 매개변수를 $T$를 담은 타입으로 인스턴스화할 때 그 번역이 $E'$에서 증명되어야 하며, 이것이 D8과 C3의 이유이다. | 위와 같음     |
| (B4) 법칙의 번역 | T1, T2, T4의 번역은 $E'$에서 증명된다. T4의 $g$로는 $F$ 자신을 쓴다. 빈 $P$에서도 성립한다.                                                                                                                                                                                                                                                                          | 위와 같음     |

결론: $T$가 없는 명제 $A$가 $E', T$로 증명되면 $A^*$가 $E'$와 `hol.funext`, `hol.propext`로 증명되고, (B1)로 $A$가 증명된다. 유일 선택은 쓰이지 않는다.

**조건.**

| 번호   | 조건                                                                                                                                                                                                                                                                                                                                                      | 이유                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        |
| ------ | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| **C1** | 서명(인자나 결과)에 `typedef` 종을 담은 `const` 선언을 허용하지 않는다. 그런 상수는 상수 명세로만 도입한다.                                                                                                                                                                                                                                               | `typedef T over Nat by (λn. ⊥)`와 `const c : T`가 있으면 T1에서 $\bot$이 나온다. 상수 선언은 공리가 아니므로 허용 정책과 공리 의존성에 드러나지 않는다. (B2)에서 $c^*$에 필요한 $P(c^*)$의 근거도 없다. 상수 명세는 존재 정리가 그 근거를 준다.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             |
| **C2** | 확장 기호에 의존하는 원시 재귀 정의(L2D)를 허용하지 않는다. 서명뿐 아니라 정의 명제(기저와 단계의 본문)도 검사하며, 명시 정의를 거친 간접 의존도 포함한다. 확장 기호에 의존하는 명시 정의는 허용한다 (펼쳐서 없앤다).                                                                                                                                     | 서명이 `Nat → Nat`이어도 본문이 $v(u(n))$($u : \mathit{Nat} \to T$, $v : T \to \mathit{Nat}$는 명세 상수)처럼 확장 기호를 쓸 수 있다. 그런 재귀 선언은 위 제거 절차의 어느 경우에도 해당하지 않고, 서명에 `typedef` 종이 있으면 번역 결과가 고차 결과의 재귀 함수($f^* : \mathit{Nat} \to (\mathit{Nat} \to \mathsf{Prop})$)가 되어 L4의 일차 재귀 정의로 대응시킬 수 없다. 비보존성이 확인된 것은 아니며, 필요해지면 제거·번역 근거와 함께 따로 허용한다. 확장 기호에 의존하지 않는 재귀 정의는 기초 환경에 속한다.                                                                                                                                                                                                                                                                                                                                                                                                                                                                        |
| **C3** | `typedef` $T_k$의 T4의 타입 인자 $\sigma_i$는 종 매개변수를 담지 않고, 그 안의 모든 종(함수 타입의 안쪽까지, 예: $\mathit{Nat} \to \alpha$도 거부)이 선언 순서상 $T_k$ 이전에 수락된 종이거나 $T_k$ 자신이어야 한다. 이 조건은 현재의 상대화·역순 제거 논증을 성립시키기 위한 **충분조건**이며, 이를 어기는 모든 사용이 비보존적이라고 주장하지는 않는다. | 뒤의 $T_j$를 없앨 때, $T_j$를 담은 $\sigma$로 인스턴스화한 앞선 T4의 번역은 $\tau_j$ **전체** 위의 함수를 요구하지만, 가정은 $P_j$를 만족하는 입력에서만 주어진다. 이를 메울 기본값이 없다 (빈 타입이 있을 수 있다). 이 조건은 검토 중 새로 발견한 것이다. M12의 매장은 앞선 타입에서 뒤 타입으로 가므로(`Int → Rat`은 `Rat`의 T4, `Rat → Real`은 `Real`의 T4) 이 조건과 맞는다. 뒤 타입에서 앞선 타입으로 가는 함수(예: 분자, 바닥 함수)는 필요해질 때 별도로 다룬다. 종 매개변수를 금지하는 것은 우회 경로 때문이다: $T_1$의 T4를 $\sigma = \alpha$로 써서 다형 정리 $\mathrm{Lift}[\alpha]$를 증명하고, 뒤에 정의한 $T_2$로 $\alpha := T_2$를 인스턴스화하면 $T_1$의 T4를 $T_2$에서 쓴 효과가 난다. 커널의 정리 참조는 명제의 종을 바꿀 뿐 원래 증명의 T4 사용을 다시 검사하지 않으므로(kernel-spec §16.4), 이 경로는 인스턴스화 때가 아니라 T4를 쓰는 시점에 막아야 한다. 종 매개변수를 지원하려면 T4에서 생긴 제약을 정리에 기록하여 인스턴스화 때 전파·검사하는 추가 설계가 필요하다. |
| **D8** | `typedef`를 담은 번들에서는 종 매개변수를 가진 공리가 표준 공리(`hol.funext`)뿐이다.                                                                                                                                                                                                                                                                      | 종 매개변수 $\alpha$의 사용자 공리 $\exists x{:}\alpha.\ x = x$와 빈 `typedef`를 함께 두면 $\bot$이 증명된다. 이 조건은 안전을 위해 **의도적으로 넓게** 잡은 것이다. 새 타입과 무관하게만 인스턴스화되는 공리나 상대화된 형태가 따로 증명된 공리는 원리적으로 허용할 수 있지만, 그러려면 숨은 정리 의존까지 포함한 실제 타입 인스턴스를 검사해야 하므로 처음에는 하지 않는다.                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               |

**D8의 적용 방법** (kernel-spec §20.2): 번들은 자기완결적이므로(§6.2) 가져온 선언을 포함한 번들의 모든 공리 선언을 검사한다. 표준 공리는 이름이 아니라 선언 해시로 식별한다(`EXTENSIONAL_AXIOMS`의 `hol.funext` 해시). 이 검사는 허용 정책과 독립된 구조 검사이므로 `--allow`나 `allowed_axioms`로 허용한 사용자 공리도 이를 우회하지 못한다. 단편 `L4T` 번들에만 적용되며 기존 L0–L4 인증서에는 적용되지 않는다.

**결합 예제: `typedef → spec → typedef`.** 다음 선언 열에서 기초 환경의 명제 $\varphi$(예: 자연수에 관한 명제)가 증명되었다고 하자.

1. $D_1 = \mathsf{typedef}\ \mathit{Int}\ \mathsf{over}\ \mathit{Nat} \to \mathit{Nat} \to \mathsf{Prop}\ \mathsf{by}\ P_{\mathit{Int}}$
2. $D_2$: 정리 $e$: $\exists g{:}\mathit{Int} \to \mathit{Int} \to \mathit{Int}.\ \forall i\, j.\ \widehat{g\,i\,j} = \mathrm{sum}(\hat i, \hat j)$ (T4, $\sigma = \mathit{Int}$; C3 만족)
3. $D_3 = \mathsf{spec}\ \mathit{add}$ by $e$
4. $D_4 = \mathsf{typedef}\ \mathit{EvenInt}\ \mathsf{over}\ \mathit{Int}\ \mathsf{by}\ \lambda i.\ \exists j.\ i = \mathit{add}(j, j)$ (기반 타입 $\mathit{Int}$은 $n = 0$, $\rho = \mathit{Int}$인 허용된 꼴)

제거는 $D_4$부터 한다.

- $D_4$: 기초 $E, D_1, D_2, D_3$ 위에서 상대화한다. $\mathit{EvenInt}^* = \mathit{Int}$이고 $\approx_{\mathit{EvenInt}}$는 "$\exists j.\ i = \mathit{add}(j, j)$이고 같다"이다. $\mathit{add}$와 $\mathit{Int}$은 기초의 기호이며 타입에 $\mathit{EvenInt}$이 없으므로 (B2)가 성립한다. 앞선 $\mathit{Int}$의 T4는 C3에 따라 $\mathit{EvenInt}$으로 인스턴스화되지 않는다.
- $D_3$: 이제 $\mathit{add}$를 쓰는 것은 도출뿐이므로 $\exists\mathrm{E}$로 $e$와 묶는다.
- $D_2$: 정리이므로 그 증명(T4의 사용)으로 펼친다.
- $D_1$: 기초 $E$ 위에서 상대화한다. 이 단계에서 도출에 남은 $\mathit{Int}$의 기호는 T1, T2, T4의 사용뿐이다.

**조건이 제거 단계마다 유지되는 이유.**

- **다형 정리의 타입 치환:** T4의 타입 인자에는 종 매개변수가 없으므로(C3), 다형 정리의 증명을 종 대입 $\theta$와 함께 펼쳐도 T4의 타입 인자는 바뀌지 않는다. 따라서 펼친 증명에서도 C3이 성립한다.
- **명시 정의의 펼침:** C2는 명시 정의를 거친 간접 의존까지 포함하여 검사하므로, 펼친 뒤에 새로 드러나는 의존이 없다. 명시 정의는 자기 차례(그 뒤의 선언이 모두 제거된 뒤)에 펼친다.
- **앞선 T4의 사용:** $T_j$를 없애는 번역은 $T_j$를 담은 타입만 바꾼다. C3에 따라 앞선 $T_k$의 T4($k < j$)는 $T_j$를 담지 않은 타입에서만 쓰였으므로 번역 후에도 같은 형태로 남는다. $T_j$ 자신의 T4는 이 단계에서 (B4)로 없어진다.
- **상수 명세:** 명세 상수는 자기 차례에 $\exists\mathrm{E}$로 없어지며, 그때 그 상수를 쓰는 뒤의 선언은 이미 없다.

M12b에서 이 예제와 각 조건의 거부 사례를 커널 테스트로 확인하였다 ([kernel-spec.md §20.6](kernel-spec.md#206-검증-결과)). 보존성 논증 자체는 형식화하지 않았다 (M15). 확인한 것: 위의 선언 열의 수락, 정상적인 `Int → Rat`, `Rat → Real` 매장의 수락, 그리고 각 조건을 어긴 변형의 거부 — C1의 `const c : EvenInt`, C3의 $\sigma = \mathit{EvenInt}$인 $\mathit{Int}$의 T4, C3의 종 매개변수 $\sigma = \alpha$로 T4를 쓰는 다형 정리, C3의 함수 타입 안에 숨긴 종 매개변수($\sigma = \mathit{Nat} \to \alpha$), C2의 서명이 `Nat → Nat`이고 본문이 명세 상수를 쓰는 재귀 정의, C2의 명시 정의를 거쳐 의존을 숨긴 재귀 정의, D8의 다형 사용자 공리.

**관련 연구.** 부분 동치 관계로 타입을 상대화하는 방법은 HOL에서 상수와 정의에 대한 조건과 함께 연구되었다 (Popescu–Traytel, *Admissible Types-to-PERs Relativization in Higher-Order Logic*, POPL 2023). 이 연구도 아이디어만으로 모든 선언의 허용성이 따라오지 않음을 보이며, 위 조건들과 같은 종류의 조건을 둔다. 다만 HOL은 모든 타입이 비어 있지 않고 선택 연산자를 가지므로, 그 결과를 L4에 그대로 적용하지는 않는다.

**주장하지 않는 것.**
- 외연성 없는 L4(최소 정책)에 대한 보존성. (B1), (B2)가 외연 공리를 쓴다.
- 확장 선언 사이에 선언된 공리를 포함한 보존성, 종 매개변수를 가진 사용자 공리가 있는 환경에서의 보존성 (D8).
- C1–C3을 어기는 선언 (커널이 거부한다).
- HOL의 타입 정의 결과를 그대로 옮긴 것이 아니다. 이 논증은 빈 타입을 허용하고 `abs`와 ε를 쓰지 않는다.

**별도 발견: L2D 원시 재귀 정의의 근거 범위.** §17.3은 원시 재귀 정의의 보존성 근거로 괴델의 β 함수 결과를 든다. 이 결과는 결과 종이 `Nat`인 원시 재귀 함수에 관한 것이다. L2D는 결과 종이 임의의 선언된 종인 원시 재귀(예: $f : \mathit{Nat} \to U$)를 허용하는데, 이 경우의 보존성은 §17.3이 든 근거로 직접 보이지 않는다. 표준 모형에서 정의 등식이 참이므로 일관성의 문제는 아니지만, 주장의 범위를 확인해야 한다. M12a의 C2는 `typedef` 종에 대해 이 문제를 피하며, 기존 종에 대한 확인은 별도 과제로 기록한다 ([roadmap.md §4](roadmap.md#4-알려진-작은-과제)).

### 19.7. 곱 타입과 매개변수화된 타입 정의

- 순서쌍 술어 $\mathrm{pair}(a, b) = \lambda x\, y.\, x = a \land y = b$는 외연이 같으면 성분이 같다 (실험 `pair_inj`, 공리 없음). 곱 $\mathit{Nat} \times \mathit{Nat}$을 이 술어들 위의 `typedef`로 정의할 수는 있다.
- 그러나 사영은 술어에서 원소를 꺼내는 함수이므로 19.2에 따라 항으로 쓸 수 없고, T4는 새 타입으로 들어가는 함수만 주므로 사영을 주지 못한다. 사영을 정의하려면 유일 선택이 필요하다.
- 정수·유리수·실수는 동치류를 이항 술어로 나타내므로 곱이 필요 없다 (19.8). 따라서 M12는 곱 타입, 매개변수화된 `typedef`, 타입 생성자를 지원하지 않고, 일반 곱·몫 라이브러리를 완료 기준에서 제외한다. 곱은 M14의 귀납적 자료형(생성자와 recursor로 사영이 정의된다)에서 다룬다.

### 19.8. 수 체계의 구성 경로

| 수 체계 | 기반 타입 τ                                       | 술어 $P$                                                                                                                                  |
| ------- | ------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------- |
| `Int`   | $\mathit{Nat} \to \mathit{Nat} \to \mathsf{Prop}$ | $\lambda C.\, \exists x\, y.\, \forall u\, v.\ C\,u\,v \leftrightarrow x + v = u + y$                                                     |
| `Rat`   | $\mathit{Int} \to \mathit{Int} \to \mathsf{Prop}$ | 분모가 양수인 분수의 동치류: $\lambda C.\, \exists p\, q.\ 0 < q \land \forall a\, b.\ C\,a\,b \leftrightarrow (0 < b \land a\,q = p\,b)$ |
| `Real`  | $\mathit{Rat} \to \mathsf{Prop}$                  | 데데킨트 하절단 (비어 있지 않음, 진부분집합, 아래로 닫힘, 최대 원소 없음)                                                                 |

연산은 다음 순서로 정의한다. 정수의 덧셈을 예로 든다.

1. 메타 수준 축약으로 표현의 연산을 쓴다: $\mathrm{sum}(A, B) = \lambda u\, v.\ \exists a\, b\, c\, d.\ A\,a\,b \land B\,c\,d \land (a + c) + v = u + (b + d)$.
2. 닫힘을 증명한다: $\forall i\, j{:}\mathit{Int}.\ P(\mathrm{sum}(\hat i, \hat j))$ (실험의 `sum_is_int`와 T1).
3. T4($k = 2$, $\sigma_1 = \sigma_2 = \mathit{Int}$, $F = \lambda i\, j.\, \mathrm{sum}(\hat i, \hat j)$)로 $\exists g.\ \forall i\, j.\ \widehat{g\,i\,j} = \mathrm{sum}(\hat i, \hat j)$를 얻는다.
4. 상수 명세로 `int.add`를 도입한다. 법칙은 $\forall i\, j.\ \widehat{\mathrm{add}(i, j)} = \mathrm{sum}(\hat i, \hat j)$이다.
5. 대표자 독립성은 실험의 `sum_rep`이 보인다: 대표 $(x_1, y_1)$, $(x_2, y_2)$의 합의 동치류는 $(x_1 + x_2, y_1 + y_2)$의 동치류이다.

정수끼리의 등식은 T2로 동치류의 등식(함수 등식)으로 바뀌고, 점마다의 동치에서 함수 등식을 얻는 데 `hol.funext`, `hol.propext`가 쓰인다. 실수의 상한을 전체 함수로 두려면, `classical.em` 아래에서 "위로 유계이고 비어 있지 않으면 합집합, 아니면 0의 절단"인 술어가 항상 절단임을 보이고 T4를 쓴다. 선택은 필요 없다 (M12d에서 확정).

**M12c 구현** ([language-spec.md §20](language-spec.md#20-정수와-유리수-라이브러리-m12c)): `num.int`, `num.rat`은 위 절차를 생성 함수 `mk`(정수 `mk(x, y)` = $x - y$, 유리수 `mk(p, n)` = $p/(n+1)$)로 정리한다. 먼저 T4와 상수 명세로 `mk`를 도입하고 `mk_eq`(대표의 관계)와 `mk_surj`(모든 원소가 `mk`의 값)를 증명한다. 연산의 결과 동치류는 표현 연산 대신 "$x = \mathrm{mk}\,\bar w$인 대표 $\bar w$에 대해 $\mathrm{mk}(f\,\bar w)$의 동치류"로 쓰며, 위 2와 5는 대표자 독립성 정리 하나(`<op>_respects`)로 합쳐진다. 유리수의 분모는 구성상 양수이다. 역수는 `inv(0) = 0`인 전체 함수이며 부호에 따른 경우 나눔으로 닫힘을 보인다. 두 Theory는 새 공리 없이 `arith`의 공리, `hol.funext`, `hol.propext`에만 의존한다.

**M12d 구현** ([language-spec.md §21](language-spec.md#21-실수-라이브러리-m12d)): `Real`은 원소가 곧 절단이므로 대표 없이 결과 절단을 직접 써서 T4로 연산을 정의한다. 최소 상계는 절단들의 합집합이며 $k = 0$인 T4로 실수가 된다 (선택과 `classical.em` 없음). 순서의 전순서성과 $x + (-x) = 0$은 `classical.em`을 쓴다. 곱셈은 양의 부분끼리의 곱 `pmul`(모든 실수에 대해 절단)과 분해 $x = x^+ - x^-$로 정의하여, 정수를 자연수 쌍에서 만들 때처럼 `pmul`의 반환 법칙에서 체 법칙을 얻는다. 역수 $1/x$($x > 0$)의 절단은 $x$에 양의 원소가 있는지로 경우를 나누므로 그 존재 정리가 `classical.em`을 쓰고, 제곱근은 절단 $\{q \mid q < 0 \lor q^2 \in x\}$이다. 선택은 쓰지 않는다.

**M12e 구현** ([language-spec.md §22](language-spec.md#22-기초-해석학-라이브러리-m12e)): `num.analysis`는 새 타입 없이 `num.real` 위에 절댓값(상수 명세 $|x| = x^+ + x^-$)만 더한다. 수렴 $s \to l$은 고차 명시 정의 대신 커널 밖의 약어이며(D3), 수열 연산은 람다 항이다. 결국 성립함의 결합은 술어 변수 $P, Q : \mathit{Nat} \to \mathsf{Prop}$에 대한 정리 `eventually_and` 하나로 증명하고 람다 항으로 인스턴스화한다. 코시 수열의 극한은 결국 하계인 실수들의 집합의 최소 상계이며 `lub_exists`의 존재 명제에서 얻는다. 연속성도 약어이고, 닫힌 구간의 연속은 구간 안의 점으로 제한한다. 중간값 정리의 점은 $\{x \in [a, b] \mid f\,x \le v\}$의 최소 상계이다. 선택은 쓰지 않는다.

### 19.9. 실험 결과

이 절은 비규범적이다 (2026-11-30).

**AxiomWeave** ([experiments/m12a/classes.py](../experiments/m12a/classes.py), 현재 L4 커널):

| 정리         | 내용                                                                                   | 의존 공리                                             |
| ------------ | -------------------------------------------------------------------------------------- | ----------------------------------------------------- |
| `sum_rep`    | 대표 $(x_1, y_1)$, $(x_2, y_2)$의 동치류의 합 술어는 $(x_1 + x_2, y_1 + y_2)$의 동치류 | `arith.add_succ`, `add_zero`, `induction`, `succ_inj` |
| `sum_is_int` | 정수 동치류의 합 술어는 정수 동치류                                                    | 같음                                                  |
| `pair_inj`   | 외연이 같은 순서쌍 술어의 성분은 같다                                                  | 없음                                                  |

외연성, `classical.em`, 선택 원리는 쓰이지 않았다. 새 타입의 값으로 만드는 단계(T4와 상수 명세)는 M12b에서 구현하여 [examples/logic/type_definitions.py](../examples/logic/type_definitions.py)에서 확인하였다 (`Int`, `add`, `EvenInt`, `double`).

**Lean 4.36.0** ([experiments/m12a/IntClasses.lean](../experiments/m12a/IntClasses.lean)): 같은 표현의 `Subtype`과 `Quotient`의 `#print axioms`.

| 선언                                                   | 대응하는 AxiomWeave 구성               | Lean 공리                                        |
| ------------------------------------------------------ | -------------------------------------- | ------------------------------------------------ |
| `sum_isInt`                                            | 닫힘 증명                              | `propext`, `Quot.sound` (`omega` 전술에서)       |
| `IntT.add` = `⟨sumC a.1 b.1, …⟩`                       | T4 + 상수 명세                         | `sum_isInt`와 같음 (구성은 공리를 더하지 않는다) |
| `IntT.rep_inj` = `Subtype.ext`                         | T2                                     | 없음                                             |
| `IntT.addByChoice` = `Classical.choose …`              | 유일 선택                              | `Classical.choice`가 더해진다                    |
| `zero_add_rep` (명세 상수를 매개변수로)                | 상수 명세의 내보내기                   | `Classical.choice` 없음                          |
| `IntQ.add` = `Quotient.lift₂ …`                        | 몫 타입                                | `propext`, `Quot.sound` (`omega`에서)            |
| `toT : IntQ → IntT`와 `toT_inj`, `toT_surj`, `toT_add` | 두 표현의 대응: 덧셈을 보존하는 전단사 | `propext`, `Quot.sound`                          |
| `ofT : IntT → IntQ` (역함수)                           | 대표자를 꺼내는 함수                   | `Classical.choice`가 더해진다                    |

결론: 19.10의 Lean 변환은 `Classical.choice`를 쓰지 않는다. 유일 선택을 도입했다면 Lean 교차 검증에 `Classical.choice`가 나타났을 것이다. 두 표현의 대응은 `toT`가 덧셈을 보존하는 전단사(단사·전사를 명제로)라는 것으로 선택 없이 증명된다. 역방향의 *함수* `ofT`만 `Classical.choice`를 필요로 하는데, 이는 존재 양화에서 대표자를 꺼내는 단계로 19.2에서 L4가 할 수 없는 것과 같다.

### 19.10. Lean 변환

| AxiomWeave                                                 | Lean 4                                                                                                                                        |
| ---------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------- |
| $\mathsf{typedef}\ T\ \mathsf{over}\ \tau\ \mathsf{by}\ P$ | `def T : Type := { f : τ // P f }`                                                                                                            |
| $\mathrm{rep}_T(t, \bar x)$                                | `t.val x̄`                                                                                                                                     |
| T1, T2                                                     | `t.property`, `Subtype.ext`                                                                                                                   |
| T4                                                         | `fun F h => ⟨fun s̄ => ⟨F s̄, h s̄⟩, fun _ => rfl⟩`                                                                                              |
| $\mathsf{spec}\ c\ \mathsf{by}\ e$                         | `e`는 정리로 내보내고, `c`와 그 법칙은 `c`를 쓰는 정리의 명시적 매개변수 `(c : σ) (hc : Q c)`로 옮긴다. `Classical.choose`로 정의하지 않는다. |

- 명세 상수를 매개변수로 옮기면 Lean은 "법칙을 만족하는 모든 $c$에 대해" 정리를 검사하며, 이는 19.6의 ∃-제거 논증과 같다. `#print axioms` 대조(language-spec §18.8)에는 대응표를 더할 필요가 없다.
- 구현(M12b)은 명세 상수와 법칙을 그 뒤의 **모든** 선언(`typedef`, 정의, 공리, 정리)의 매개변수로 둔다. 술어가 명세 상수를 쓰는 `typedef`(예: `EvenInt`)도 그 매개변수를 받는 `abbrev`가 되고, 그 타입이나 정리를 쓰는 곳은 매개변수를 그대로 넘긴다. 자세한 형태는 [interop-spec.md §3.11](interop-spec.md#311-타입-정의와-상수-명세-l4t)에 있다.

### 19.11. 결정 요청

| 번호       | 결정                       | 권장                                                                                                                                                                                                      |
| ---------- | -------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| D1         | `typedef`의 계약           | `rep`와 T1, T2, T4만. `abs` 없음, 비어 있지 않음의 증명 없음                                                                                                                                              |
| D2         | 상수 명세                  | 닫힌(매개변수 없는) 존재 정리에서만 도입                                                                                                                                                                  |
| D3         | 고차 명시 정의와 유일 선택 | 둘 다 M12에 두지 않는다 (메타 수준 축약, T4로 충분)                                                                                                                                                       |
| D4         | 법칙의 공리 의존성         | `hol.funext`, `hol.propext`에 의존 (19.6의 근거에 맞춤)                                                                                                                                                   |
| D5         | 기반 타입과 매개변수화     | 기반 타입은 $S_1 \to \cdots \to S_n \to \rho$ 꼴만, 종 매개변수·타입 생성자 없음. 일반 곱은 M14                                                                                                           |
| D6         | 단편 이름                  | `L4T` (L4의 모든 구성을 포함)                                                                                                                                                                             |
| D7         | Lean 변환                  | 19.10                                                                                                                                                                                                     |
| D8 (승인)  | 종 매개변수를 가진 공리    | `typedef`를 담은 번들에서는 종 매개변수를 가진 공리가 표준 공리(`hol.funext`, 해시로 식별)뿐이다. 의도적으로 넓은 제한이며, 가져온 선언을 포함한 모든 선언을 검사하고 허용 정책으로 우회할 수 없다 (19.6) |
| D9 (승인)  | 일반 상수 (C1)             | 서명에 `typedef` 종을 담은 `const` 선언을 허용하지 않는다. 그런 상수는 상수 명세로만 도입한다. `typedef`가 자동으로 만드는 `rep`와 명시 정의는 이 제한의 대상이 아니다                                    |
| D10 (승인) | 재귀 정의 (C2)             | 확장 기호에 직접 또는 (명시 정의를 거쳐) 간접으로 의존하는 원시 재귀 정의를 허용하지 않는다. 서명과 정의 명제를 모두 검사한다. 명시 정의는 허용한다                                                       |
| D11 (승인) | T4의 인스턴스 범위 (C3)    | $T_k$의 T4의 타입 인자는 종 매개변수를 담지 않고, 그 안의 모든 종이 $T_k$ 이전의 종이거나 $T_k$ 자신이다 (재귀적 검사). 현재 논증을 위한 충분조건으로 채택한다                                            |

### 19.12. M12a 완료 기준의 현황

결정 D1–D7과 개정한 D8–D11은 2026-11-30에 승인되었다. 확인 과제와 두 차례의 외부 검토(2026-11-30)의 결과는 다음과 같다.

| 완료 기준                                                  | 현황                                                                                                                                                                                                                                                                                                                                                                                            |
| ---------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 선택 원리 없는 곱 사영과 구체적인 몫 덧셈의 정의·증명 예제 | 충족. 몫 덧셈은 술어 수준에서 증명하였고(19.9), 연산 함수의 정의는 Lean(`IntT.add`)에서 보였다. 사영은 불가능하다는 근거(19.2)와 대안(M14)으로 대체하였다. AxiomWeave 커널에서의 연산 정의는 M12b의 완료 기준이다.                                                                                                                                                                              |
| `typedef`와 고차 명시 정의의 규칙과 보존성 근거            | 충족 (D8–D11 승인). 규칙 대조에서 토포스 완전성 논증의 한계를 찾아 상대화 번역으로 바꾸었고, 두 차례의 외부 검토에 따라 보존성 정리의 범위(확장 기호에 의존하지 않는 선언은 기초 환경), 뒤에서부터의 제거 절차와 단계마다 조건이 유지되는 이유, 조건 C1–C3과 D8의 적용 방법(C2는 본문과 간접 의존까지, C3은 종 매개변수 금지와 재귀적 검사), `typedef → spec → typedef` 예제를 더하였다 (19.6). |
| 타입 생성자·다형 상수의 지원 범위 확정                     | 충족 (19.7, D5)                                                                                                                                                                                                                                                                                                                                                                                 |
| 작은 예제의 Lean 교차 검증과 공리 의존성 확인              | 충족. `Subtype`·`Quotient` 표현의 대응을 선택 없이 증명하였다 (19.9).                                                                                                                                                                                                                                                                                                                           |
| 필요한 추가 논리 원리에 대한 명시적인 결론                 | 충족: T4와 상수 명세 외에는 없다. 유일 선택은 필요 없다 (19.5).                                                                                                                                                                                                                                                                                                                                 |

**M12a는 완료되었다 (2026-11-30).** 결합 예제의 기계적 확인과 각 조건의 거부 사례(19.6의 목록)는 M12b에서 커널 테스트로 확인하였다 (2026-12-01). 별도로 발견한 L2D 원시 재귀 정의의 근거 범위 문제(19.6)는 M12a와 독립된 과제로 기록하였다.

## 20. 단편 L5: 귀납적 자료형과 다형성 (M14a)

> **상태:** 확정 (M14a, 2026-12-03 승인) · 구현은 M14b–M14d. 결정(2026-12-03): 자료형은 커널이 선언을 검사하여 규칙을 만든다, 재귀자의 근거는 토포스 의미론이며 유일 선택을 표준 공리로 명시한다, 범위는 rank-1 다형성과 유한 분기 자료형, M12처럼 하위 단계(M14a 명세 → M14b 커널 → M14c DSL과 기본 자료형 → M14d 유한합·유한 집합·라그랑주 정리)로 나눈다. 커널 인코딩: [kernel-spec.md §21](kernel-spec.md#21-단편-l5-귀납적-자료형과-다형성). 이 절에서 정하지 않은 사항은 §19의 L4T를 따른다. 단편 이름은 `L5`이다.

### 20.1. 범위

| 포함                                                                                         | 제외 (범위 밖)                                                     |
| -------------------------------------------------------------------------------------------- | ------------------------------------------------------------------ |
| 타입 생성자: 타입 매개변수를 받는 자료형 $\mathit{List}\ \alpha$, $\mathit{Prod}\ \alpha\ \beta$ | 고계 타입 생성자($F : \mathsf{Type} \to \mathsf{Type}$), 타입 클래스 |
| rank-1 다형 상수: 생성자, 재귀자, 다형 명시 정의 (사용마다 타입 인자를 기록)                  | 타입에 대한 양화, 의존 타입                                        |
| 유한 분기 귀납적 자료형: 생성자 인자는 정의하는 타입 자신이거나 그 타입을 담지 않는 타입      | 상호 재귀, 중첩 재귀($\mathit{List}\ T$ 안의 $T$), 무한 분기($\mathit{Nat} \to T$) |
| 생성자의 단사·서로 다름, 귀납 원리, 재귀자와 그 정의 등식                                    | 공귀납, 몫 타입의 새 규칙                                          |
| `arith.Nat`의 재귀자 (결과 타입 임의)                                                        | `arith.Nat`을 새 자료형으로 바꾸기 (기존 해시 유지)                 |
| 표준 공리 `hol.choice.unique_choice`                                                         | 일반 선택 공리, 기술 연산자                                        |

### 20.2. 타입

L4의 타입(§18.3)에 타입 생성자의 적용을 더한다.

$$\tau ::= \mathsf{Prop} \mid S \mid \alpha \mid \tau \to \tau \mid D\ \tau_1 \cdots \tau_k \quad (k \ge 1)$$

- $D$는 매개변수 $k$개로 선언된 자료형이다. 매개변수가 없는 자료형은 종 $S$와 같이 쓴다.
- 타입의 같음은 구조적 같음이다. 매개변수 대입은 타입 안의 매개변수를 구조적으로 바꾼다.

### 20.3. 자료형 선언

자료형 $D$는 서로 다른 타입 매개변수 $\alpha_1, \ldots, \alpha_k$ ($k \ge 0$)와 생성자 목록 $c_1, \ldots, c_m$ ($m \ge 0$)으로 선언한다. 생성자 $c_i$의 인자 타입을 $\sigma_{i1}, \ldots, \sigma_{in_i}$라 하고 $\bar D = D\ \alpha_1 \cdots \alpha_k$로 쓴다.

$$c_i : \sigma_{i1} \to \cdots \to \sigma_{in_i} \to \bar D$$

**적격 조건.**

| 번호 | 조건                                                                                                                                                                                           |
| ---- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| P1   | 각 $\sigma_{ij}$는 정확히 $\bar D$(**재귀 인자**)이거나, $D$를 담지 않는 타입(**일반 인자**)이다. $D$가 함수 타입이나 다른 자료형의 인자 안에 나타나면 거부한다 (중첩·무한 분기는 범위 밖). |
| P2   | 일반 인자의 타입에 나타나는 매개변수는 $\alpha_1, \ldots, \alpha_k$뿐이고, 종과 자료형은 $D$보다 앞서 수락된 것이다. 일반 인자는 함수 타입과 $\mathsf{Prop}$을 담을 수 있다.                   |
| P3   | 생성자 이름과 $D$, 재귀자 $D.\mathrm{rec}$의 이름은 서로 다르고 환경에 없다.                                                                                                                  |

- 생성자가 없거나($m = 0$) 모든 생성자가 재귀 인자를 가지면 $D$는 빈 타입이다. L4는 빈 타입을 허용하므로 거부하지 않는다 (D8과 같은 이유로 E8이 필요하다).
- 생성자와 재귀자는 **다형 상수**이다. 사용마다 매개변수의 값(타입 인자)을 기록하며, 상수는 모든 인자에 적용해야 한다 (L4와 같이 부분 적용은 람다로 쓴다).

### 20.4. 규칙

$\theta = [\bar\tau/\bar\alpha]$는 매개변수의 인스턴스화이다. 아래 법칙은 $\theta$를 적용하여 쓴다. $\bar a = a_1, \ldots, a_{n_i}$이고, $R_i \subseteq \{1, \ldots, n_i\}$는 $c_i$의 재귀 인자의 위치이다.

| 규칙 | 법칙 (타입 인자 $\theta$에서)                                                                                                                                                                                                                                             | 의존 공리                                     |
| ---- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------- |
| I1 단사 | $c_i$ ($n_i \ge 1$): $\forall \bar a\, \bar b.\ c_i\,\bar a = c_i\,\bar b \to a_1 = b_1 \land \cdots \land a_{n_i} = b_{n_i}$ (연언은 왼쪽 결합)                                                                                                                    | `hol.funext`, `hol.propext`                   |
| I2 다름 | $i < j$: $\forall \bar a\, \bar b.\ \neg\, c_i\,\bar a = c_j\,\bar b$                                                                                                                                                                                              | 같음                                          |
| I3 귀납 | $\forall P{:}\bar D \to \mathsf{Prop}.\ H_1 \to \cdots \to H_m \to \forall x.\ P\,x$, $H_i = \forall \bar a.\ P\,a_{r_1} \to \cdots \to P\,a_{r_q} \to P\,(c_i\,\bar a)$ ($r_1 < \cdots < r_q$는 재귀 인자의 위치, $q = 0$이면 $\forall \bar a.\ P\,(c_i\,\bar a)$) | 같음 |
| I4 재귀 | 결과 타입 $\gamma$(임의의 타입)에 대해 $\mathrm{rec}_\gamma : F_1 \to \cdots \to F_m \to \bar D \to \gamma$, $F_i = \sigma_{i1} \to \cdots \to \sigma_{in_i} \to \underbrace{\gamma \to \cdots \to \gamma}_{|R_i|} \to \gamma$. 법칙: 각 $i$에 대해 $\forall \bar f\ \forall \bar a.\ \mathrm{rec}\,\bar f\,(c_i\,\bar a) = f_i\,\bar a\,(\mathrm{rec}\,\bar f\,a_{r_1}) \cdots (\mathrm{rec}\,\bar f\,a_{r_{|R_i|}})$ | 같음과 `hol.choice.unique_choice`             |
| N 자연수 재귀 | `arith.Nat`의 재귀자 $\mathrm{natrec}_\gamma : \gamma \to (\mathit{Nat} \to \gamma \to \gamma) \to \mathit{Nat} \to \gamma$. 법칙: $\forall z\, s.\ \mathrm{natrec}\,z\,s\,0 = z \land \forall n.\ \mathrm{natrec}\,z\,s\,(S\,n) = s\,n\,(\mathrm{natrec}\,z\,s\,n)$ | `arith.succ_ne_zero`, `arith.succ_inj`, `arith.induction`와 I4의 공리 |

- I3의 전제 순서는 생성자 순서이다. 법칙의 정확한 인코딩은 kernel-spec §21.5가 정한다.
- 재귀자의 결과 타입 $\gamma$에는 제한이 없다. 함수 타입, $\mathsf{Prop}$, `typedef` 종(`Real`), 자료형, $\bar D$ 자신을 모두 쓸 수 있다. M16의 실수값 부분합은 N(또는 리스트의 I4)으로 정의한다.
- 생성자의 완전성 $\forall x.\ \exists \bar a.\ x = c_1\,\bar a \lor \cdots$와 재귀자의 유일성은 I3과 외연성에서 정리로 얻으므로 규칙으로 두지 않는다.
- N은 `arith.Nat`을 바꾸지 않는다. `arith`의 공리와 해시, L3·L2D의 원시 재귀 정의는 그대로이다.

### 20.5. 다형 명시 정의

L2D의 명시 정의(§17.1)를 L5에서 넓힌다.

- 정의는 타입 매개변수 $\bar\alpha$를 가질 수 있고, 인자와 결과는 모든 타입(함수 타입, $\mathsf{Prop}$, 자료형 포함)이다.
- 정의 명제는 $\forall \bar x.\ f\,\bar x = t$이고, $t$는 L5 항(람다, 변수 적용, 생성자, 재귀자, 앞선 다형 정의 포함)이다. $t$의 자유 변수는 $\bar x$, 타입의 매개변수는 $\bar\alpha$에 있어야 하며, $f$ 자신은 나타나지 않는다. 재귀는 재귀자로 쓴다.
- 보존성은 L2D 명시 정의와 같다: 포화 적용 $f_\theta\,\bar u$를 $t\theta[\bar u/\bar x]$로 바꾸어 없앤다 (L4의 유전 대입). 의존 공리는 없다 (본문이 쓰는 규칙의 공리는 정의 등식을 쓴 도출에 그 규칙의 사용으로 나타난다).
- 원시 재귀 정의(§17.1의 둘째 꼴)는 L5에서도 단형·일차 그대로이며 D10을 따른다. 결과 타입이 확장 기호인 재귀는 N과 I4로 한다.
- 타입 매개변수가 없는 `const` 선언과 공리는 바뀌지 않는다. 다형 `const`(해석되지 않는 다형 상수)는 두지 않는다 (C1과 같은 이유: 빈 타입에서 원소를 만들 수 있게 된다).

### 20.6. 유일 선택 공리

$$\texttt{hol.choice.unique\_choice}[\alpha, \beta] : \forall R{:}\alpha \to \beta \to \mathsf{Prop}.\ (\forall x.\ \exists y.\ R\,x\,y \land \forall z.\ R\,x\,z \to z = y) \to \exists f{:}\alpha \to \beta.\ \forall x.\ R\,x\,(f\,x)$$

- 새 표준 Theory `hol.choice`가 이 공리 하나를 선언한다. 기존 Theory `hol`과 그 번들은 바뀌지 않는다.
- 외연 정책 `EXTENSIONAL_AXIOMS`에 더한다. 최소 정책 `STANDARD_AXIOMS`는 바뀌지 않는다.
- 유일 선택은 모든 토포스에서 성립하므로 외연 공리와 함께 써도 토포스 모형에서 건전하다. 일반 선택 원리(배중률을 함의)가 아니며, `classical.em`과 독립이다.
- Lean 변환: 정리로 옮겨 `Classical.choose`로 증명한다. `#print axioms` 대조에서 `hol.choice.unique_choice` ↦ `Classical.choice`(그리고 Lean이 함께 보고하는 `propext`, `Quot.sound`)이다.

### 20.7. 보존성과 건전성의 근거

이 절은 비규범적인 증명 개요이다. 형식화는 M15의 대상이다. 주장의 범위를 규칙별로 나눈다.

**(1) 자료형 자체 (I1–I3): L4T + 외연성 위에서 보존적.** 유한 분기 자료형은 기존 타입 위의 술어 인코딩으로 만들 수 있으므로, §19.6의 상대화 번역과 같은 방법으로 없앤다.

- 인코딩: $\bar D$의 원소를 "주소별 표지" 술어로 나타낸다. 주소는 생성자 경로를 부호화한 자연수(`arith.Nat`), 표지는 생성자 번호와 각 일반 인자 타입 $\sigma$에 대한 술어 $\mathit{Nat} \to \sigma \to \mathsf{Prop}$의 모음이다. 생성자는 이 술어들을 만드는 람다 항이며(유일 선택 불필요), I1·I2는 `hol.funext`, `hol.propext`로 증명된다. $\bar D$는 생성자로 닫힌 가장 작은 술어(비술어적 정의)로 잘라 낸 부분이며, 그 부분에 대해 I3이 증명된다.
- 인코딩은 타입 매개변수에 대해 균일하므로 매개변수를 가진 채로 정의된다. 따라서 `typedef`의 C3이 겪은 "매개변수로 숨긴 인스턴스" 문제가 없다 (생성자는 어떤 $\theta$에서도 같은 람다 항이다).
- 번역은 §19.6의 부분 동치 관계 해석과 같은 구조이고, (B1)–(B4)와 같은 보조 정리가 성립한다. 일반 인자 타입이 `typedef` 종을 담는 경우(예: `Real`의 쌍)도 인코딩이 그 타입에 대해 균일하므로 `typedef`의 번역과 교환된다.
- 주소의 부호화에 자연수와 그 산술이 필요하므로, 자료형 선언은 환경에 `arith`의 공리가 있을 때만 수락한다 (E4).

**(2) 재귀자 (I4, N): L4T + 외연성 + 유일 선택 위에서 보존적, 모든 토포스에서 건전.**

- 재귀 함수의 그래프 $G \subseteq \bar D \times \gamma$를 정의 등식으로 닫힌 가장 작은 관계로 정의하면, I3으로 $\forall x.\ \exists! y.\ G\,x\,y$가 증명된다. 이를 함수로 바꾸는 단계가 정확히 유일 선택이다 (`hol.choice.unique_choice`의 인스턴스, $\alpha = \bar D$, $\beta = \gamma$). 그 함수에서 재귀자를 정의하면 I4의 법칙이 나온다. 재귀 함수의 인자 $\bar f$에 대해 균일하게 하려면 $\bar f$를 매개변수로 둔 관계에 유일 선택을 쓴다 ($\alpha = F_1 \times \cdots$ 대신 커리된 타입으로 차례로 적용).
- 그러므로 I4를 쓰는 도출은 유일 선택을 쓰는 도출로 바뀌며, I4의 의존 공리에 `hol.choice.unique_choice`를 기록하는 것이 정직하다. N도 `arith.Nat`의 그래프에 같은 논증을 쓴다 (`arith`의 공리가 자연수를 생성된 구조로 만든다).
- 토포스 의미론: 모든 토포스에서 유일 선택이 성립하고, 자연수 대상(NNO)이 있으면 유한 분기 자료형(다항 함자의 시작 대수)이 존재한다. 따라서 L5는 NNO를 가진 모든 토포스에서 건전하며, 특히 일관적이다 (L4T와 함께, 외연 공리와 함께).
- **주장하지 않는 것:** 유일 선택 없는 L4T + 외연성 위에서 I4·N의 보존성. 2026-12-03의 검토에서 L4가 토포스에 대해 완전하지 않음(§19.6의 규칙 체계 대조)을 다시 확인하였고, 그래프에서 함수로 가는 단계가 유일 선택이므로 이 주장은 하지 않는다.

**(3) 다형 명시 정의:** 펼쳐서 없앤다 (20.5). 본문의 재귀자 사용은 (2)로 넘어간다.

**조건.**

| 번호 | 조건                                                                                                                                         | 이유                                                                                                                                                       |
| ---- | -------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------- |
| E1   | P1–P3 (유한 분기, 균일 매개변수, 새 이름)                                                                                                     | (1)의 인코딩과 (2)의 그래프 논증의 전제. 중첩·무한 분기는 다른 인코딩이 필요하다.                                                                          |
| E2   | 규칙 I1–I4의 결론은 커널이 선언에서 계산한다. 사용자가 법칙을 공리로 쓰지 않는다.                                                            | 법칙이 선언과 맞음을 커널이 보장한다.                                                                                                                       |
| E3   | 재귀자와 N은 환경에 `hol.funext`, `hol.propext`, `hol.choice.unique_choice`가 표준 해시로 있을 때만 쓸 수 있다.                                 | 의존 공리가 그 해시의 공리여야 공리 의존성이 의미를 갖는다 (`typedef`의 규칙과 같음).                                                                        |
| E4   | 자료형 선언은 환경에 `arith`의 공리 7개와 `hol.funext`, `hol.propext`가 표준 해시로 있을 때만 수락한다.                                      | (1)의 인코딩이 자연수를 쓴다. N은 `arith`의 공리 셋에 의존을 기록한다.                                                                                      |
| E5   | 다형 `const`와 다형 사용자 공리는 두지 않는다. 생성자·재귀자·다형 정의만 다형 상수이다.                                                      | 빈 자료형에서 원소를 만드는 우회 (D8, C1과 같은 종류).                                                                                                     |
| E6   | 자료형의 일반 인자에 나타나는 종과 자료형은 그 자료형보다 앞서 수락된 것이다. `typedef`의 T4 타입 인자에 자료형 타입을 쓸 때 D11(C3)의 순서 조건은 자료형도 포함하여 적용한다. | §19.6의 역순 제거가 자료형에도 성립하도록. T4에서 $\mathit{List}\ \alpha$처럼 매개변수를 담은 타입은 C3에 따라 계속 거부된다.                             |
| E7   | 원시 재귀 정의의 D10은 그대로이다. 자료형의 생성자·재귀자는 확장 기호로 취급하지 않지만, 그 타입 인자나 일반 인자에 확장 기호가 있으면 그 사용은 확장 기호에 의존한다. | 확장 기호로의 재귀는 L2D가 아니라 I4·N(유일 선택 의존)으로만 한다.                                                                                          |
| E8   | 자료형을 담은 번들에서 종 매개변수를 가진 공리는 표준 공리(`hol.funext`, `hol.choice.unique_choice`, 해시로 식별)뿐이다.                     | D8과 같다: 다형 사용자 공리 $\exists x{:}\alpha.\ x = x$와 빈 자료형에서 $\bot$.                                                                            |
| E9   | `const` 선언의 서명에 자료형(`inductive`) 종을 허용하지 않는다. 자료형 위의 상수는 명시 정의(또는 상수 명세)로만 도입한다.                    | D9(C1)와 같다: `const c : Empty`와 빈 자료형의 귀납(I3)으로 공리 없이 $\bot$이 도출되며, (1)의 상대화 번역 (B2)가 성립하지 않는다.                          |

### 20.8. 기존 단편과의 관계

- L0–L4T 번들의 인코딩, 해시, 검사는 바뀌지 않는다. L5 번들만 새 구성을 쓸 수 있다.
- `STANDARD_AXIOMS`는 바뀌지 않는다. `EXTENSIONAL_AXIOMS`에 `hol.choice.unique_choice`가 더해지지만, 이 공리를 선언하지 않은 번들의 판정은 바뀌지 않는다.
- `hol` Theory, 수 체계와 `alg.*` Theory의 선언 해시는 바뀌지 않는다.
- M12 로드맵의 "타입 정의에 의존하는 원시 재귀 금지(D10)"는 유지하되, 같은 목적의 재귀는 N과 I4로 한다 (로드맵 M14의 요구: 결과 타입이 타입 정의인 재귀 정의).

### 20.9. 예제

```text
inductive Option α | none | some (a : α)
inductive Prod α β | pair (a : α) (b : β)
inductive List α   | nil  | cons (x : α) (xs : List α)

fst  := λp. Prod.rec (λa b. a) p                     -- 다형 정의 (I4 사용)
append xs ys := List.rec ys (λx xs r. cons x r) xs
partial_sum (a : Nat → Real) n := natrec 0 (λk s. s + a k) n
```

- I1: $\mathrm{cons}\,x\,xs = \mathrm{cons}\,y\,ys \to x = y \land xs = ys$. I2: $\neg\, \mathrm{nil} = \mathrm{cons}\,x\,xs$. I3: 리스트의 귀납.
- `fst`, `append`, `partial_sum`의 정의 등식은 I4·N에서 나오므로 그 정리들은 `hol.choice.unique_choice`에 의존한다. 생성자의 단사만 쓰는 정리는 의존하지 않는다.

### 20.10. 결정 요청

| 번호 | 결정                              | 권장                                                                                                                                                  |
| ---- | --------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------- |
| M1   | 자료형의 도입 (승인 2026-12-03)   | 커널이 선언을 검사하여 I1–I4를 계산                                                                                                                   |
| M2   | 범위 (승인 2026-12-03)            | rank-1 다형성, 유한 분기, 상호·중첩 재귀 없음                                                                                                         |
| M3   | 재귀자의 근거 (승인 2026-12-03)   | 토포스 의미론, 유일 선택을 표준 공리 `hol.choice.unique_choice`로 명시하고 I4·N의 의존 공리로 기록                                                    |
| M4 (승인 2026-12-03) | 생성자·귀납의 의존 공리 | `hol.funext`, `hol.propext` (20.7의 (1)). 유일 선택에 의존하지 않는다.                                                                                |
| M5 (승인 2026-12-03) | `arith.Nat`의 재귀자 | 커널 규칙 N을 둔다 (M16의 부분합). `arith.Nat`과 그 해시는 바꾸지 않는다.                                                                              |
| M6 (승인 2026-12-03) | 다형 명시 정의 | 타입 매개변수와 모든 타입의 인자, L5 본문을 허용. 재귀는 재귀자로만. 다형 `const`·다형 사용자 공리는 두지 않는다 (E5)                                   |
| M7 (승인 2026-12-03) | 조건 E1–E8 | 20.7의 표대로. E8은 D8과 같이 의도적으로 넓은 제한이다                                                                                                |
| M8 (승인 2026-12-03) | Lean 변환 | 자료형은 Lean `inductive`, 재귀자는 Lean의 `rec`(`List.rec` 등)로 옮기고 I4 법칙은 `rfl`, 생성자 법칙은 `injection`·`noConfusion`으로 증명 (kernel-spec §21.8) |
