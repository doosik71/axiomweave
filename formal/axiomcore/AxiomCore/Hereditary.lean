import AxiomCore.Variables

set_option autoImplicit false

namespace AxiomCore.Hereditary
open AxiomCore

inductive Ty where
  | base : Nat → Ty
  | arr : Ty → Ty → Ty
  deriving DecidableEq

def Ty.size : Ty → Nat
  | .base _ => 1
  | .arr a b => a.size + b.size + 1

def Ty.denote (D : Nat → Type) : Ty → Type
  | .base s => D s
  | .arr a b => a.denote D → b.denote D

mutual
inductive Nf (C : Ty → Type) : List Ty → Ty → Type
  | ne {Γ a} : Ne C Γ a → Nf C Γ a
  | lam {Γ a b} : Nf C (a :: Γ) b → Nf C Γ (.arr a b)
inductive Ne (C : Ty → Type) : List Ty → Ty → Type
  | var {Γ a} : Var a Γ → Ne C Γ a
  | const {Γ a} : C a → Ne C Γ a
  | app {Γ a b} : Ne C Γ (.arr a b) → Nf C Γ a → Ne C Γ b
end

mutual
def renameN {C : Ty → Type} {Γ Δ : List Ty} {a : Ty} (r : Ren Γ Δ) : Nf C Γ a → Nf C Δ a
  | .ne n => .ne (renameE r n)
  | .lam b => .lam (renameN (liftRen r) b)
def renameE {C : Ty → Type} {Γ Δ : List Ty} {a : Ty} (r : Ren Γ Δ) : Ne C Γ a → Ne C Δ a
  | .var i => .var (r i)
  | .const c => .const c
  | .app f x => .app (renameE r f) (renameN r x)
end

mutual
def evalN {C : Ty → Type} {Γ : List Ty} {a : Ty} (D : Nat → Type)
    (cs : ∀ {t}, C t → t.denote D) (ρ : Env (Ty.denote D) Γ) : Nf C Γ a → a.denote D
  | .ne n => evalE D cs ρ n
  | .lam b => fun x => evalN D cs (extend ρ x) b
def evalE {C : Ty → Type} {Γ : List Ty} {a : Ty} (D : Nat → Type)
    (cs : ∀ {t}, C t → t.denote D) (ρ : Env (Ty.denote D) Γ) : Ne C Γ a → a.denote D
  | .var i => ρ i
  | .const c => cs c
  | .app f x => evalE D cs ρ f (evalN D cs ρ x)
end

theorem eval_renameN {C : Ty → Type} {Γ Δ : List Ty} {a : Ty} (t : Nf C Γ a)
    (r : Ren Γ Δ) (D : Nat → Type) (cs : ∀ {t}, C t → t.denote D)
    (ρ : Env (Ty.denote D) Δ) :
    evalN D cs ρ (renameN r t) = evalN D cs (fun {_} i => ρ (r i)) t := by
  induction t using Nf.rec
      (motive_2 := fun Γ a n => ∀ {Δ} (r : Ren Γ Δ) (ρ : Env (Ty.denote D) Δ),
        evalE D cs ρ (renameE r n) = evalE D cs (fun {_} i => ρ (r i)) n)
      generalizing Δ with
  | ne n ih => exact ih r ρ
  | lam b ih =>
      funext x
      simp only [renameN, evalN]
      rw [ih (liftRen r) (extend ρ x), extend_ren]
  | var i => rfl
  | const c => rfl
  | app f x ihf ihx =>
      rename_i Δ r ρ
      simp only [renameE, evalE]
      rw [ihf r ρ, ihx r ρ]

theorem eval_renameE {C : Ty → Type} {Γ Δ : List Ty} {a : Ty} (t : Ne C Γ a)
    (r : Ren Γ Δ) (D : Nat → Type) (cs : ∀ {t}, C t → t.denote D)
    (ρ : Env (Ty.denote D) Δ) :
    evalE D cs ρ (renameE r t) = evalE D cs (fun {_} i => ρ (r i)) t := by
  exact eval_renameN (.ne t) r D cs ρ

/-- Removing one typed de Bruijn position, possibly underneath more binders. -/
inductive Drop : List Ty → List Ty → Ty → Type
  | here {Γ a} : Drop (a :: Γ) Γ a
  | there {Γ Δ a b} : Drop Γ Δ a → Drop (b :: Γ) (b :: Δ) a

namespace Drop
inductive Located (a b : Ty) (Δ : List Ty) where
  | keep : Var b Δ → Located a b Δ
  | hit : b = a → Located a b Δ

def locate {Γ Δ : List Ty} {a : Ty} (r : Drop Γ Δ a) :
    ∀ {b : Ty}, Var b Γ → Located a b Δ :=
  match r with
  | .here => fun i => match i with
    | .zero => .hit rfl
    | .succ j => .keep j
  | .there q => fun i => match i with
    | .zero => .keep .zero
    | .succ j => match q.locate j with
      | .keep k => .keep (.succ k)
      | .hit h => .hit h

def insert {D : Nat → Type} {Γ Δ : List Ty} {a : Ty} (r : Drop Γ Δ a)
    (x : a.denote D) (ρ : Env (Ty.denote D) Δ) : Env (Ty.denote D) Γ :=
  fun {_} i => match r.locate i with
    | .keep j => ρ j
    | .hit h => h.symm ▸ x

@[simp] theorem insert_here {D : Nat → Type} {Γ : List Ty} {a : Ty}
    (x : a.denote D) (ρ : Env (Ty.denote D) Γ) :
    @insert D (a :: Γ) Γ a .here x ρ = @extend Ty (Ty.denote D) Γ a ρ x := by
  funext t i
  cases i <;> rfl

theorem insert_there {D : Nat → Type} {Γ Δ : List Ty} {a b : Ty}
    (r : Drop Γ Δ a) (x : a.denote D) (ρ : Env (Ty.denote D) Δ) (y : b.denote D) :
    @insert D (b :: Γ) (b :: Δ) a (.there r) x (extend ρ y) =
      @extend Ty (Ty.denote D) Γ b (r.insert x ρ) y := by
  funext t i
  cases i with
  | zero => rfl
  | succ i => cases h : r.locate i <;> simp [insert, locate, h]
end Drop

/-- A substituted neutral head is either still neutral or comes from a cut type
    at least as large as its result type. This bound makes β-reduction terminate. -/
inductive Result (C : Ty → Type) (a : Ty) (Γ : List Ty) (b : Ty) where
  | keep : Ne C Γ b → Result C a Γ b
  | hit : Nf C Γ b → b.size ≤ a.size → Result C a Γ b

def Result.normal {C : Ty → Type} {a b : Ty} {Γ : List Ty} : Result C a Γ b → Nf C Γ b
  | .keep n => .ne n
  | .hit n _ => n

abbrev SubAt (C : Ty → Type) (a : Ty) :=
  ∀ {Γ Δ : List Ty} {b : Ty}, Drop Γ Δ a → Nf C Δ a → Nf C Γ b → Nf C Δ b

abbrev Smaller (C : Ty → Type) (a : Ty) := ∀ c : Ty, c.size < a.size → SubAt C c

mutual
def stepN {C : Ty → Type} {a : Ty} (rec : Smaller C a)
    {Γ Δ : List Ty} {b : Ty} (r : Drop Γ Δ a) (v : Nf C Δ a) : Nf C Γ b → Nf C Δ b
  | .ne n => (stepE rec r v n).normal
  | .lam body => .lam (stepN rec (.there r) (renameN (fun {_} i => .succ i) v) body)
def stepE {C : Ty → Type} {a : Ty} (rec : Smaller C a)
    {Γ Δ : List Ty} {b : Ty} (r : Drop Γ Δ a) (v : Nf C Δ a) : Ne C Γ b → Result C a Δ b
  | .var i =>
    match r.locate i with
    | .keep j => .keep (.var j)
    | .hit h => by subst b; exact .hit v (Nat.le_refl _)
  | .const c => .keep (.const c)
  | .app (a := c) f x =>
    let arg := stepN rec r v x
    match stepE rec r v f with
    | .keep n => .keep (.app n arg)
    | .hit (.ne n) _ => .keep (.app n arg)
    | .hit (.lam body) bound =>
      .hit (rec c (by simp only [Ty.size] at bound; omega) .here arg body)
        (by simp only [Ty.size] at bound; omega)
end

/-- Total hereditary substitution: structural recursion above, strict type-size
    decrease whenever substitution exposes a β-redex. No fuel or partial definition. -/
def hsub {C : Ty → Type} {a : Ty} : SubAt C a :=
  stepN (fun c _ => @hsub C c)
termination_by a.size

@[simp] theorem hsub_zero {C : Ty → Type} {Γ : List Ty} {a : Ty} (v : Nf C Γ a) :
    hsub .here v (.ne (.var .zero)) = v := by
  rw [hsub]
  rfl

def SmallerCorrect {C : Ty → Type} {a : Ty} (rec : Smaller C a) (D : Nat → Type)
    (cs : ∀ {t}, C t → t.denote D) : Prop :=
  ∀ c (hc : c.size < a.size) {Γ Δ b} (r : Drop Γ Δ c) (v : Nf C Δ c)
    (t : Nf C Γ b) (ρ : Env (Ty.denote D) Δ),
    evalN D cs ρ (rec c hc r v t) = evalN D cs (r.insert (evalN D cs ρ v) ρ) t

theorem eval_stepN {C : Ty → Type} {a : Ty} (rec : Smaller C a)
    (D : Nat → Type) (cs : ∀ {t}, C t → t.denote D) (hrec : SmallerCorrect rec D cs)
    {Γ Δ b} (r : Drop Γ Δ a) (v : Nf C Δ a) (t : Nf C Γ b)
    (ρ : Env (Ty.denote D) Δ) :
    evalN D cs ρ (stepN rec r v t) = evalN D cs (r.insert (evalN D cs ρ v) ρ) t := by
  induction t using Nf.rec
      (motive_2 := fun Γ b n => ∀ {Δ} (r : Drop Γ Δ a) (v : Nf C Δ a)
        (ρ : Env (Ty.denote D) Δ),
        evalN D cs ρ (stepE rec r v n).normal = evalE D cs (r.insert (evalN D cs ρ v) ρ) n)
      generalizing Δ with
  | ne n ih => exact ih r v ρ
  | lam body ih =>
      funext x
      simp only [stepN, evalN]
      rw [ih (.there r) (renameN (fun {_} i => .succ i) v) (extend ρ x)]
      simp only [eval_renameN, extend_succ, Drop.insert_there]
  | var i =>
      rename_i Γ b Δ r v ρ
      cases h : r.locate i with
      | keep j => simp [stepE, h, Result.normal, evalN, evalE, Drop.insert]
      | hit he => cases he; simp [stepE, h, Result.normal, evalE, Drop.insert]
  | const c => rfl
  | @app Γ c b f x ihf ihx =>
      rename_i Δ r v ρ
      have hf := ihf r v ρ
      have hx := ihx r v ρ
      cases h : stepE rec r v f with
      | keep n =>
          simp only [h, Result.normal, evalN] at hf
          simp only [stepE, h, Result.normal, evalN, evalE]
          rw [hf, hx]
      | hit nf bound =>
          cases nf with
          | ne n =>
              simp only [h, Result.normal, evalN] at hf
              simp only [stepE, h, Result.normal, evalN, evalE]
              rw [hf, hx]
          | lam body =>
              simp only [h, Result.normal, evalN] at hf
              simp only [stepE, h, Result.normal]
              rw [hrec]
              rw [Drop.insert_here]
              change evalN D cs (extend ρ (evalN D cs ρ (stepN rec r v x))) body = _
              rw [congrFun hf (evalN D cs ρ (stepN rec r v x)), hx]
              rfl

/-- Hereditary substitution preserves denotation in every standard model. -/
theorem eval_hsub {C : Ty → Type} {a : Ty} (D : Nat → Type)
    (cs : ∀ {t}, C t → t.denote D) {Γ Δ b} (r : Drop Γ Δ a)
    (v : Nf C Δ a) (t : Nf C Γ b) (ρ : Env (Ty.denote D) Δ) :
    evalN D cs ρ (hsub r v t) = evalN D cs (r.insert (evalN D cs ρ v) ρ) t := by
  rw [hsub]
  apply eval_stepN
  intro c hc Γ Δ b r v t ρ
  exact eval_hsub D cs r v t ρ
termination_by a.size

end AxiomCore.Hereditary
