import AxiomCore.Hereditary

set_option autoImplicit false

namespace AxiomCore.Hereditary
open AxiomCore

/-- Ordinary typed syntax, in which β-redexes can be represented. -/
inductive Raw (C : Ty → Type) : List Ty → Ty → Type
  | var {Γ a} : Var a Γ → Raw C Γ a
  | const {Γ a} : C a → Raw C Γ a
  | lam {Γ a b} : Raw C (a :: Γ) b → Raw C Γ (.arr a b)
  | app {Γ a b} : Raw C Γ (.arr a b) → Raw C Γ a → Raw C Γ b

def Raw.isLam {C : Ty → Type} {Γ a} : Raw C Γ a → Bool
  | .lam _ => true
  | _ => false

def Raw.normal {C : Ty → Type} {Γ a} : Raw C Γ a → Prop
  | .var _ => True
  | .const _ => True
  | .lam b => normal b
  | .app f x => f.isLam = false ∧ normal f ∧ normal x

mutual
def eraseN {C : Ty → Type} {Γ a} : Nf C Γ a → Raw C Γ a
  | .ne n => eraseE n
  | .lam b => .lam (eraseN b)
def eraseE {C : Ty → Type} {Γ a} : Ne C Γ a → Raw C Γ a
  | .var i => .var i
  | .const c => .const c
  | .app f x => .app (eraseE f) (eraseN x)
end

theorem eraseE_not_lam {C : Ty → Type} {Γ a} (t : Ne C Γ a) :
    (eraseE t).isLam = false := by
  cases t <;> rfl

theorem erase_normal {C : Ty → Type} {Γ a} (t : Nf C Γ a) : (eraseN t).normal := by
  induction t using Nf.rec (motive_2 := fun _ _ n => (eraseE n).normal) with
  | ne n ih => exact ih
  | lam b ih => exact ih
  | var i => trivial
  | const c => trivial
  | app f x ihf ihx => exact ⟨eraseE_not_lam f, ihf, ihx⟩

theorem hsub_normal {C : Ty → Type} {Γ Δ a b} (r : Drop Γ Δ a)
    (v : Nf C Δ a) (t : Nf C Γ b) : (eraseN (hsub r v t)).normal :=
  erase_normal _

def applyN {C : Ty → Type} {Γ a b} : Nf C Γ (.arr a b) → Nf C Γ a → Nf C Γ b
  | .ne f, x => .ne (.app f x)
  | .lam body, x => hsub .here x body

@[simp] theorem eval_applyN {C : Ty → Type} {Γ a b} (f : Nf C Γ (.arr a b))
    (x : Nf C Γ a) (D : Nat → Type) (cs : ∀ {t}, C t → t.denote D)
    (ρ : Env (Ty.denote D) Γ) :
    evalN D cs ρ (applyN f x) = evalN D cs ρ f (evalN D cs ρ x) := by
  cases f with
  | ne n => rfl
  | lam body => simp only [applyN, eval_hsub, Drop.insert_here, evalN]

abbrev NSub (C : Ty → Type) (Γ Δ : List Ty) := ∀ {a}, Var a Γ → Nf C Δ a

def liftSub {C : Ty → Type} {Γ Δ : List Ty} {a : Ty} (σ : NSub C Γ Δ) :
    NSub C (a :: Γ) (a :: Δ)
  | _, .zero => .ne (.var .zero)
  | _, .succ i => renameN (fun {_} j => .succ j) (σ i)

mutual
def simultaneousN {C : Ty → Type} {Γ Δ a} (σ : NSub C Γ Δ) : Nf C Γ a → Nf C Δ a
  | .ne n => simultaneousE σ n
  | .lam b => .lam (simultaneousN (liftSub σ) b)
def simultaneousE {C : Ty → Type} {Γ Δ a} (σ : NSub C Γ Δ) : Ne C Γ a → Nf C Δ a
  | .var i => σ i
  | .const c => .ne (.const c)
  | .app f x => applyN (simultaneousE σ f) (simultaneousN σ x)
end

theorem eval_liftSub {C : Ty → Type} {Γ Δ : List Ty} {a : Ty} (σ : NSub C Γ Δ)
    (D : Nat → Type) (cs : ∀ {t}, C t → t.denote D) (ρ : Env (Ty.denote D) Δ)
    (x : a.denote D) :
    (fun {b} (i : Var b (a :: Γ)) => evalN D cs (extend ρ x) (liftSub σ i)) =
      @extend Ty (Ty.denote D) Γ a (fun {_} i => evalN D cs ρ (σ i)) x := by
  funext b i
  cases i with
  | zero => rfl
  | succ i => simp only [liftSub, eval_renameN]; rfl

theorem eval_simultaneous {C : Ty → Type} {Γ Δ a} (t : Nf C Γ a) (σ : NSub C Γ Δ)
    (D : Nat → Type) (cs : ∀ {t}, C t → t.denote D) (ρ : Env (Ty.denote D) Δ) :
    evalN D cs ρ (simultaneousN σ t) = evalN D cs (fun {_} i => evalN D cs ρ (σ i)) t := by
  induction t using Nf.rec
      (motive_2 := fun Γ a n => ∀ {Δ} (σ : NSub C Γ Δ) (ρ : Env (Ty.denote D) Δ),
        evalN D cs ρ (simultaneousE σ n) = evalE D cs (fun {_} i => evalN D cs ρ (σ i)) n)
      generalizing Δ with
  | ne n ih => exact ih σ ρ
  | lam b ih =>
      funext x
      simp only [simultaneousN, evalN]
      rw [ih (liftSub σ) (extend ρ x), eval_liftSub]
  | var i => rfl
  | const c => rfl
  | app f x ihf ihx =>
      rename_i Δ σ ρ
      simp only [simultaneousE, eval_applyN, evalE, ihf σ ρ, ihx σ ρ]

theorem simultaneous_normal {C : Ty → Type} {Γ Δ a} (t : Nf C Γ a) (σ : NSub C Γ Δ) :
    (eraseN (simultaneousN σ t)).normal := erase_normal _

end AxiomCore.Hereditary
