import Std

set_option autoImplicit false

namespace AxiomCore

/-- Typed de Bruijn index: zero is the innermost binder. -/
inductive Var {S : Type} (s : S) : List S → Type
  | zero {Γ} : Var s (s :: Γ)
  | succ {Γ t} : Var s Γ → Var s (t :: Γ)

namespace Var
variable {S : Type} {s t : S} {Γ Δ : List S}

def index {Γ : List S} : Var s Γ → Nat
  | .zero => 0
  | .succ i => index i + 1

theorem index_lt (i : Var s Γ) : i.index < Γ.length := by
  induction i with
  | zero => simp [index]
  | succ i ih => simp only [index, List.length_cons]; omega

def empty {α : Sort _} (i : Var s []) : α := nomatch i

end Var

abbrev Ren {S : Type} (Γ Δ : List S) := ∀ {s}, Var s Γ → Var s Δ

def liftRen {S : Type} {Γ Δ : List S} {t : S} (r : Ren Γ Δ) : Ren (t :: Γ) (t :: Δ)
  | _, .zero => .zero
  | _, .succ i => .succ (r i)

abbrev Env {S : Type} (D : S → Type) (Γ : List S) := ∀ {s}, Var s Γ → D s

def emptyEnv {S : Type} {D : S → Type} : Env D [] :=
  fun {s} (i : Var s []) => nomatch i

def extend {S : Type} {D : S → Type} {Γ : List S} {s : S}
    (ρ : Env D Γ) (x : D s) : Env D (s :: Γ)
  | _, .zero => x
  | _, .succ i => ρ i

@[simp] theorem extend_zero {S : Type} {D : S → Type} {Γ : List S} {s : S}
    (ρ : Env D Γ) (x : D s) : extend ρ x (.zero) = x := rfl

@[simp] theorem extend_succ {S : Type} {D : S → Type} {Γ : List S} {s t : S}
    (ρ : Env D Γ) (x : D s) (i : Var t Γ) : extend ρ x (.succ i) = ρ i := rfl

theorem extend_ren {S : Type} {D : S → Type} {Γ Δ : List S} {s : S}
    (r : Ren Γ Δ) (ρ : Env D Δ) (x : D s) :
    (fun {t} (i : Var t (s :: Γ)) => extend ρ x (liftRen r i)) =
      @extend S D Γ s (fun {_} i => ρ (r i)) x := by
  funext t i
  cases i <;> rfl

end AxiomCore
