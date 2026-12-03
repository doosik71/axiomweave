import AxiomCore.FirstOrder

set_option autoImplicit false

namespace AxiomCore
namespace Var
variable {S : Type} {s : S} {Γ : List S}

def left {ss : List S} (i : Var s ss) : Var s (ss ++ Γ) :=
  match i with
  | .zero => .zero
  | .succ j => .succ (left j)

def right (ss : List S) (i : Var s Γ) : Var s (ss ++ Γ) :=
  match ss with
  | [] => i
  | _ :: rest => .succ (right rest i)

def split (ss : List S) (i : Var s (ss ++ Γ)) : Sum (Var s ss) (Var s Γ) :=
  match ss, i with
  | [], i => .inr i
  | _ :: _, .zero => .inl .zero
  | _ :: rest, .succ j =>
    match split rest j with
    | .inl k => .inl (.succ k)
    | .inr k => .inr k

@[simp] theorem split_left {ss : List S} (i : Var s ss) :
    split ss (left (Γ := Γ) i) = .inl i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [left, split, ih]

@[simp] theorem split_right (ss : List S) (i : Var s Γ) :
    split ss (right ss i) = .inr i := by
  induction ss with
  | nil => rfl
  | cons t ss ih => simp [right, split, ih]

end Var

def join {S : Type} {D : S → Type} {ss Γ : List S}
    (args : Env D ss) (ρ : Env D Γ) : Env D (ss ++ Γ) :=
  fun {_} i => match Var.split ss i with
    | .inl j => args j
    | .inr j => ρ j

@[simp] theorem join_left {S : Type} {D : S → Type} {ss Γ : List S} {s : S}
    (args : Env D ss) (ρ : Env D Γ) (i : Var s ss) : join args ρ (Var.left i) = args i := by
  simp [join]

@[simp] theorem join_right {S : Type} {D : S → Type} {ss Γ : List S} {s : S}
    (args : Env D ss) (ρ : Env D Γ) (i : Var s Γ) : join args ρ (Var.right ss i) = ρ i := by
  simp [join]

theorem join_extend {S : Type} {D : S → Type} {Δ Γ : List S} {s : S}
    (δ : Env D Δ) (ρ : Env D Γ) (x : D s) :
    @join S D (s :: Δ) Γ (extend δ x) ρ = @extend S D (Δ ++ Γ) s (join δ ρ) x := by
  funext t i
  cases i with
  | zero => rfl
  | succ i => cases h : Var.split Δ i <;> simp [join, Var.split, h]

namespace FirstOrder
abbrev SchemaSub {S : Type} (sig : Signature S) (Γ : List S) :=
  ∀ {ss}, sig.schema ss → Formula sig (ss ++ Γ)

namespace Formula
variable {S : Type} {sig : Signature S} {Γ Δ ss : List S}

def plug (ts : ∀ {s}, Var s ss → Term sig Δ s) : Sub sig (ss ++ Γ) (Δ ++ Γ) :=
  fun {_} i => match Var.split ss i with
    | .inl j => Term.rename (fun {_} k => Var.left k) (ts j)
    | .inr j => .var (Var.right Δ j)

def schemaInst (σ : SchemaSub sig Γ) {Δ : List S} : Formula sig Δ → Formula sig (Δ ++ Γ)
  | .falsity => .falsity
  | .pred p ts => .pred p (fun {_} i => Term.rename (fun {_} j => Var.left j) (ts i))
  | .schema p ts => subst (plug ts) (σ p)
  | .conj A B => .conj (schemaInst σ A) (schemaInst σ B)
  | .disj A B => .disj (schemaInst σ A) (schemaInst σ B)
  | .imp A B => .imp (schemaInst σ A) (schemaInst σ B)
  | .all s A => .all s (schemaInst σ A)
  | .ex s A => .ex s (schemaInst σ A)
  | .eq t u => .eq (Term.rename (fun {_} i => Var.left i) t)
      (Term.rename (fun {_} i => Var.left i) u)

def schemaVal (σ : SchemaSub sig Γ) (M : Model sig) (v : Valuation M)
    (ρ : Env M.domain Γ) : Valuation M :=
  fun {_} p args => eval M v (join args ρ) (σ p)

theorem eval_plug (ts : ∀ {s}, Var s ss → Term sig Δ s) (M : Model sig)
    (δ : Env M.domain Δ) (ρ : Env M.domain Γ) :
    (fun {s} (i : Var s (ss ++ Γ)) => Term.eval M (join δ ρ) (plug ts i)) =
      @join S M.domain ss Γ (fun {_} i => Term.eval M δ (ts i)) ρ := by
  funext s i
  unfold plug
  cases h : Var.split ss i with
  | inl j => simp [Term.eval_rename, join, h]
  | inr j => simp [Term.eval, join, h]

@[simp] theorem eval_schemaInst (A : Formula sig Δ) (σ : SchemaSub sig Γ)
    (M : Model sig) (v : Valuation M) (δ : Env M.domain Δ) (ρ : Env M.domain Γ) :
    eval M v (join δ ρ) (schemaInst σ A) ↔ eval M (schemaVal σ M v ρ) δ A := by
  induction A with
  | falsity => rfl
  | pred p ts => simp [schemaInst, eval, join]
  | schema p ts => simp only [schemaInst, eval_subst, eval_plug, eval, schemaVal]
  | conj A B ihA ihB => simp only [schemaInst, eval, ihA, ihB]
  | disj A B ihA ihB => simp only [schemaInst, eval, ihA, ihB]
  | imp A B ihA ihB => simp only [schemaInst, eval, ihA, ihB]
  | all s A ih => simp only [schemaInst, eval, ← join_extend, ih]
  | ex s A ih => simp only [schemaInst, eval, ← join_extend, ih]
  | eq t u => simp [schemaInst, eval, join]

end Formula
end FirstOrder
end AxiomCore
