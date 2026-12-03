import AxiomCore.Variables

set_option autoImplicit false

namespace AxiomCore.FirstOrder
open AxiomCore

structure Signature (S : Type) where
  fn : List S → S → Type
  pred : List S → Type
  schema : List S → Type

inductive Term {S : Type} (sig : Signature S) (Γ : List S) : S → Type
  | var {s} : Var s Γ → Term sig Γ s
  | app {ss s} : sig.fn ss s → (∀ {t}, Var t ss → Term sig Γ t) → Term sig Γ s

abbrev Sub {S : Type} (sig : Signature S) (Γ Δ : List S) :=
  ∀ {s}, Var s Γ → Term sig Δ s

structure Model {S : Type} (sig : Signature S) where
  domain : S → Type
  fn : ∀ {ss s}, sig.fn ss s → Env domain ss → domain s
  pred : ∀ {ss}, sig.pred ss → Env domain ss → Prop

abbrev Valuation {S : Type} {sig : Signature S} (M : Model sig) :=
  ∀ {ss}, sig.schema ss → Env M.domain ss → Prop

namespace Term
variable {S : Type} {sig : Signature S} {Γ Δ Ξ : List S} {s : S}

def rename {s : S} (r : Ren Γ Δ) : Term sig Γ s → Term sig Δ s
  | .var i => .var (r i)
  | .app f ts => .app f (fun {_} i => rename r (ts i))

def subst {s : S} (σ : Sub sig Γ Δ) : Term sig Γ s → Term sig Δ s
  | .var i => σ i
  | .app f ts => .app f (fun {_} i => subst σ (ts i))

def lift {s : S} (σ : Sub sig Γ Δ) : Sub sig (s :: Γ) (s :: Δ)
  | _, .zero => .var .zero
  | _, .succ i => rename (fun {_} j => .succ j) (σ i)

def eval {s : S} (M : Model sig) (ρ : Env M.domain Γ) : Term sig Γ s → M.domain s
  | .var i => ρ i
  | .app f ts => M.fn f (fun {_} i => eval M ρ (ts i))

theorem rename_id (t : Term sig Γ s) : rename (fun {_} i => i) t = t := by
  induction t with
  | var i => rfl
  | app f ts ih => simp only [rename]; congr 1; funext s i; exact ih i

theorem rename_comp (t : Term sig Γ s) (r : Ren Γ Δ) (q : Ren Δ Ξ) :
    rename q (rename r t) = rename (fun {_} i => q (r i)) t := by
  induction t with
  | var i => rfl
  | app f ts ih => simp only [rename]; congr 1; funext s i; exact ih i

@[simp] theorem eval_rename (t : Term sig Γ s) (r : Ren Γ Δ)
    (M : Model sig) (ρ : Env M.domain Δ) :
    eval M ρ (rename r t) = eval M (fun {_} i => ρ (r i)) t := by
  induction t with
  | var i => rfl
  | app f ts ih => simp only [rename, eval]; congr 1; funext s i; exact ih i

@[simp] theorem eval_subst (t : Term sig Γ s) (σ : Sub sig Γ Δ)
    (M : Model sig) (ρ : Env M.domain Δ) :
    eval M ρ (subst σ t) = eval M (fun {_} i => eval M ρ (σ i)) t := by
  induction t with
  | var i => rfl
  | app f ts ih => simp only [subst, eval]; congr 1; funext s i; exact ih i

theorem eval_lift {t : S} (σ : Sub sig Γ Δ) (M : Model sig)
    (ρ : Env M.domain Δ) (x : M.domain t) :
    (fun {s} (i : Var s (t :: Γ)) => eval M (extend ρ x) (lift σ i)) =
      @extend S M.domain Γ t (fun {_} i => eval M ρ (σ i)) x := by
  funext s i
  cases i with
  | zero => rfl
  | succ i => simp only [lift, eval_rename]; rfl

end Term

inductive Formula {S : Type} (sig : Signature S) : List S → Type
  | falsity {Γ} : Formula sig Γ
  | pred {Γ ss} : sig.pred ss → (∀ {s}, Var s ss → Term sig Γ s) → Formula sig Γ
  | schema {Γ ss} : sig.schema ss → (∀ {s}, Var s ss → Term sig Γ s) → Formula sig Γ
  | conj {Γ} : Formula sig Γ → Formula sig Γ → Formula sig Γ
  | disj {Γ} : Formula sig Γ → Formula sig Γ → Formula sig Γ
  | imp {Γ} : Formula sig Γ → Formula sig Γ → Formula sig Γ
  | all {Γ} (s : S) : Formula sig (s :: Γ) → Formula sig Γ
  | ex {Γ} (s : S) : Formula sig (s :: Γ) → Formula sig Γ
  | eq {Γ s} : Term sig Γ s → Term sig Γ s → Formula sig Γ

namespace Formula
variable {S : Type} {sig : Signature S} {Γ Δ : List S}

def rename {Γ Δ : List S} (r : Ren Γ Δ) : Formula sig Γ → Formula sig Δ
  | .falsity => .falsity
  | .pred p ts => .pred p (fun {_} i => Term.rename r (ts i))
  | .schema p ts => .schema p (fun {_} i => Term.rename r (ts i))
  | .conj A B => .conj (rename r A) (rename r B)
  | .disj A B => .disj (rename r A) (rename r B)
  | .imp A B => .imp (rename r A) (rename r B)
  | .all s A => .all s (rename (liftRen r) A)
  | .ex s A => .ex s (rename (liftRen r) A)
  | .eq t u => .eq (Term.rename r t) (Term.rename r u)

def subst {Γ Δ : List S} (σ : Sub sig Γ Δ) : Formula sig Γ → Formula sig Δ
  | .falsity => .falsity
  | .pred p ts => .pred p (fun {_} i => Term.subst σ (ts i))
  | .schema p ts => .schema p (fun {_} i => Term.subst σ (ts i))
  | .conj A B => .conj (subst σ A) (subst σ B)
  | .disj A B => .disj (subst σ A) (subst σ B)
  | .imp A B => .imp (subst σ A) (subst σ B)
  | .all s A => .all s (subst (Term.lift σ) A)
  | .ex s A => .ex s (subst (Term.lift σ) A)
  | .eq t u => .eq (Term.subst σ t) (Term.subst σ u)

def eval {Γ : List S} (M : Model sig) (v : Valuation M) (ρ : Env M.domain Γ) : Formula sig Γ → Prop
  | .falsity => False
  | .pred p ts => M.pred p (fun {_} i => Term.eval M ρ (ts i))
  | .schema p ts => v p (fun {_} i => Term.eval M ρ (ts i))
  | .conj A B => eval M v ρ A ∧ eval M v ρ B
  | .disj A B => eval M v ρ A ∨ eval M v ρ B
  | .imp A B => eval M v ρ A → eval M v ρ B
  | .all s A => ∀ x : M.domain s, eval M v (extend ρ x) A
  | .ex s A => ∃ x : M.domain s, eval M v (extend ρ x) A
  | .eq t u => Term.eval M ρ t = Term.eval M ρ u

@[simp] theorem eval_rename (A : Formula sig Γ) (r : Ren Γ Δ)
    (M : Model sig) (v : Valuation M) (ρ : Env M.domain Δ) :
    eval M v ρ (rename r A) ↔ eval M v (fun {_} i => ρ (r i)) A := by
  induction A generalizing Δ with
  | falsity => rfl
  | pred p ts => simp [rename, eval]
  | schema p ts => simp [rename, eval]
  | conj A B ihA ihB => simp only [rename, eval, ihA, ihB]
  | disj A B ihA ihB => simp only [rename, eval, ihA, ihB]
  | imp A B ihA ihB => simp only [rename, eval, ihA, ihB]
  | all s A ih => simp only [rename, eval, ih, extend_ren]
  | ex s A ih => simp only [rename, eval, ih, extend_ren]
  | eq t u => simp [rename, eval]

@[simp] theorem eval_subst (A : Formula sig Γ) (σ : Sub sig Γ Δ)
    (M : Model sig) (v : Valuation M) (ρ : Env M.domain Δ) :
    eval M v ρ (subst σ A) ↔ eval M v (fun {_} i => Term.eval M ρ (σ i)) A := by
  induction A generalizing Δ with
  | falsity => rfl
  | pred p ts => simp [subst, eval]
  | schema p ts => simp [subst, eval]
  | conj A B ihA ihB => simp only [subst, eval, ihA, ihB]
  | disj A B ihA ihB => simp only [subst, eval, ihA, ihB]
  | imp A B ihA ihB => simp only [subst, eval, ihA, ihB]
  | all s A ih => simp only [subst, eval, ih, Term.eval_lift]
  | ex s A ih => simp only [subst, eval, ih, Term.eval_lift]
  | eq t u => simp [subst, eval]

def weaken {s : S} (A : Formula sig Γ) : Formula sig (s :: Γ) :=
  rename (fun {_} i => .succ i) A

def single {s : S} (t : Term sig Γ s) : Sub sig (s :: Γ) Γ
  | _, .zero => t
  | _, .succ i => .var i

@[simp] theorem subst_weaken_term {s t : S} (u : Term sig Γ s) (v : Term sig Γ t) :
    Term.subst (single u) (Term.rename (fun {_} i => .succ i) v) = v := by
  induction v with
  | var i => rfl
  | app f ts ih =>
      simp only [Term.rename, Term.subst]
      congr 1; funext s i; exact ih i

def inst {s : S} (A : Formula sig (s :: Γ)) (t : Term sig Γ s) : Formula sig Γ :=
  subst (single t) A

@[simp] theorem eval_weaken {s : S} (A : Formula sig Γ) (M : Model sig)
    (v : Valuation M) (ρ : Env M.domain Γ) (x : M.domain s) :
    eval M v (extend ρ x) (weaken A) ↔ eval M v ρ A := by
  simp only [weaken, eval_rename]; rfl

@[simp] theorem eval_inst {s : S} (A : Formula sig (s :: Γ)) (t : Term sig Γ s)
    (M : Model sig) (v : Valuation M) (ρ : Env M.domain Γ) :
    eval M v ρ (inst A t) ↔ eval M v (extend ρ (Term.eval M ρ t)) A := by
  rw [inst, eval_subst]
  have h : (fun {s} (i : Var s (_ :: Γ)) => Term.eval M ρ (single t i)) = @extend S M.domain Γ _ ρ (Term.eval M ρ t) := by
    funext s i; cases i <;> rfl
  rw [h]

end Formula
end AxiomCore.FirstOrder
