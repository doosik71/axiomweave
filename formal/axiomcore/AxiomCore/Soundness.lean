import AxiomCore.Instantiation

set_option autoImplicit false

namespace AxiomCore.FirstOrder
open AxiomCore

abbrev Axioms {S : Type} (sig : Signature S) := Formula sig [] → Prop

inductive Derives {S : Type} {sig : Signature S} (Ax : Axioms sig) :
    {Γ : List S} → List (Formula sig Γ) → Formula sig Γ → Prop
  | hyp {Γ H A} : A ∈ H → @Derives S sig Ax Γ H A
  | andI {Γ H A B} : @Derives S sig Ax Γ H A → Derives Ax H B → Derives Ax H (.conj A B)
  | andE₁ {Γ H A B} : @Derives S sig Ax Γ H (.conj A B) → Derives Ax H A
  | andE₂ {Γ H A B} : @Derives S sig Ax Γ H (.conj A B) → Derives Ax H B
  | orI₁ {Γ H A B} : @Derives S sig Ax Γ H A → Derives Ax H (.disj A B)
  | orI₂ {Γ H A B} : @Derives S sig Ax Γ H B → Derives Ax H (.disj A B)
  | orE {Γ H A B C} : @Derives S sig Ax Γ H (.disj A B) → Derives Ax (A :: H) C →
      Derives Ax (B :: H) C → Derives Ax H C
  | impI {Γ H A B} : @Derives S sig Ax Γ (A :: H) B → Derives Ax H (.imp A B)
  | impE {Γ H A B} : @Derives S sig Ax Γ H (.imp A B) → Derives Ax H A → Derives Ax H B
  | falseE {Γ H A} : @Derives S sig Ax Γ H .falsity → Derives Ax H A
  | allI {Γ H s A} : @Derives S sig Ax (s :: Γ) (H.map Formula.weaken) A →
      Derives Ax H (.all s A)
  | allE {Γ H s A} (t : Term sig Γ s) : Derives Ax H (.all s A) →
      Derives Ax H (A.inst t)
  | exI {Γ H s A} (t : Term sig Γ s) : Derives Ax H (A.inst t) →
      Derives Ax H (.ex s A)
  | exE {Γ H s A C} : @Derives S sig Ax Γ H (.ex s A) →
      Derives Ax (A :: H.map Formula.weaken) C.weaken → Derives Ax H C
  | eqI {Γ H s} (t : Term sig Γ s) : Derives Ax H (.eq t t)
  | eqE {Γ H s} (A : Formula sig (s :: Γ)) {t u : Term sig Γ s} :
      Derives Ax H (.eq t u) → Derives Ax H (A.inst t) → Derives Ax H (A.inst u)
  | ax {Γ H} {A : Formula sig []} : Ax A → (σ : SchemaSub sig Γ) → Derives Ax H (A.schemaInst σ)
  | thm {Γ H} {A : Formula sig []} : Derives Ax [] A → (σ : SchemaSub sig Γ) → Derives Ax H (A.schemaInst σ)

def Models {S : Type} {sig : Signature S} (M : Model sig) (Ax : Axioms sig) : Prop :=
  ∀ A, Ax A → ∀ v : Valuation M, Formula.eval M v emptyEnv A

def Holds {S : Type} {sig : Signature S} {Γ : List S} (M : Model sig)
    (v : Valuation M) (ρ : Env M.domain Γ) (H : List (Formula sig Γ)) : Prop :=
  ∀ A ∈ H, Formula.eval M v ρ A

theorem holds_cons {S : Type} {sig : Signature S} {Γ : List S} {M : Model sig}
    {v : Valuation M} {ρ : Env M.domain Γ} {H : List (Formula sig Γ)} {A : Formula sig Γ}
    (hA : Formula.eval M v ρ A) (hH : Holds M v ρ H) : Holds M v ρ (A :: H) := by
  intro B hB
  rcases List.mem_cons.mp hB with h | h
  · subst B; exact hA
  · exact hH B h

theorem holds_weaken {S : Type} {sig : Signature S} {Γ : List S} {M : Model sig}
    {v : Valuation M} {ρ : Env M.domain Γ} {H : List (Formula sig Γ)} {s : S}
    (h : Holds M v ρ H) (x : M.domain s) : Holds M v (extend ρ x) (H.map Formula.weaken) := by
  intro A hA
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
  exact (Formula.eval_weaken B M v ρ x).mpr (h B hB)

/-- Every L0–L2 rule preserves truth, relative to the explicitly supplied axioms. -/
theorem soundness {S : Type} {sig : Signature S} {Ax : Axioms sig}
    {Γ : List S} {H : List (Formula sig Γ)} {A : Formula sig Γ}
    (d : Derives Ax H A) (M : Model sig) (hM : Models M Ax) :
    ∀ (v : Valuation M) (ρ : Env M.domain Γ), Holds M v ρ H → Formula.eval M v ρ A := by
  induction d with
  | hyp h => intro v ρ hH; exact hH _ h
  | andI da db ia ib => intro v ρ h; exact ⟨ia v ρ h, ib v ρ h⟩
  | andE₁ d ih => intro v ρ h; exact (ih v ρ h).1
  | andE₂ d ih => intro v ρ h; exact (ih v ρ h).2
  | orI₁ d ih => intro v ρ h; exact Or.inl (ih v ρ h)
  | orI₂ d ih => intro v ρ h; exact Or.inr (ih v ρ h)
  | orE d da db i ia ib =>
      intro v ρ h
      rcases i v ρ h with a | b
      · exact ia v ρ (holds_cons a h)
      · exact ib v ρ (holds_cons b h)
  | impI d ih => intro v ρ h a; exact ih v ρ (holds_cons a h)
  | impE df da i ia => intro v ρ h; exact i v ρ h (ia v ρ h)
  | falseE d ih => intro v ρ h; exact False.elim (ih v ρ h)
  | allI d ih => intro v ρ h x; exact ih v (extend ρ x) (holds_weaken h x)
  | allE t d ih => intro v ρ h; exact (Formula.eval_inst _ t M v ρ).mpr (ih v ρ h (Term.eval M ρ t))
  | exI t d ih => intro v ρ h; exact ⟨Term.eval M ρ t, (Formula.eval_inst _ t M v ρ).mp (ih v ρ h)⟩
  | exE d db i ib =>
      intro v ρ h
      obtain ⟨x, hx⟩ := i v ρ h
      exact (Formula.eval_weaken _ M v ρ x).mp (ib v (extend ρ x) (holds_cons hx (holds_weaken h x)))
  | eqI t => intro v ρ h; rfl
  | eqE B de da ie ia =>
      intro v ρ h
      apply (Formula.eval_inst B _ M v ρ).mpr
      have he := ie v ρ h
      have ha := (Formula.eval_inst B _ M v ρ).mp (ia v ρ h)
      exact he ▸ ha
  | ax hA σ =>
      intro v ρ h
      exact (Formula.eval_schemaInst _ σ M v emptyEnv ρ).mpr (hM _ hA _)
  | thm d σ ih =>
      intro v ρ h
      apply (Formula.eval_schemaInst _ σ M v emptyEnv ρ).mpr
      exact ih _ emptyEnv (by intro B hB; cases hB)

theorem closed_soundness {S : Type} {sig : Signature S} {Ax : Axioms sig}
    {A : Formula sig []} (d : Derives Ax [] A) (M : Model sig) (hM : Models M Ax)
    (v : Valuation M) : Formula.eval M v emptyEnv A :=
  soundness d M hM v _ (by intro B hB; cases hB)

end AxiomCore.FirstOrder
