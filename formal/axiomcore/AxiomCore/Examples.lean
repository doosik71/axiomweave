import AxiomCore.Soundness
import AxiomCore.Normalization

set_option autoImplicit false

namespace AxiomCore.Examples
open AxiomCore FirstOrder

theorem implication_identity {S : Type} {sig : Signature S} {Ax : Axioms sig}
    {Γ : List S} (A : Formula sig Γ) : Derives Ax [] (.imp A A) :=
  .impI (.hyp (by simp))

theorem equality_reflexivity {S : Type} {sig : Signature S} {Ax : Axioms sig}
    {Γ : List S} {s : S} (t : Term sig Γ s) : Derives Ax [] (.eq t t) := .eqI t

theorem equality_symmetry {S : Type} {sig : Signature S} {Ax : Axioms sig}
    {Γ : List S} {s : S} (t u : Term sig Γ s) :
    Derives Ax [] (.imp (.eq t u) (.eq u t)) := by
  apply Derives.impI
  have h : Derives Ax [Formula.eq t u] (.eq t u) := .hyp (by simp)
  have r : Derives Ax [Formula.eq t u] (.eq t t) := .eqI t
  simpa [Formula.inst, Formula.subst, Formula.single, Term.subst] using
    (Derives.eqE (.eq (.var .zero) (Term.rename (fun {_} i => .succ i) t)) h
      (by simpa [Formula.inst, Formula.subst, Formula.single, Term.subst] using r))

def emptySignature : Signature Unit where
  fn := fun _ _ => Empty
  pred := fun _ => Empty
  schema := fun _ => String

def emptyModel : Model emptySignature where
  domain := fun _ => Empty
  fn := fun {_ _} f => nomatch f
  pred := fun {_} p => nomatch p

def noAxioms : Axioms emptySignature := fun _ => False
def emptyValuation : Valuation emptyModel := fun {_} _ _ => False

theorem emptyModel_models : Models emptyModel noAxioms := by
  intro A h; exact h.elim

theorem no_false_proof : ¬ Derives noAxioms (Γ := []) [] .falsity := by
  intro d
  exact closed_soundness d emptyModel emptyModel_models emptyValuation

/-- No inhabitant is silently chosen for an empty sort. -/
theorem empty_sort_no_witness :
    ¬ Derives noAxioms (Γ := []) [] (.ex () (.imp .falsity .falsity)) := by
  intro d
  obtain ⟨x, _⟩ := closed_soundness d emptyModel emptyModel_models emptyValuation
  exact nomatch x

theorem empty_all_not_exists :
    ¬ Derives noAxioms (Γ := []) []
      (.imp (.all () (.imp .falsity .falsity)) (.ex () (.imp .falsity .falsity))) := by
  intro d
  have h := closed_soundness d emptyModel emptyModel_models emptyValuation
  obtain ⟨x, _⟩ := h (by intro x; exact nomatch x)
  exact nomatch x

/-- Ill-scoped variables and a witness leaking out of its binder fail to typecheck. -/
example : True := by
  fail_if_success have bad : Var () [] := .zero
  fail_if_success have bad : Term emptySignature [] () := .var .zero
  trivial

namespace HigherOrder
open Hereditary

abbrev atom := Ty.base 0
abbrev Constants (_ : Ty) := Empty

def identity {Γ : List Ty} : Nf Constants Γ (.arr atom atom) := .lam (.ne (.var .zero))

def body : Nf Constants [.arr atom atom, atom] atom :=
  .ne (.app (.var .zero) (.ne (.var (.succ .zero))))

example : eraseN (hsub .here identity body) = Raw.var (Var.zero : Var atom [atom]) := by
  simp only [identity, body]
  repeat' (rw [hsub]; simp only [stepN, stepE, Drop.locate, Result.normal, eraseN, eraseE])
  try rfl

/-- The free replacement remains index one beneath the new lambda, never captured. -/
def beneathBinder : Nf Constants [atom, atom] (.arr atom atom) :=
  .lam (.ne (.var (.succ .zero)))

example : eraseN (hsub .here (.ne (.var .zero)) beneathBinder) =
    Raw.lam (Raw.var (Var.succ .zero : Var atom [atom, atom])) := by
  simp only [beneathBinder]
  repeat' (rw [hsub]; simp only [stepN, stepE, Drop.locate, Result.normal, renameN, renameE, eraseN, eraseE])
  try rfl

def twice {Γ : List Ty} : Nf Constants Γ (.arr (.arr atom atom) (.arr atom atom)) :=
  .lam (.lam (.ne (.app (.var (.succ .zero))
    (.ne (.app (.var (.succ .zero)) (.ne (.var .zero)))))))

def higherBody : Nf Constants [.arr (.arr atom atom) (.arr atom atom), atom] atom :=
  .ne (.app (.app (.var .zero) identity) (.ne (.var (.succ .zero))))

/-- Substitution at a function type exposes further function-typed β-redexes. -/
example : eraseN (hsub .here twice higherBody) = Raw.var (Var.zero : Var atom [atom]) := by
  simp only [twice, higherBody, identity]
  repeat' (rw [hsub]; simp only [stepN, stepE, Drop.locate, Result.normal, renameN, renameE, liftRen])
  simp only [hsub_zero, eraseN, eraseE]

def replacements : NSub Constants [.arr atom atom, atom] [atom]
  | _, .zero => identity
  | _, .succ .zero => .ne (.var .zero)

example : eraseN (simultaneousN replacements body) = Raw.var (Var.zero : Var atom [atom]) := by
  simp only [simultaneousN, simultaneousE, replacements, body, identity, applyN]
  repeat' (rw [hsub]; simp only [stepN, stepE, Drop.locate, Result.normal, eraseN, eraseE])
  try rfl

/-- Neutral functions stay neutral: there is no implicit η-expansion. -/
example : eraseN (simultaneousN (fun {_} i => .ne (.var i))
    (.ne (.var .zero) : Nf Constants [.arr atom atom] (.arr atom atom))) = Raw.var .zero := by
  rfl

end HigherOrder
end AxiomCore.Examples
