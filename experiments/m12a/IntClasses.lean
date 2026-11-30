/-
  M12a experiment 6 (roadmap): how the planned type definitions translate to Lean 4,
  and which Lean axioms each translation uses. Lean 4 core only.

  Run: lean experiments/m12a/IntClasses.lean
-/
set_option autoImplicit false

namespace M12a

/-- `C` is the class of `(x, y)` under `(x, y) ~ (u, v) ↔ x + v = u + y`. -/
def Rep (C : Nat → Nat → Prop) (x y : Nat) : Prop := ∀ u v, C u v ↔ x + v = u + y

def IsInt (C : Nat → Nat → Prop) : Prop := ∃ x y, Rep C x y

/-- The class sum with an existential instead of chosen representatives. -/
def sumC (A B : Nat → Nat → Prop) : Nat → Nat → Prop :=
  fun u v => ∃ a b c d, A a b ∧ B c d ∧ (a + c) + v = u + (b + d)

theorem sum_rep (A B : Nat → Nat → Prop) (x1 y1 x2 y2 : Nat)
    (h1 : Rep A x1 y1) (h2 : Rep B x2 y2) : Rep (sumC A B) (x1 + x2) (y1 + y2) := by
  intro u v
  constructor
  · intro h
    obtain ⟨a, b, c, d, ha, hb, e3⟩ := h
    have e1 := (h1 a b).1 ha
    have e2 := (h2 c d).1 hb
    omega
  · intro h
    exact ⟨x1, y1, x2, y2, (h1 x1 y1).2 rfl, (h2 x2 y2).2 rfl, h⟩

theorem sum_isInt (A B : Nat → Nat → Prop) (hA : IsInt A) (hB : IsInt B) :
    IsInt (sumC A B) := by
  obtain ⟨x1, y1, h1⟩ := hA
  obtain ⟨x2, y2, h2⟩ := hB
  exact ⟨x1 + x2, y1 + y2, sum_rep A B x1 y1 x2 y2 h1 h2⟩

/-! ### (a) typedef with rep only: `Subtype`, operations by the lifting law T4 -/

def IntT : Type := { C : Nat → Nat → Prop // IsInt C }

/-- T4 (logic-spec §19.4): a function whose values satisfy the predicate factors through
the subtype. In Lean this is `Subtype.mk`, so no choice principle is involved. -/
def IntT.add (a b : IntT) : IntT := ⟨sumC a.1 b.1, sum_isInt a.1 b.1 a.2 b.2⟩

/-- T2: `rep` is injective. -/
theorem IntT.rep_inj (a b : IntT) (h : a.1 = b.1) : a = b := Subtype.ext h

/-! ### (b) the same operation by unique choice, for comparison -/

theorem add_unique (a b : IntT) : ∃ t : IntT, t.1 = sumC a.1 b.1 :=
  ⟨IntT.add a b, rfl⟩

noncomputable def IntT.addByChoice (a b : IntT) : IntT := Classical.choose (add_unique a b)

/-! ### (c) a specified constant as a parameter (logic-spec §19.6 export pattern) -/

theorem zero_exists : ∃ z : IntT, Rep z.1 0 0 :=
  ⟨⟨fun u v => 0 + v = u + 0, ⟨0, 0, fun _ _ => Iff.rfl⟩⟩, fun _ _ => Iff.rfl⟩

/-- A theorem about a constant introduced by specification is exported with the constant
and its law as parameters, which is the ∃-elimination argument of its conservativity. -/
theorem zero_add_rep (zero : IntT) (hzero : Rep zero.1 0 0) (a : IntT) (x y : Nat)
    (ha : Rep a.1 x y) : Rep (IntT.add zero a).1 x y := by
  have h := sum_rep zero.1 a.1 0 0 x y hzero ha
  show Rep (sumC zero.1 a.1) x y
  simpa only [Nat.zero_add] using h

/-! ### (d) the quotient translation -/

def intSetoid : Setoid (Nat × Nat) where
  r p q := p.1 + q.2 = q.1 + p.2
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun {p q r} h1 h2 => by
    show p.1 + r.2 = r.1 + p.2
    omega⟩

def IntQ : Type := Quotient intSetoid

def IntQ.add : IntQ → IntQ → IntQ :=
  Quotient.lift₂ (fun p q => Quotient.mk intSetoid (p.1 + q.1, p.2 + q.2)) (by
    intro p1 q1 p2 q2 h1 h2
    apply Quotient.sound
    show (p1.1 + q1.1) + (p2.2 + q2.2) = (p2.1 + q2.1) + (p1.2 + q1.2)
    have e1 : p1.1 + p2.2 = p2.1 + p1.2 := h1
    have e2 : q1.1 + q2.2 = q2.1 + q1.2 := h2
    omega)

end M12a

#print axioms M12a.sum_rep
#print axioms M12a.sum_isInt
#print axioms M12a.IntT.add
#print axioms M12a.IntT.rep_inj
#print axioms M12a.IntT.addByChoice
#print axioms M12a.zero_add_rep
#print axioms M12a.IntQ.add
