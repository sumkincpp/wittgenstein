import Wittgenstein.Tractatus.Context

/- TLP 3.31–3.318. A variable ranges over names. Repeated occurrences
   receive the same substitution. A pattern generates written arrows,
   and a key then interprets their endpoints. -/
namespace Wittgenstein.Tractatus
variable {Name Obj : Type}

inductive Slot (Name : Type) where
  | fixed : Name → Slot Name
  | variableName : Slot Name

open Slot

def replaceSlot (a : Name) : Slot Name → Name
  | fixed b => b
  | variableName => a

abbrev Pattern (Name : Type) := Slot Name × Slot Name

def instantiate (p : Pattern Name) (a : Name) : Name × Name :=
  project (replaceSlot a) p

def Generates (p : Pattern Name) (m : Name × Name) : Prop :=
  ∃ a, instantiate p a = m

theorem fixed_target_iff (b : Name) (m : Name × Name) :
    Generates (variableName, fixed b) m ↔ m.2 = b := by
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro h
    exact ⟨m.1, Prod.ext rfl h.symm⟩

theorem repeated_iff (m : Name × Name) :
    Generates (variableName, variableName) m ↔ m.1 = m.2 := by
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro h
    exact ⟨m.1, Prod.ext rfl h⟩

-- The two patterns have a common instance but different ranges.
theorem one_instance_ambiguous (a b : Name) (ne : a ≠ b) :
    Generates (variableName, fixed b) (b,b) ∧
    Generates (variableName, variableName) (b,b) ∧
    Generates (variableName, fixed b) (a,b) ∧
    ¬ Generates (variableName, variableName) (a,b) :=
  ⟨(fixed_target_iff _ _).mpr rfl, (repeated_iff _).mpr rfl,
   (fixed_target_iff _ _).mpr rfl, fun h => ne ((repeated_iff _).mp h)⟩

-- Substituting before interpretation agrees with interpreting the slots.
theorem substitution_commutes (key : Name → Obj) (p : Pattern Name) (a : Name) :
    project key (instantiate p a) = project (key ∘ replaceSlot a) p := rfl

theorem repeated_truth_iff (key : Name → Obj) (a b : Name) :
    (∀ w : World (Obj × Obj),
      Fact (readThrough w key) (instantiate (variableName, variableName) a) ↔
      Fact (readThrough w key) (instantiate (variableName, variableName) b)) ↔
      key a = key b := by
  rw [same_truth_conditions]
  constructor
  · exact fun h => congrArg Prod.fst h
  · intro eq
    change (key a, key a) = (key b, key b)
    rw [eq]

end Wittgenstein.Tractatus
