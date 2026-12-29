/- TLP 1–2. A state of affairs may obtain or fail to obtain.
   Taking every Boolean assignment as a world assumes independence. -/
namespace Wittgenstein.Tractatus
variable {State : Type}

abbrev World (State : Type) := State → Bool
def Fact (w : World State) (s : State) : Prop := w s = true

theorem same_facts_iff (u v : World State) :
    (∀ s, Fact u s ↔ Fact v s) ↔ u = v := by
  constructor
  · intro h
    funext s
    have hs := h s
    unfold Fact at hs
    cases a : u s <;> cases b : v s <;> simp_all
  · rintro rfl s
    exact Iff.rfl

theorem vary_one [DecidableEq State] (w : World State) (s : State) :
    ∃ v : World State, v s ≠ w s ∧ ∀ t, t ≠ s → v t = w t := by
  refine ⟨fun t => if t = s then !(w s) else w t, ?_, ?_⟩
  · cases h : w s <;> simp [h]
  · intro t ht
    simp [ht]

end Wittgenstein.Tractatus
