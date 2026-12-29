import Wittgenstein.Investigations.RuleFollowing

namespace Wittgenstein

/- §201. Take an interpretation to be any function fitting the record.
   The two witnesses below are different interpretations. There is no
   contradiction within either interpretation. -/
theorem interpretations_diverge (samples : List (Nat × Nat))
    (consistent : ∃ f, Fits samples f)
    (x : Nat) (fresh : ∀ p ∈ samples, p.1 ≠ x) (answer : Nat) :
    (∃ g, Fits samples g ∧ g x = answer) ∧
    (∃ h, Fits samples h ∧ h x ≠ answer) := by
  obtain ⟨f, hf⟩ := consistent
  obtain ⟨rules, hr⟩ := arbitrary_answer samples f hf x fresh
  refine ⟨⟨rules answer, hr answer⟩, rules (answer + 1), (hr _).1, ?_⟩
  rw [(hr (answer + 1)).2]
  exact Nat.succ_ne_self answer

end Wittgenstein
