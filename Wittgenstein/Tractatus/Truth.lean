import Wittgenstein.Tractatus.PictureTheory

/- TLP 2.21–2.225. Hold the picture's content fixed and vary the world.
   Universal accuracy models one possible reading of a priori truth. -/
namespace Wittgenstein.Tractatus
variable {State : Type}

def HasContent (p : Picture State) : Prop := ∃ s b, p s = some b

theorem false_iff_disagreement (p : Picture State) (w : World State) :
    ¬ Accurate p w ↔ ∃ s b, p s = some b ∧ w s ≠ b := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro s b claim
    by_cases eq : w s = b
    · exact eq
    · exact False.elim (no ⟨s, b, claim, eq⟩)
  · rintro ⟨s, b, claim, diff⟩ accurate
    exact diff (accurate s b claim)

theorem contingent (p : Picture State) (content : HasContent p) :
    ∃ u v, Accurate p u ∧ ¬ Accurate p v := by
  obtain ⟨s, b, claim⟩ := content
  refine ⟨fill p false, fun _ => !b, fill_accurate p _, ?_⟩
  intro accurate
  have contra : (!b) = b := accurate s b claim
  cases b <;> cases contra

theorem no_picture_only_verdict (p : Picture State) (content : HasContent p) :
    ¬ ∃ test : Picture State → Prop, ∀ w, test p ↔ Accurate p w := by
  rintro ⟨test, h⟩
  obtain ⟨u, v, yes, no⟩ := contingent p content
  exact no ((h v).mp ((h u).mpr yes))

theorem universal_iff_blank (p : Picture State) :
    (∀ w, Accurate p w) ↔ ∀ s, p s = none := by
  constructor
  · intro all s
    cases h : p s with
    | none => rfl
    | some b =>
      obtain ⟨_, v, _, no⟩ := contingent p ⟨s, b, h⟩
      exact False.elim (no (all v))
  · intro blank w s b claim
    rw [blank s] at claim
    cases claim

theorem complete_contingent [Nonempty State] (p : Picture State) (h : Complete p) :
    ∃ u v, Accurate p u ∧ ¬ Accurate p v := by
  obtain ⟨s⟩ := ‹Nonempty State›
  cases hs : p s with
  | none => exact False.elim (h s hs)
  | some b => exact contingent p ⟨s, b, hs⟩

end Wittgenstein.Tractatus
