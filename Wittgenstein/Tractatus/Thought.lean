import Wittgenstein.Tractatus.Truth

/- TLP 3–3.03. A candidate description may assert both values.
   A modeled thought must express its claims exactly in one nonblank
   picture. This is a representational assumption about the model. -/
namespace Wittgenstein.Tractatus
variable {State : Type}

abbrev Claims (State : Type) := State → Bool → Prop
def Possible (c : Claims State) : Prop :=
  ∃ w : World State, ∀ s b, c s b → w s = b
def Thinkable (c : Claims State) : Prop :=
  ∃ p : Picture State, HasContent p ∧ ∀ s b, c s b ↔ p s = some b

theorem thought_possible (c : Claims State) (h : Thinkable c) : Possible c := by
  obtain ⟨p, _, expresses⟩ := h
  exact ⟨fill p false, fun s b claim =>
    fill_accurate p false s b ((expresses s b).mp claim)⟩

theorem contradiction_excluded (c : Claims State) (s : State)
    (yes : c s true) (no : c s false) : ¬ Thinkable c := by
  intro h
  obtain ⟨w, hw⟩ := thought_possible c h
  cases (hw s true yes).symm.trans (hw s false no)

-- Conversely, retain exactly the states mentioned by the claims.
theorem thinkable_iff (c : Claims State) :
    Thinkable c ↔ (∃ s b, c s b) ∧ Possible c := by
  constructor
  · intro h
    refine ⟨?_, thought_possible c h⟩
    obtain ⟨p, ⟨s, b, hb⟩, expresses⟩ := h
    exact ⟨s, b, (expresses s b).mpr hb⟩
  · letI := Classical.propDecidable
    rintro ⟨⟨s, b, claimed⟩, w, hw⟩
    let p : Picture State := fun t => if ∃ v, c t v then some (w t) else none
    have eq : ∀ t v, c t v ↔ p t = some v := by
      intro t v
      constructor
      · intro h
        exact (if_pos (show ∃ x, c t x from ⟨v, h⟩)).trans (congrArg some (hw t v h))
      · intro h
        dsimp only [p] at h
        split at h
        · rename_i hex
          obtain ⟨x, hx⟩ := hex
          exact ((hw t x hx).symm.trans (Option.some.inj h)) ▸ hx
        · cases h
    exact ⟨p, ⟨s, b, (eq s b).mp claimed⟩, eq⟩

-- TLP 3.01. Every single-state description is available.
theorem true_thoughts_determine (u v : World State)
    (agree : ∀ c : Claims State, Thinkable c →
      (∀ s b, c s b → u s = b) → ∀ s b, c s b → v s = b) : u = v := by
  funext x
  let c : Claims State := fun s b => s = x ∧ b = u x
  have fits : ∀ s b, c s b → u s = b := by
    rintro s b ⟨rfl, rfl⟩
    rfl
  have atom : c x (u x) := ⟨rfl, rfl⟩
  have t := (thinkable_iff c).mpr ⟨⟨x, u x, atom⟩, u, fits⟩
  exact (agree c t fits x (u x) atom).symm

end Wittgenstein.Tractatus
