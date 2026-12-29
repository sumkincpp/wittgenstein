import Wittgenstein.Tractatus.World

/- TLP 2.1. A minimal model of depicted content. Each state has
   at most one assigned value. Silence differs from denial. -/
namespace Wittgenstein.Tractatus
variable {State : Type}

abbrev Picture (State : Type) := State → Option Bool
def Accurate (p : Picture State) (w : World State) : Prop :=
  ∀ s b, p s = some b → w s = b
def Complete (p : Picture State) : Prop := ∀ s, p s ≠ none
def fill (p : Picture State) (fallback : Bool) : World State :=
  fun s => (p s).getD fallback

theorem fill_accurate (p : Picture State) (b : Bool) : Accurate p (fill p b) := by
  intro s value h
  simp [fill, h]

theorem omission (p : Picture State) (s : State) (h : p s = none) :
    ∃ u v, Accurate p u ∧ Accurate p v ∧ ¬ Fact u s ∧ Fact v s := by
  exact ⟨fill p false, fill p true, fill_accurate p _, fill_accurate p _,
    by simp [Fact, fill, h], by simp [Fact, fill, h]⟩

theorem unique_iff_complete (p : Picture State) :
    (∀ u v, Accurate p u → Accurate p v → u = v) ↔ Complete p := by
  constructor
  · intro unique s missing
    obtain ⟨u, v, hu, hv, no, yes⟩ := omission p s missing
    exact no ((unique u v hu hv).symm ▸ yes)
  · intro total u v hu hv
    funext s
    cases h : p s with
    | none => exact False.elim (total s h)
    | some b => exact (hu s b h).trans (hv s b h).symm

end Wittgenstein.Tractatus
