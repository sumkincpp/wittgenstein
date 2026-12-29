import Wittgenstein.Investigations.PrivateLanguage

/- PI §265. A second impression computed from the first adds no
   discrimination. This premise need not hold for every act of recall. -/
namespace Wittgenstein.Memory
open Diary

abbrev Trace := Nat → Prop
def Error (d : EntryBook) := Mistake (sign d.writes) (sign d.record)

-- A check sees the diary and a second source. It must work in every
-- owner-only case. This is a logical criterion, with no computability claim.
def CanCheck {α : Type} (source : EntryBook → α) : Prop :=
  ∃ check : Trace → α → Prop, ∀ d, OwnerOnly d →
    (check d.writes (source d) ↔ Error d)

theorem no_replay {α : Type} (replay : Trace → α) :
    ¬ CanCheck (fun d => replay d.writes) := by
  rintro ⟨check, h⟩
  exact no_entries_only_test ⟨fun w => check w (replay w), h⟩

-- The second source may even give an entire sequence of recollections.
theorem repeated_recall (recall : Nat → Trace → Trace) :
    ¬ CanCheck (fun d n => recall n d.writes) :=
  no_replay (fun w n => recall n w)

theorem check_iff {α : Type} (source : EntryBook → α) :
    CanCheck source ↔
      ∀ a b, OwnerOnly a → OwnerOnly b → a.writes = b.writes →
        source a = source b → (Error a ↔ Error b) := by
  constructor
  · rintro ⟨check, h⟩ a b ha hb hw hs
    rw [← h a ha, ← h b hb, hw, hs]
  · intro stable
    refine ⟨fun w s => ∃ a, OwnerOnly a ∧ a.writes = w ∧ source a = s ∧ Error a, ?_⟩
    intro d hd
    constructor
    · rintro ⟨a, ha, hw, hs, err⟩
      exact (stable a d ha hd hw hs).mp err
    · exact fun err => ⟨d, hd, rfl, rfl, err⟩

-- It suffices to preserve the record on days actually marked S.
theorem faithful_on_marked (source : EntryBook → Trace)
    (faithful : ∀ d, OwnerOnly d → ∀ day, d.writes day →
      (source d day ↔ d.record day)) : CanCheck source := by
  refine ⟨fun w s => ∃ day, w day ∧ ¬ s day, ?_⟩
  intro d hd
  unfold Error
  rw [record_error_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, fun r => h ((faithful d hd i hi).mpr r)⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, fun s => h ((faithful d hd i hi).mp s)⟩

end Wittgenstein.Memory
