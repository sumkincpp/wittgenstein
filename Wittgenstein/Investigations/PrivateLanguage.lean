import Wittgenstein.Investigations.Correctness

namespace Wittgenstein.Diary

/- PI §258. Each day the diarist may write S. A separate record supplies
   a stipulated comparison, with no claim that it identifies a sensation.
   Reader 0 is the diarist. Privacy here concerns access to the record. -/
structure EntryBook where
  writes : Nat → Prop
  record : Nat → Prop
  canRead : Nat → Prop

def OwnerOnly (d : EntryBook) : Prop :=
  ∀ reader, d.canRead reader ↔ reader = 0

-- Use 0 as the code for the single sign S in the §202 model.
def sign (p : Nat → Prop) : Judgment := fun day code => code = 0 ∧ p day

theorem impression_alone (d : EntryBook) :
    ¬ Mistake (sign d.writes) (sign d.writes) :=
  self_approval _

theorem record_error_iff (d : EntryBook) :
    Mistake (sign d.writes) (sign d.record) ↔
      ∃ day, d.writes day ∧ ¬ d.record day := by
  constructor
  · rintro ⟨day, _, ⟨code, wrote⟩, h⟩
    exact ⟨day, wrote, fun r => h ⟨code, r⟩⟩
  · rintro ⟨day, wrote, absent⟩
    exact ⟨day, 0, ⟨rfl, wrote⟩, fun h => absent h.2⟩

-- The same entries and access rights can accompany opposite verdicts.
def sample (lastDay : Nat) : EntryBook where
  writes day := day ≤ 1
  record day := day ≤ lastDay
  canRead reader := reader = 0

theorem private_pair :
    OwnerOnly (sample 0) ∧ OwnerOnly (sample 1) ∧
    (sample 0).writes = (sample 1).writes ∧
    Mistake (sign (sample 0).writes) (sign (sample 0).record) ∧
    ¬ Mistake (sign (sample 1).writes) (sign (sample 1).record) := by
  refine ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, rfl, ?_, impression_alone (sample 1)⟩
  exact (record_error_iff _).2 ⟨1, Nat.le_refl _, by simp [sample]⟩

-- A verdict based only on what was written cannot detect every such error.
theorem no_entries_only_test :
    ¬ ∃ test : (Nat → Prop) → Prop, ∀ d : EntryBook, OwnerOnly d →
      (test d.writes ↔ Mistake (sign d.writes) (sign d.record)) := by
  rintro ⟨test, reliable⟩
  obtain ⟨a, b, same, err, ok⟩ := private_pair
  have verdict := (reliable _ a).2 err
  rw [same] at verdict
  exact ok ((reliable _ b).1 verdict)

end Wittgenstein.Diary
