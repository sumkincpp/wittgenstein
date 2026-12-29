import Wittgenstein.Investigations.Memory

/- PI §270. Read the diary's comparison record as a stipulated classification
   of occasions when the original sensation recurs. Pressure rises are
   measured separately. We impose no link between the two classifications. -/
namespace Wittgenstein.PracticalUse
open Diary Memory

-- Every S indicates a rise. A rise without S is allowed.
def Reliable (d : EntryBook) (rise : Trace) : Prop :=
  ∀ i, d.writes i → rise i

-- Even exact agreement with a varying pressure record leaves the verdict open.
theorem opposite_verdicts :
    ∃ a b : EntryBook, ∃ rise : Trace,
      OwnerOnly a ∧ OwnerOnly b ∧ a.writes = b.writes ∧
      (∀ i, a.writes i ↔ rise i) ∧ rise 1 ∧ ¬ rise 2 ∧
      Error a ∧ ¬ Error b := by
  obtain ⟨ha, hb, hw, err, ok⟩ := private_pair
  exact ⟨sample 0, sample 1, (sample 0).writes, ha, hb, hw,
    fun _ => Iff.rfl, Nat.le_refl _, by simp [sample], err, ok⟩

theorem no_pressure_test :
    ¬ ∃ test : Trace → Trace → Prop, ∀ d p, OwnerOnly d →
      Reliable d p → (test d.writes p ↔ Error d) := by
  rintro ⟨test, h⟩
  obtain ⟨a, b, p, ha, hb, hw, exactRise, _, _, err, ok⟩ := opposite_verdicts
  have ra : Reliable a p := fun i => (exactRise i).mp
  have rb : Reliable b p := by
    unfold Reliable
    rw [← hw]
    exact ra
  have v := (h a p ha ra).mpr err
  rw [hw] at v
  exact ok ((h b p hb rb).mp v)

-- For a reliable indicator, the missing premise need only cover marked days.
theorem recognition_iff (d : EntryBook) (p : Trace) (h : Reliable d p) :
    ¬ Error d ↔ ∀ i, d.writes i → p i → d.record i := by
  unfold Error
  rw [record_error_iff]
  constructor
  · intro ok i w _
    exact Classical.byContradiction fun absent => ok ⟨i, w, absent⟩
  · rintro link ⟨i, w, absent⟩
    exact absent (link i w (h i w))

theorem recognition_of_link (d : EntryBook) (p : Trace) (h : Reliable d p)
    (link : ∀ i, p i → d.record i) : ¬ Error d :=
  (recognition_iff d p h).mpr (fun i _ => link i)

end Wittgenstein.PracticalUse
