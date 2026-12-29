/- PI §293. Two speakers, each with a box. A trace records whether
   each speaker uses the word on each occasion. A verdict may initially
   depend on both boxes. We ask when the trace alone suffices. -/
namespace Wittgenstein.Beetle

abbrev Practice := Bool → Nat → Bool
abbrev Box := Option Nat
abbrev Verdict := Practice → Box → Box → Prop

def Stable (v : Verdict) : Prop :=
  (∀ p a b x, v p a b ↔ v p x b) ∧
  (∀ p a b y, v p a b ↔ v p a y)

theorem erase_boxes {v : Verdict} (h : Stable v) (p : Practice) (a b : Box) :
    v p a b ↔ v p none none :=
  (h.1 p a b none).trans (h.2 p none b none)

theorem public_iff (v : Verdict) :
    (∃ rule : Practice → Prop, ∀ p a b, v p a b ↔ rule p) ↔ Stable v := by
  constructor
  · rintro ⟨rule, h⟩
    exact ⟨fun p a b x => (h p a b).trans (h p x b).symm,
           fun p a b y => (h p a b).trans (h p a y).symm⟩
  · exact fun h => ⟨fun p => v p none none, erase_boxes h⟩

-- Even complete agreement in use permits unequal contents.
theorem no_equality_test :
    ¬ ∃ rule : Practice → Prop, ∀ p a b, (a = (b : Box)) ↔ rule p := by
  intro test
  have h := (public_iff (fun _ a b => a = b)).mp test
  have impossible := (erase_boxes h (fun _ _ => true) (some 0) none).mpr rfl
  cases impossible

-- A speaker can signal occupancy without letting anyone inspect the box.
def report (a b : Box) : Practice :=
  fun speaker _ => if speaker then b.isSome else a.isSome

theorem report_reveals (a b : Box) :
    report a b false 0 = true ↔ a ≠ none := by
  cases a <;> simp [report]

-- Occupancy is weaker than identity even under the reporting convention.
theorem same_report :
    report (some 0) (some 0) = report (some 1) (some 0) ∧
      (some 0 : Box) ≠ some 1 := by
  exact ⟨rfl, by decide⟩

end Wittgenstein.Beetle
