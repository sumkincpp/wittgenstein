namespace Wittgenstein

/- §202. A judgment records which answers seem right to a learner.
   A standard specifies which answers count as right in the exercise.
   We model only one kind of error, endorsing an incorrect answer. -/
abbrev Judgment := Nat → Nat → Prop

def Mistake (seems correct : Judgment) : Prop :=
  ∃ x y, seems x y ∧ ¬ correct x y

-- The precise assumption that rules out this kind of mistake.
theorem endorsement_suffices_iff (seems correct : Judgment) :
    (∀ x y, seems x y → correct x y) ↔ ¬ Mistake seems correct := by
  constructor
  · rintro h ⟨x, y, yes, no⟩
    exact no (h x y yes)
  · intro h x y yes
    exact Classical.byContradiction fun no => h ⟨x, y, yes, no⟩

-- A learner adds four from 1000 onward. Here x is the current number.
def learner : Judgment := fun x y =>
  y = if x < 1000 then x + 2 else x + 4

def addTwo : Judgment := fun x y => y = x + 2

theorem agrees_before_threshold (x y : Nat) (early : x < 1000) :
    learner x y ↔ addTwo x y := by
  simp [learner, addTwo, early]

theorem correction_at_1000 :
    learner 1000 1004 ∧ ¬ addTwo 1000 1004 ∧ addTwo 1000 1002 := by
  unfold learner addTwo
  decide

theorem learner_can_err : Mistake learner addTwo :=
  ⟨1000, 1004, correction_at_1000.1, correction_at_1000.2.1⟩

theorem self_approval (seems : Judgment) : ¬ Mistake seems seems :=
  (endorsement_suffices_iff seems seems).mp (fun _ _ h => h)

/- The choice of addTwo as the standard is a premise of this exercise.
   These results leave open how a practice establishes a standard and
   whether a solitary person can follow one. -/
end Wittgenstein
