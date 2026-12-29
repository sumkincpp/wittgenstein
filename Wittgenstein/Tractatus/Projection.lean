import Wittgenstein.Tractatus.LogicalForm
import Wittgenstein.Tractatus.Thought

/- TLP 3.1–3.14. A visible arrangement A → B asserts one directed link
   under a key. The arrow has a fixed role. The names may be reassigned. -/
namespace Wittgenstein.Tractatus
variable {Sign Obj : Type}

def project (key : Sign → Obj) (mark : Sign × Sign) : Obj × Obj :=
  (key mark.1, key mark.2)

def expressed (key : Sign → Obj) (mark : Sign × Sign) : Claims (Obj × Obj) :=
  fun s b => s = project key mark ∧ b = true

theorem expressed_thinkable (key : Sign → Obj) (mark : Sign × Sign) :
    Thinkable (expressed key mark) := by
  apply (thinkable_iff _).mpr
  exact ⟨⟨project key mark, true, rfl, rfl⟩, fun _ => true, fun _ _ h => h.2.symm⟩

theorem projection_truth (key : Sign → Obj) (mark : Sign × Sign)
    (w : World (Obj × Obj)) :
    (∀ s b, expressed key mark s b → w s = b) ↔ Fact (readThrough w key) mark := by
  constructor
  · intro h
    exact h _ _ ⟨rfl, rfl⟩
  · intro h s b claim
    rw [claim.1, claim.2]
    exact h

-- A world containing just the first link distinguishes unequal projections.
theorem same_truth_conditions (f g : Sign → Obj) (m n : Sign × Sign) :
    (∀ w : World (Obj × Obj), Fact (readThrough w f) m ↔
      Fact (readThrough w g) n) ↔ project f m = project g n := by
  constructor
  · intro h
    letI := Classical.typeDecidableEq (Obj × Obj)
    let w : World (Obj × Obj) := fun s => decide (project f m = s)
    have yes : w (project f m) = true := by simp [w]
    have other : w (project g n) = true := (h w).mp yes
    exact of_decide_eq_true other
  · intro eq w
    change w (project f m) = true ↔ w (project g n) = true
    rw [eq]

theorem reversal_iff (key : Sign → Obj) (a b : Sign) :
    (∀ w : World (Obj × Obj), Fact (readThrough w key) (a,b) ↔
      Fact (readThrough w key) (b,a)) ↔ key a = key b := by
  rw [same_truth_conditions]
  constructor
  · exact fun h => congrArg Prod.fst h
  · intro h
    simp [project, h]

theorem key_changes_truth :
    Fact (readThrough arrow id) (false,true) ∧
    ¬ Fact (readThrough arrow Bool.not) (false,true) := by
  exact ⟨rfl, fun h => Bool.false_ne_true h⟩

end Wittgenstein.Tractatus
