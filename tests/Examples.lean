import Wittgenstein
open Wittgenstein

example : learner 998 1000 ↔ addTwo 998 1000 :=
  agrees_before_threshold 998 1000 (by decide)

example : ¬ addTwo 1000 1004 := correction_at_1000.2.1

example : ∃ g, Fits [(0, 0), (1, 2)] g ∧ g 2 = 42 := by
  apply (interpretations_diverge [(0, 0), (1, 2)] _ 2 _ 42).1
  · exact ⟨fun n => 2 * n, by simp [Fits]⟩
  · simp

#print axioms infinitely_many_rules
#print axioms plus_two_unique
#print axioms endorsement_suffices_iff

open Wittgenstein.Diary
example : (sample 0).writes 1 ∧ ¬ (sample 0).record 1 := by simp [sample]
example : ¬ (sample 1).canRead 2 := by simp [sample]
example : ¬ Mistake (sign (sample 1).writes) (sign (sample 1).record) :=
  private_pair.2.2.2.2
#print axioms no_entries_only_test

open Wittgenstein.Memory
example : ¬ CanCheck EntryBook.writes := no_replay id
example : CanCheck (fun d i => d.writes i ∧ d.record i) := by
  apply faithful_on_marked
  intro d _ i hi
  simp [hi]

-- Knowing only the record on day zero misses the discrepancy on day one.
example : ¬ CanCheck (fun d => d.record 0) := by
  intro h
  obtain ⟨ha, hb, hw, err, ok⟩ := private_pair
  have same : (sample 0).record 0 = (sample 1).record 0 := by simp [sample]
  exact ok (((check_iff _).mp h _ _ ha hb hw same).mp err)

#print axioms check_iff

open Wittgenstein.PracticalUse
example : Reliable (sample 0) (fun i => i ≤ 1) ∧ Error (sample 0) :=
  ⟨fun _ h => h, private_pair.2.2.2.1⟩

example : ¬ Error (sample 1) :=
  recognition_of_link _ (fun i => i ≤ 1) (fun _ h => h) (fun _ h => h)

-- An extra rise on day two need not imply recurrence there.
example : Reliable (sample 1) (fun _ => True) ∧ ¬ (sample 1).record 2 :=
  ⟨fun _ _ => trivial, by simp [sample]⟩
#print axioms no_pressure_test

open Wittgenstein.Beetle
example : Stable (fun p _ _ => p true 0 = p false 0) :=
  (public_iff _).mp ⟨fun p => p true 0 = p false 0, fun _ _ _ => Iff.rfl⟩

example : report none (some 3) ≠ report (some 2) (some 3) := by
  intro h
  have e := congrArg (fun p : Practice => p false 0) h
  cases e

#print axioms no_equality_test

open Wittgenstein.Family
example : playsWith Game.race Trait.timed ∧ playsWith Game.puzzle Trait.timed :=
  ⟨trivial, trivial⟩

-- Adding a feature shared by all changes the conclusion.
example : Common (fun g : Game => fun t : Option Trait =>
    match t with
    | none => True
    | some f => playsWith g f) := ⟨none, fun _ => trivial⟩

#print axioms converse_fails

namespace Lamps
open Wittgenstein.Tractatus
-- false indexes the desk lamp, true the ceiling lamp.
def sketch : Picture Bool := fun ceiling => if ceiling then none else some true
example : Accurate sketch (fun _ => true) := by
  intro s b h
  cases s <;> simp [sketch] at h <;> exact h.symm
example : ¬ Accurate sketch (fun _ => false) := by
  intro h
  cases h false true rfl
example : ¬ Complete sketch := fun h => h true rfl
example : Complete (fun s : Bool => some s) := by
  intro s
  simp
#print axioms unique_iff_complete
end Lamps

namespace Stations
open Wittgenstein.Tractatus
example : readThrough line id = readThrough line Bool.not :=
  complete_agreement _ _ ambiguous_key.1 _ _ ambiguous_key.2.1 ambiguous_key.2.2.1
example : ¬ Matches (diagram arrow) arrow Bool.not := by
  intro h
  cases congrFun (directed_unique _ h) false
#print axioms ambiguous_key
end Stations

namespace TruthExamples
open Wittgenstein.Tractatus

example : ∀ w, Accurate (fun _ : Bool => none) w :=
  (universal_iff_blank _).mpr (fun _ => rfl)

example : ¬ Accurate (fun _ : Unit => some false) (fun _ => true) :=
  (false_iff_disagreement _ _).mpr ⟨(), false, rfl, by decide⟩

example : ∃ u v, Accurate Lamps.sketch u ∧ ¬ Accurate Lamps.sketch v :=
  contingent _ ⟨false, true, rfl⟩

-- With no states, a blank picture is also complete.
example : Complete (fun _ : Empty => none) ∧
    ∀ w, Accurate (fun _ : Empty => none) w :=
  ⟨(fun s => nomatch s), (universal_iff_blank _).mpr (fun _ => rfl)⟩

#print axioms no_picture_only_verdict
#print axioms universal_iff_blank
end TruthExamples

namespace ThoughtExamples
open Wittgenstein.Tractatus
example : ¬ Thinkable (fun (_ : Unit) _ => True) :=
  contradiction_excluded _ () trivial trivial
example : Possible (fun (_ : Unit) _ => False) ∧
    ¬ Thinkable (fun (_ : Unit) _ => False) := by
  refine ⟨⟨fun _ => false, fun _ _ h => h.elim⟩, ?_⟩
  intro h
  obtain ⟨_, _, absurdClaim⟩ := ((thinkable_iff _).mp h).1
  exact absurdClaim

example : Thinkable (fun (_ : Unit) b => b = false) :=
  (thinkable_iff _).mpr ⟨⟨(), false, rfl⟩, fun _ => false, fun _ _ h => h.symm⟩
#print axioms true_thoughts_determine
end ThoughtExamples

namespace SignExamples
open Wittgenstein.Tractatus
-- Swapping both the key and the written order preserves the claim.
example : ∀ w : World (Bool × Bool), Fact (readThrough w id) (false,true) ↔
    Fact (readThrough w Bool.not) (true,false) :=
  (same_truth_conditions _ _ _ _).mpr rfl

-- A two-way line makes both orders true in this world alone.
example : Fact (readThrough line id) (false,true) ∧
    Fact (readThrough line id) (true,false) := ⟨rfl, rfl⟩
example : ¬ (∀ w : World (Bool × Bool), Fact (readThrough w id) (false,true) ↔
    Fact (readThrough w id) (true,false)) :=
  fun h => Bool.false_ne_true ((reversal_iff id false true).mp h)
#print axioms same_truth_conditions
end SignExamples

namespace NameExamples
open Wittgenstein.Tractatus
example : ∀ w : World (Unit × Unit),
    Fact (readThrough w (fun _ : Bool => ())) (false,true) ↔
    Fact (readThrough w (fun _ : Bool => ())) (true,true) :=
  (substitution_iff _ _ _ _).mpr rfl

example : ∀ m n : Bool × Bool, project id m = project id n → m = n :=
  (recover_pair_iff id).mpr (fun _ _ h => h)

example : ¬ ∃ m, project (fun _ : Unit => false) m = (false,true) := by
  rintro ⟨m,h⟩
  exact Bool.false_ne_true (congrArg Prod.snd h)
#print axioms recover_pair_iff
#print axioms express_all_iff
end NameExamples

namespace AnalysisExamples
open Wittgenstein.Tractatus

example : ∃ xs ys : List (Bool × Bool), xs ≠ ys ∧ Requires id xs = Requires id ys := by
  obtain ⟨x, y, ne, hx, hy⟩ := order_counterexample
  exact ⟨x, y, ne, unique_requirements id x y bothWays hx hy⟩

example : Analyzes id [(false,true),(false,true)]
    (fun w => Fact w (false,true)) := by
  intro w
  simp [Fact, readThrough]

-- Two aliases of the same object give different singleton lists.
example : Requires (fun _ : Bool => ()) [(true,false)] =
    Requires (fun _ : Bool => ()) [(false,false)] := by
  funext _e
  simp [Requires, project]

#print axioms unique_requirements
end AnalysisExamples

namespace ContextExamples
open Wittgenstein.Tractatus
def route : Corpus Nat := fun m => m = (0,1)

example (f g : Nat → Bool) (h : AgreeOn route f g) : f 1 = g 1 :=
  (agreement_iff_used _ _ _).mp h 1 ⟨(0,1), rfl, Or.inr rfl⟩

example : ∃ f g : Nat → Bool, AgreeOn route f g ∧ f 2 ≠ g 2 := by
  apply unused_can_vary route 2 _ false true (by decide)
  simp [Occurs, route]

-- A single possible object forces agreement even without any propositions.
example (f g : Nat → Unit) : f 2 = g 2 := by
  cases f 2
  cases g 2
  rfl
#print axioms reference_iff_occurs
end ContextExamples

namespace ExpressionExamples
open Wittgenstein.Tractatus Slot
example : Generates (variableName, fixed true) (false,true) :=
  (fixed_target_iff _ _).mpr rfl
example : ¬ Generates (variableName, variableName) (false,true) :=
  (one_instance_ambiguous false true (by decide)).2.2.2
-- Different written loops can project to the same loop under aliases.
example : ∀ w : World (Unit × Unit),
    Fact (readThrough w (fun _ : Bool => ())) (false,false) ↔
    Fact (readThrough w (fun _ : Bool => ())) (true,true) :=
  (repeated_truth_iff (fun _ : Bool => ()) false true).mpr rfl
#print axioms one_instance_ambiguous
end ExpressionExamples
