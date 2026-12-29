/- PI §§65–67. Fix which features count before asking about overlap.
   Pairwise overlap is deliberately stronger than a chain of resemblances. -/
namespace Wittgenstein.Family

variable {Member Feature : Type}

def PairwiseOverlap (has : Member → Feature → Prop) : Prop :=
  ∀ a b, ∃ f, has a f ∧ has b f

def Common (has : Member → Feature → Prop) : Prop :=
  ∃ f, ∀ a, has a f

theorem common_implies_overlap (has : Member → Feature → Prop)
    (h : Common has) : PairwiseOverlap has := by
  obtain ⟨f, all⟩ := h
  exact fun a b => ⟨f, all a, all b⟩

-- With only two members the converse holds.
theorem two_members (has : Bool → Feature → Prop)
    (h : PairwiseOverlap has) : Common has := by
  obtain ⟨f, left, right⟩ := h false true
  exact ⟨f, fun b => by cases b <;> assumption⟩

inductive Game where
  | race | puzzle | duel

inductive Trait where
  | timed | board | opponents

open Game Trait

def playsWith : Game → Trait → Prop
  | race, board | puzzle, opponents | duel, timed => False
  | _, _ => True

theorem games_overlap : PairwiseOverlap playsWith := by
  intro a b
  cases a <;> cases b <;>
    first | exact ⟨timed, trivial, trivial⟩
          | exact ⟨board, trivial, trivial⟩
          | exact ⟨opponents, trivial, trivial⟩

theorem no_common_trait : ¬ Common playsWith := by
  rintro ⟨f, all⟩
  cases f with
  | timed => exact all duel
  | board => exact all race
  | opponents => exact all puzzle

theorem converse_fails :
    ¬ ∀ has : Game → Trait → Prop, PairwiseOverlap has → Common has := by
  intro claim
  exact no_common_trait (claim playsWith games_overlap)

end Wittgenstein.Family
