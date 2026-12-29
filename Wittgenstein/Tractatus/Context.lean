import Wittgenstein.Tractatus.Projection

/- TLP 3.3. We ask what can be recovered from the truth conditions
   of a collection of arrows. The key already assigns each name an
   object, so this cannot establish that context creates reference. -/
namespace Wittgenstein.Tractatus
variable {Name Obj : Type}

abbrev Corpus (Name : Type) := Name × Name → Prop

def Occurs (c : Corpus Name) (a : Name) : Prop :=
  ∃ m, c m ∧ (m.1 = a ∨ m.2 = a)

def AgreeOn (c : Corpus Name) (f g : Name → Obj) : Prop :=
  ∀ m, c m → ∀ w : World (Obj × Obj),
    Fact (readThrough w f) m ↔ Fact (readThrough w g) m

theorem agreement_iff_used (c : Corpus Name) (f g : Name → Obj) :
    AgreeOn c f g ↔ ∀ a, Occurs c a → f a = g a := by
  constructor
  · rintro agree a ⟨m, hm, pos⟩
    have eq := (same_truth_conditions f g m m).mp (agree m hm)
    rcases pos with h | h
    · rw [← h]
      exact congrArg Prod.fst eq
    · rw [← h]
      exact congrArg Prod.snd eq
  · intro used m hm
    apply (same_truth_conditions f g m m).mpr
    exact Prod.ext (used _ ⟨m, hm, Or.inl rfl⟩) (used _ ⟨m, hm, Or.inr rfl⟩)

theorem unused_can_vary (c : Corpus Name) (a : Name) (unused : ¬ Occurs c a)
    (x y : Obj) (diff : x ≠ y) :
    ∃ f g : Name → Obj, AgreeOn c f g ∧ f a ≠ g a := by
  letI := Classical.typeDecidableEq Name
  refine ⟨fun _ => x, fun b => if b = a then y else x, ?_, by simp [diff]⟩
  apply (agreement_iff_used _ _ _).mpr
  intro b hb
  have ne : b ≠ a := fun e => unused (e ▸ hb)
  simp [ne]

theorem reference_iff_occurs (c : Corpus Name) (a : Name)
    (x y : Obj) (diff : x ≠ y) :
    (∀ f g : Name → Obj, AgreeOn c f g → f a = g a) ↔ Occurs c a := by
  constructor
  · intro fixed
    apply Classical.byContradiction
    intro unused
    obtain ⟨f,g,h,ne⟩ := unused_can_vary c a unused x y diff
    exact ne (fixed f g h)
  · exact fun used f g h => (agreement_iff_used c f g).mp h a used

-- In a single symmetric world even the entire corpus may fail to separate keys.
theorem one_world_fails :
    (∀ m, Fact (readThrough line id) m ↔ Fact (readThrough line Bool.not) m) ∧
    (id false ≠ Bool.not false) := by
  refine ⟨?_, by decide⟩
  rintro ⟨a,b⟩
  cases a <;> cases b <;> exact Iff.rfl

end Wittgenstein.Tractatus
