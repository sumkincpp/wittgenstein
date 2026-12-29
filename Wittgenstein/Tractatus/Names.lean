import Wittgenstein.Tractatus.Projection

/- TLP 3.2–3.203. The two positions of an analyzed arrow are simple
   signs. A fixed key gives each name one object. We separately test
   uniqueness of names and coverage of the object domain. -/
namespace Wittgenstein.Tractatus
variable {Name Obj : Type}

def DistinctReferences (key : Name → Obj) : Prop :=
  ∀ a b, key a = key b → a = b

def NamesAll (key : Name → Obj) : Prop :=
  ∀ o, ∃ a, key a = o

theorem substitution_iff (key : Name → Obj) (a b target : Name) :
    (∀ w : World (Obj × Obj), Fact (readThrough w key) (a,target) ↔
      Fact (readThrough w key) (b,target)) ↔ key a = key b := by
  rw [same_truth_conditions]
  constructor
  · exact fun h => congrArg Prod.fst h
  · intro h
    simp [project, h]

theorem recover_pair_iff (key : Name → Obj) :
    (∀ m n, project key m = project key n → m = n) ↔ DistinctReferences key := by
  constructor
  · intro recover a b eq
    exact congrArg Prod.fst (recover (a,a) (b,a) (by simp [project, eq]))
  · rintro distinct ⟨a,b⟩ ⟨c,d⟩ eq
    exact Prod.ext (distinct a c (congrArg Prod.fst eq))
      (distinct b d (congrArg Prod.snd eq))

theorem express_all_iff (key : Name → Obj) :
    (∀ pair, ∃ mark, project key mark = pair) ↔ NamesAll key := by
  constructor
  · intro all o
    obtain ⟨mark, h⟩ := all (o,o)
    exact ⟨mark.1, congrArg Prod.fst h⟩
  · rintro all ⟨x,y⟩
    obtain ⟨a, ha⟩ := all x
    obtain ⟨b, hb⟩ := all y
    exact ⟨(a,b), Prod.ext ha hb⟩

theorem aliases :
    ∃ key : Bool → Unit, NamesAll key ∧ ¬ DistinctReferences key := by
  refine ⟨fun _ => (), fun o => ⟨false, by cases o; rfl⟩, ?_⟩
  exact fun h => Bool.false_ne_true (h false true rfl)

theorem unnamed_object :
    ∃ key : Unit → Bool, DistinctReferences key ∧ ¬ NamesAll key := by
  refine ⟨fun _ => false, ?_, ?_⟩
  · rintro ⟨⟩ ⟨⟩ _
    rfl
  · intro all
    obtain ⟨_, eq⟩ := all true
    exact Bool.false_ne_true eq

end Wittgenstein.Tractatus
