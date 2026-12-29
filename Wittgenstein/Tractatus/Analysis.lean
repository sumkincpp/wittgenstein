import Wittgenstein.Tractatus.Names

/- TLP 3.25. Candidates are finite conjunctions of positive links.
   An analysis must agree with the proposition in every network.
   We compare literal lists with the sets of links they require. -/
namespace Wittgenstein.Tractatus
variable {Name Obj : Type}

def Requires (key : Name → Obj) (xs : List (Name × Name)) (e : Obj × Obj) : Prop :=
  ∃ m ∈ xs, project key m = e

def Analyzes (key : Name → Obj) (xs : List (Name × Name))
    (p : World (Obj × Obj) → Prop) : Prop :=
  ∀ w, p w ↔ ∀ m ∈ xs, Fact (readThrough w key) m

theorem requirements_iff (key : Name → Obj) (xs : List (Name × Name))
    (w : World (Obj × Obj)) :
    (∀ m ∈ xs, Fact (readThrough w key) m) ↔
      ∀ e, Requires key xs e → Fact w e := by
  constructor
  · rintro h _ ⟨m, hm, rfl⟩
    exact h m hm
  · exact fun h m hm => h _ ⟨m, hm, rfl⟩

-- The network containing exactly the required links separates
-- any two candidates that differ on even one requirement.
theorem unique_requirements (key : Name → Obj) (xs ys : List (Name × Name))
    (p : World (Obj × Obj) → Prop) (hx : Analyzes key xs p) (hy : Analyzes key ys p) :
    Requires key xs = Requires key ys := by
  letI := Classical.propDecidable
  have minimal : ∀ zs, Analyzes key zs p → ∀ e,
      Requires key zs e ↔ ∀ w, p w → Fact w e := by
    intro zs hz e
    constructor
    · exact fun he w hw => (requirements_iff key zs w).mp ((hz w).mp hw) e he
    · intro forced
      let w : World (Obj × Obj) := fun t => decide (Requires key zs t)
      have hp : p w := (hz w).mpr ((requirements_iff key zs w).mpr
        (fun _ h => decide_eq_true h))
      exact of_decide_eq_true (forced w hp)
  funext e
  exact propext ((minimal xs hx e).trans (minimal ys hy e).symm)

theorem same_requirements_suffice (key : Name → Obj) (xs ys : List (Name × Name))
    (p : World (Obj × Obj) → Prop) (hx : Analyzes key xs p)
    (same : Requires key xs = Requires key ys) : Analyzes key ys p := by
  intro w
  rw [hx w, requirements_iff, requirements_iff, same]

def bothWays (w : World (Bool × Bool)) := Fact w (false,true) ∧ Fact w (true,false)

theorem order_counterexample :
    ∃ xs ys : List (Bool × Bool), xs ≠ ys ∧
      Analyzes id xs bothWays ∧ Analyzes id ys bothWays := by
  refine ⟨[(false,true),(true,false)], [(true,false),(false,true)], by decide, ?_, ?_⟩
  · intro w
    simp [bothWays, Fact, readThrough]
  · intro w
    simp [bothWays, Fact, readThrough, and_comm]

-- Even perfect naming cannot express a negative claim in this fragment.
theorem denial_unavailable :
    ¬ ∃ xs, Analyzes id xs (fun w : World (Bool × Bool) => ¬ Fact w (false,true)) := by
  rintro ⟨xs, h⟩
  exact (h (fun _ => true)).mpr (fun _ _ => rfl) rfl

end Wittgenstein.Tractatus
