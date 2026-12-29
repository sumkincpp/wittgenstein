/- A mathematical reading of the continuation problem in Philosophical
   Investigations §§185–201. We allow all functions from Nat to Nat.
   Agreement on examples alone says nothing about which rule one ought
   to follow, or how training and practice constrain the alternatives. -/
namespace Wittgenstein

def Fits (samples : List (Nat × Nat)) (rule : Nat → Nat) : Prop :=
  ∀ p ∈ samples, rule p.1 = p.2

-- Any answer is possible at any input missing from the record.
theorem arbitrary_answer (samples : List (Nat × Nat)) (f : Nat → Nat)
    (hf : Fits samples f) (x : Nat) (fresh : ∀ p ∈ samples, p.1 ≠ x) :
    ∃ family : Nat → Nat → Nat, ∀ k, Fits samples (family k) ∧ family k x = k := by
  refine ⟨fun k n => if n = x then k else f n, ?_⟩
  intro k
  constructor
  · intro p hp
    simp [fresh p hp, hf p hp]
  · simp

private theorem fresh_input (samples : List (Nat × Nat)) :
    ∃ x : Nat, ∀ p ∈ samples, p.1 < x := by
  induction samples with
  | nil => exact ⟨0, by simp⟩
  | cons a rest ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨x + a.1 + 1, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with h | h
    · subst p
      omega
    · have := hx p h
      omega

-- One distinct compatible rule for every natural number.
theorem infinitely_many_rules (samples : List (Nat × Nat))
    (consistent : ∃ f, Fits samples f) :
    ∃ family : Nat → Nat → Nat, (∀ k, Fits samples (family k)) ∧
      ∀ i j, family i = family j → i = j := by
  obtain ⟨f, hf⟩ := consistent
  obtain ⟨x, hx⟩ := fresh_input samples
  obtain ⟨g, hg⟩ := arbitrary_answer samples f hf x
    (fun p hp => Nat.ne_of_lt (hx p hp))
  refine ⟨g, fun k => (hg k).1, ?_⟩
  intro i j h
  exact (hg i).2.symm.trans ((congrFun h x).trans (hg j).2)

-- A stronger premise changes the result. Starting at zero and adding
-- two at EVERY step uniquely determines the sequence.
theorem plus_two_unique (f : Nat → Nat) (start : f 0 = 0)
    (step : ∀ n, f (n + 1) = f n + 2) : ∀ n, f n = 2 * n := by
  intro n
  induction n with
  | zero => exact start
  | succ n ih =>
    rw [step, ih, Nat.mul_succ]

end Wittgenstein
