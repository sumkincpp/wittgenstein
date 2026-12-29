import Wittgenstein.Tractatus.PictureTheory

/- TLP 2.13–2.18. We model one binary relation. A key assigns objects
   to signs. Shared arity makes comparison possible even for a false picture. -/
namespace Wittgenstein.Tractatus
variable {Sign Obj : Type}

def readThrough (w : World (Obj × Obj)) (key : Sign → Obj) :
    World (Sign × Sign) := fun xy => w (key xy.1, key xy.2)

def Matches (p : Picture (Sign × Sign)) (w : World (Obj × Obj))
    (key : Sign → Obj) := Accurate p (readThrough w key)

def Symmetry (w : World (Obj × Obj)) (swap : Obj → Obj) : Prop :=
  (∀ x, swap (swap x) = x) ∧ ∀ x y, w (swap x, swap y) = w (x, y)

theorem swap_preserves (p : Picture (Sign × Sign)) (w : World (Obj × Obj))
    (key : Sign → Obj) (swap : Obj → Obj) (h : Symmetry w swap) :
    Matches p w (swap ∘ key) ↔ Matches p w key := by
  have eq : readThrough w (swap ∘ key) = readThrough w key := by
    funext xy
    exact h.2 _ _
  unfold Matches
  rw [eq]

theorem complete_agreement (p : Picture (Sign × Sign)) (w : World (Obj × Obj))
    (full : Complete p) (f g : Sign → Obj) (hf : Matches p w f)
    (hg : Matches p w g) : readThrough w f = readThrough w g :=
  (unique_iff_complete p).mpr full _ _ hf hg

-- Two stations joined in both directions. Neither has a loop.
def line : World (Bool × Bool) := fun xy => xor xy.1 xy.2
def diagram (w : World (Bool × Bool)) : Picture (Bool × Bool) :=
  fun xy => some (w xy)

theorem diagram_matches (w : World (Bool × Bool)) : Matches (diagram w) w id := by
  intro xy b h
  exact Option.some.inj h

theorem ambiguous_key :
    Complete (diagram line) ∧ Matches (diagram line) line id ∧
    Matches (diagram line) line Bool.not ∧ (id : Bool → Bool) ≠ Bool.not := by
  have sym : Symmetry line Bool.not := by
    constructor
    · intro x; cases x <;> rfl
    · intro x y; cases x <;> cases y <;> rfl
  refine ⟨fun _ => by simp [diagram], diagram_matches line,
    (swap_preserves _ _ id _ sym).mpr (diagram_matches line), ?_⟩
  intro h
  cases congrFun h false

-- A directed link from false to true forces both endpoints.
def arrow : World (Bool × Bool) := fun xy => !xy.1 && xy.2

theorem directed_unique (key : Bool → Bool)
    (h : Matches (diagram arrow) arrow key) : key = id := by
  have edge : (!key false && key true) = true := h (false, true) true rfl
  funext x
  cases a : key false <;> cases b : key true <;>
    cases x <;> simp_all
end Wittgenstein.Tractatus
