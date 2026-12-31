import Std

/-!
Search terms · tree comparison | residual height | effective simulation |
first entry stage | decreasing labelling | reply bound | two questions

A node remembers its entire history. A private edge increments the elapsed
count by one. All transition functions and reductions here are explicit.
The paper gives the separate relative-computability interpretation.
-/

set_option autoImplicit false
set_option warningAsError true

namespace OrdinalProperties

abbrev Hit := Nat → Nat → Bool

def empty : Hit := fun _ _ => false

/-- Length of the private countdown determined by the two replies. -/
def work (h : Hit) (n t : Nat) : Nat :=
  if t = n ∨ h n t = true then t else 0

theorem work_le (h : Hit) (n t : Nat) : work h n t ≤ t := by
  unfold work
  split <;> omega

@[simp] theorem diagonal (h : Hit) (n : Nat) : work h n n = n := by
  simp [work]

theorem commonCap (h : Hit) (b : Nat) :
    (∀ n t : Nat, n ≤ b → t ≤ b → work h n t + 2 ≤ b + 2) ∧
    work h b b + 2 = b + 2 :=
  ⟨fun _ _ _ ht => Nat.add_le_add_right (Nat.le_trans (work_le ..) ht) 2, by simp⟩

inductive Node where
  | root
  | first (n : Nat)
  | tail (n t elapsed : Nat)
  deriving DecidableEq, Repr

inductive Edge (h : Hit) : Node → Node → Prop where
  | ask (n : Nat) : Edge h .root (.first n)
  | reply (n t : Nat) : Edge h (.first n) (.tail n t 0)
  | tick {n t j : Nat} (more : j < work h n t) :
      Edge h (.tail n t j) (.tail n t (j+1))

variable {h g : Hit}

/-- The map is unconstrained off the tree. Different children may have the same image. -/
structure Comparison (h g : Hit) where
  send : Node → Node
  starts : send .root = .root
  step : ∀ {x y}, Edge h x y → Edge g (send x) (send y)

def includeQ (h : Hit) : Comparison empty h where
  send := id
  starts := rfl
  step := by
    intro x y e
    cases e with
    | ask n => exact .ask n
    | reply n t => exact .reply n t
    | @tick n t j hj =>
      apply Edge.tick
      by_cases ht : t = n
      · subst t
        simpa using hj
      · simp [work, empty, ht] at hj

/-- Bound on private work chosen immediately after the first answer. -/
structure Bound (h : Hit) where
  value : Nat → Nat
  covers : ∀ n t, work h n t ≤ value n

def Bound.comparison (b : Bound h) : Comparison h empty where
  send
    | .root => .root
    | .first n => .first (b.value n)
    | .tail n _ j => .tail (b.value n) (b.value n) j
  starts := rfl
  step := by
    intro x y e
    cases e with
    | ask n => exact .ask _
    | reply n t => exact .reply _ _
    | @tick n t j hj =>
      apply Edge.tick
      rw [diagonal]
      exact Nat.lt_of_lt_of_le hj (b.covers n t)

/-- The root carries omega. Every other label is a natural number.
There are no incoming edges at the root. Its stored finite component is ignored. -/
structure Labelling (h : Hit) where
  label : Node → Nat
  drops : ∀ {x y}, Edge h x y → x ≠ .root → label y < label x

def Bound.labelling (b : Bound h) : Labelling h where
  label
    | .root => 0
    | .first n => b.value n + 1
    | .tail n t j => work h n t - j
  drops := by
    intro x y e hnr
    cases e with
    | ask => exact False.elim (hnr rfl)
    | reply n t => exact Nat.lt_succ_of_le (b.covers n t)
    | @tick n t j more =>
      change work h n t - (j+1) < work h n t - j
      omega

def boundQ : Bound empty where
  value := id
  covers := by
    intro n t
    by_cases ht : t = n <;> simp [ht, work, empty]

theorem incoming {x y : Node} (e : Edge h x y) (hnr : x ≠ .root) :
    ∃ z, Edge h z x := by
  cases e with
  | ask => exact False.elim (hnr rfl)
  | reply n _ => exact ⟨_, .ask n⟩
  | @tick n t j more =>
    cases j with
    | zero => exact ⟨_, .reply n t⟩
    | succ k => exact ⟨_, .tick (Nat.lt_of_succ_lt more)⟩

theorem edge_ne_root {x y : Node} (e : Edge h x y) : y ≠ .root := by
  cases e <;> simp

def Comparison.pull (f : Comparison h g) (c : Labelling g) : Labelling h where
  label x := c.label (f.send x)
  drops := by
    intro x y edge ne
    obtain ⟨z, hz⟩ := incoming edge ne
    apply c.drops (f.step edge)
    exact edge_ne_root (f.step hz)


/-- No decreasing labels can give a branch less than its remaining length. -/
theorem Labelling.remaining (c : Labelling h) (n t j : Nat) :
    work h n t - j ≤ c.label (.tail n t j) := by
  suffices aux : ∀ r k, j ≤ k → work h n t = k + r → r ≤ c.label (.tail n t k) by
    by_cases hj : j ≤ work h n t
    · exact aux _ _ (Nat.le_refl _) (by omega)
    · omega
  intro r
  induction r with
  | zero => intros; omega
  | succ r ih =>
    intro k hk he
    have step : Edge h (.tail n t k) (.tail n t (k+1)) := .tick (by omega)
    have small := c.drops step (by simp)
    have next := ih (k+1) (by omega) (by omega)
    omega

theorem Labelling.afterFirst (c : Labelling h) (n t : Nat) :
    work h n t < c.label (.first n) :=
  Nat.lt_of_le_of_lt (c.remaining n t 0) (c.drops (.reply n t) (by simp))

def Labelling.bound (c : Labelling h) : Bound h where
  value n := c.label (.first n) - 1
  covers n t := by have := c.afterFirst n t; omega

def Comparison.bound (f : Comparison h empty) : Bound h :=
  (f.pull boundQ.labelling).bound

theorem Comparison.chosen (f : Comparison h empty) (n : Nat) :
    f.send (.first n) = .first (f.bound.value n) := by
  have hstep := f.step (.ask n)
  rw [f.starts] at hstep
  have aux {x : Node} (e : Edge empty .root x) :
      x = .first (boundQ.labelling.label x - 1) := by
    cases e
    rfl
  exact aux hstep

/-- Bounded search, using only the proposed bound and the stage test. -/
def occurred (h : Hit) (n : Nat) : Nat → Bool
  | 0 => h n 0
  | b+1 => occurred h n b || h n (b+1)

theorem occurred_iff (n b : Nat) :
    occurred h n b = true ↔ ∃ t ≤ b, h n t = true := by
  induction b with
  | zero => simp [occurred]
  | succ b ih =>
    rw [occurred, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨t, ht, e⟩ | e)
      · exact ⟨t, by omega, e⟩
      · exact ⟨_, Nat.le_refl _, e⟩
    · rintro ⟨t, ht, e⟩
      by_cases eq : t = b+1
      · exact Or.inr (eq ▸ e)
      · exact Or.inl ⟨t, by omega, e⟩

theorem Bound.decides (b : Bound h) (n : Nat) :
    occurred h n (b.value n) = true ↔ ∃ t, h n t = true := by
  rw [occurred_iff]
  constructor
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, e⟩
    have less := b.covers n t
    simp [work, e] at less
    exact ⟨t, less, e⟩

theorem comparisonDecides (f : Comparison h empty) (n : Nat) :
    occurred h n (f.bound.value n) = true ↔ ∃ t, h n t = true :=
  f.bound.decides n

/-- The witness returned by querying membership and then searching on
positive answers. For unique first occurrences, zero is a valid default. -/
structure Times (h : Hit) where
  time : Nat → Nat
  found : ∀ n t, h n t = true → time n = t
  absent : ∀ n, time n ≠ 0 → h n (time n) = true

def Times.bound (w : Times h) : Bound h where
  value n := max n (w.time n)
  covers := by
    intro n t
    by_cases hit : h n t = true
    · have := w.found n t hit
      simp [work, hit, this]
      omega
    · by_cases eq : t = n <;> simp [work, hit, eq] <;> omega

theorem Times.attained (w : Times h) (n : Nat) :
    work h n (w.bound.value n) = w.bound.value n := by
  by_cases hi : w.time n ≤ n
  · simp [Times.bound, Nat.max_eq_left hi]
  · have hit := w.absent n (by omega)
    simp [Times.bound, Nat.max_eq_right (by omega : n ≤ w.time n), work, hit]

/-- These finite labels are the least ones at all reachable nonroot nodes. -/
theorem Times.minimal (w : Times h) (c : Labelling h) (x : Node) (ne : x ≠ .root) :
    w.bound.labelling.label x ≤ c.label x := by
  cases x with
  | root => contradiction
  | first n =>
    have lt := c.afterFirst n (w.bound.value n)
    rw [w.attained] at lt
    exact lt
  | tail n t j => exact c.remaining n t j

/-- Any common finite root bound would be exceeded by a diagonal branch. -/
theorem noFiniteRoot (c : Labelling h) (k : Nat) : k < c.label (.first k) := by
  simpa using c.afterFirst k k

#print axioms commonCap
#print axioms includeQ
#print axioms Bound.comparison
#print axioms Comparison.chosen
#print axioms comparisonDecides
#print axioms Times.minimal
#print axioms noFiniteRoot

end OrdinalProperties
