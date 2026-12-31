import WellFoundedRanks.Tree
/-! Ordinal operations on countably branching well-founded rank trees.
The equation for fair sums is stated by mutual rank comparison, without
requiring an assumed ordinal arithmetic model. -/
namespace Aperture.Tree

abbrev O := Tree Nat

def one : O := .node (fun _ => .leaf)

/-- Ordinal addition: replace each leaf of the right tree by the left. -/
def add (a : O) : O → O
  | .leaf => a
  | .node f => .node fun i => add a (f i)

theorem comparable (t u : O) : t ≼ u ∨ u ≼ t := by
  classical
  induction t generalizing u with
  | leaf => exact Or.inl trivial
  | node f ih =>
    cases u with
    | leaf => exact Or.inr trivial
    | node g =>
      by_cases h : node f ≼ node g
      · exact Or.inl h
      · right
        change ¬ (∀ i, ∃ j, f i ≼ g j) at h
        obtain ⟨i,hi⟩ := Classical.not_forall.mp h
        intro j
        refine ⟨i,?_⟩
        rcases ih i (g j) with e|e
        · exact False.elim (hi ⟨j,e⟩)
        · exact e

theorem add_base_le (a b : O) : a ≼ add a b := by
  induction b with
  | leaf => exact refl _
  | node f ih => exact trans (ih 0) (child (fun i => add a (f i)) 0)

theorem add_right_le (a b : O) : b ≼ add a b := by
  induction b with
  | leaf => trivial
  | node f ih => exact fun i => ⟨i,ih i⟩

theorem add_mono {a a' b b' : O} (ha : a ≼ a') (hb : b ≼ b') :
    add a b ≼ add a' b' := by
  induction b generalizing b' with
  | leaf => exact trans ha (add_base_le a' b')
  | node f ih =>
    cases b' with
    | leaf => exact False.elim hb
    | node g =>
      intro i
      obtain ⟨j,hj⟩ := hb i
      exact ⟨j,ih i hj⟩

theorem add_assoc (a b c : O) : add a (add b c) = add (add a b) c := by
  induction c with
  | leaf => rfl
  | node f ih =>
    simp only [add]
    congr
    funext i
    exact ih i

def multiple (a : O) : Nat → O
  | 0 => .leaf
  | n+1 => add (multiple a n) a

theorem multiple_mono {a b : O} (h : a ≼ b) (n : Nat) :
    multiple a n ≼ multiple b n := by
  induction n with
  | zero => trivial
  | succ n ih => exact add_mono ih h

theorem multiple_step (a : O) (n : Nat) : multiple a n ≼ multiple a (n+1) :=
  add_base_le _ _

theorem multiple_plus (a : O) (m n : Nat) :
    multiple a (m+n) = add (multiple a m) (multiple a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change add (multiple a (m+n)) a = add (multiple a m) (add (multiple a n) a)
    rw [ih,add_assoc]

/-- Repeated sums become a tree of all finite partialSum sums. Every block
has one separator, so the prefixes are strictly increasing in rank. -/
def partialSum (f : Nat → O) : Nat → O
  | 0 => .leaf
  | n+1 => add (partialSum f n) (add (f n) one)

def orbitSum (f : Nat → O) : O := .node (partialSum f)

theorem partial_mono (f : Nat → O) {m n : Nat} (h : m ≤ n) : partialSum f m ≼ partialSum f n := by
  induction n with
  | zero =>
    have e : m = 0 := by omega
    subst m
    exact refl _
  | succ n ih =>
    by_cases e : m=n+1
    · subst m; exact refl _
    · exact trans (ih (by omega)) (add_base_le _ _)

/-- Branch indexing is arbitrary provided every child and repetition
count occurs. This is the abstract omega-exponential rule. -/
def powω (decode : Nat → Nat × Nat) : O → O
  | .leaf => one
  | .node f => .node fun j =>
      multiple (powω decode (f (decode j).1)) (decode j).2

theorem one_le_powω (decode : Nat → Nat × Nat) (t : O) :
    one ≼ powω decode t := by
  cases t with
  | leaf => exact refl _
  | node f => exact fun _ => ⟨0,trivial⟩

/-- Any finite list of exponent values has a common greatest bound
among its members, or an arbitrary supplied baseline. -/
theorem partial_bound (f : Nat → O) (h : ∀ i, one ≼ f i) (n : Nat) :
    ∃ j, partialSum f n ≼ multiple (f j) (2*n) := by
  induction n with
  | zero => exact ⟨0,trivial⟩
  | succ n ih =>
    obtain ⟨j,hj⟩ := ih
    rcases comparable (f j) (f n) with e|e
    · refine ⟨n,?_⟩
      have h1 := trans hj (multiple_mono e (2*n))
      have h2 : add (f n) one ≼ multiple (f n) 2 := by
        change add (f n) one ≼ add (add (.leaf : O) (f n)) (f n)
        exact add_mono (add_right_le _ _) (h n)
      have hm := add_mono h1 h2
      rw [← multiple_plus] at hm
      simpa [partialSum,Nat.mul_succ] using hm
    · refine ⟨j,?_⟩
      have h2 : add (f n) one ≼ multiple (f j) 2 := by
        change add (f n) one ≼ add (add (.leaf : O) (f j)) (f j)
        exact add_mono (trans e (add_right_le _ _)) (h j)
      have hm := add_mono hj h2
      rw [← multiple_plus] at hm
      simpa [partialSum,Nat.mul_succ] using hm

/-- Repetition at arbitrarily late indices is precisely the fairness
needed in the lower comparison. -/
theorem multiple_below_fair (f : Nat → O) (schedule : Nat → Nat)
    (fair : ∀ j n, ∃ i, n ≤ i ∧ schedule i = j) (j k : Nat) :
    ∃ n, multiple (f j) k ≼ partialSum (fun i => f (schedule i)) n := by
  induction k with
  | zero => exact ⟨0,trivial⟩
  | succ k ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨i,hi,eq⟩ := fair j n
    refine ⟨i+1,?_⟩
    exact add_mono (trans hn (partial_mono _ hi))
      (by
        change f j ≼ add (f (schedule i)) one
        rw [eq]
        exact add_base_le _ _)

/-- Fair-sum identity from Article 4: the orbit over exponentiated child
ranks has exactly the rank of the omega-exponential of the parent.
This is a pair of actual rank embeddings proved for all W-type trees. -/
theorem fair_powω (decode : Nat → Nat × Nat)
    (onto : ∀ j k, ∃ i, decode i = (j,k))
    (f : Nat → O) (schedule : Nat → Nat)
    (fair : ∀ j n, ∃ i, n ≤ i ∧ schedule i = j) :
    orbitSum (fun i => powω decode (f (schedule i))) ≼ powω decode (.node f) ∧
    powω decode (.node f) ≼ orbitSum (fun i => powω decode (f (schedule i))) := by
  constructor
  · intro n
    obtain ⟨j,hj⟩ := partial_bound (fun i => powω decode (f (schedule i)))
      (fun i => one_le_powω _ _) n
    obtain ⟨i,hi⟩ := onto (schedule j) (2*n)
    refine ⟨i,?_⟩
    change _ ≼ multiple (powω decode (f (decode i).1)) (decode i).2
    rw [hi]
    exact hj
  · intro i
    exact multiple_below_fair (fun j => powω decode (f j)) schedule fair
      (decode i).1 (decode i).2


theorem partialSum_congr {f g : Nat → O} (h : ∀ i, f i ≼ g i) (n : Nat) :
    partialSum f n ≼ partialSum g n := by
  induction n with
  | zero => trivial
  | succ n ih => exact add_mono ih (add_mono (h n) (refl one))

theorem orbitSum_mono {f g : Nat → O} (h : ∀ i, f i ≼ g i) :
    orbitSum f ≼ orbitSum g := fun n => ⟨n,partialSum_congr h n⟩

/-- Tree interpretation of the exact fair continuation translation,
prior to any typed implementation of the tree constructors. -/
def fairTranslate (schedule : Nat → Nat) : O → O
  | .leaf => one
  | .node f => orbitSum fun i => fairTranslate schedule (f (schedule i))

/-- The whole translation has exactly the omega-exponential rank.
The statement does not presuppose the fair-sum identity at any node. -/
theorem fairTranslate_exact (decode : Nat → Nat × Nat)
    (onto : ∀ j k, ∃ i, decode i = (j,k))
    (schedule : Nat → Nat) (fair : ∀ j n, ∃ i, n ≤ i ∧ schedule i = j)
    (t : O) :
    fairTranslate schedule t ≼ powω decode t ∧
      powω decode t ≼ fairTranslate schedule t := by
  induction t with
  | leaf => exact ⟨refl _,refl _⟩
  | node f ih =>
    obtain ⟨h₁,h₂⟩ := fair_powω decode onto f schedule fair
    exact ⟨trans (orbitSum_mono (fun i => (ih (schedule i)).1)) h₁,
      trans h₂ (orbitSum_mono (fun i => (ih (schedule i)).2))⟩

theorem partialSum_strict (f : Nat → O) (n : Nat) :
    partialSum f n ≼ partialSum f (n+1) ∧
      ¬ partialSum f (n+1) ≼ partialSum f n := by
  change partialSum f n ≼ add (partialSum f n) (add (f n) one) ∧
      ¬ add (partialSum f n) (add (f n) one) ≼ partialSum f n
  constructor
  · exact add_base_le _ _
  · rw [add_assoc]
    change ¬ node (fun _ : Nat => add (partialSum f n) (f n)) ≼ partialSum f n
    intro h
    exact strict _ 0 (trans h (add_base_le _ _))

#print axioms comparable
#print axioms add_mono
#print axioms fair_powω
end Aperture.Tree

#print axioms Aperture.Tree.fairTranslate_exact
#print axioms Aperture.Tree.partialSum_strict
