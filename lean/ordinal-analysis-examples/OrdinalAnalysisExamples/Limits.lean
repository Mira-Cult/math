import OrdinalAnalysisExamples.Comparison

/-!
Search terms · effective fundamental sequence | ordered continuation cones |
ordinal clock | lexicographic descent | triangular intervals | cofinal modulus

A common certificate for both schedules of Comparison.lean.
-/

set_option autoImplicit false
set_option warningAsError true

namespace OrdinalProperties

inductive Mark where
  | top
  | pair (i j : Nat)
  deriving DecidableEq, Repr

def Before : Mark → Mark → Prop
  | .top, _ => False
  | .pair _ _, .top => True
  | .pair i j, .pair k l => i < k ∨ (i = k ∧ j < l)

theorem beforeTrans {x y z : Mark} (e : Before x y) (d : Before y z) : Before x z := by
  cases x <;> cases y <;> cases z <;> simp_all [Before] <;> omega

theorem beforeWF : WellFounded Before := by
  have pairAcc : ∀ p : Nat × Nat, Acc Before (.pair p.1 p.2) := by
    intro p
    refine (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction
      (C := fun q => Acc Before (.pair q.1 q.2)) p ?_
    rintro ⟨i, j⟩ ih
    constructor
    intro y lt
    cases y with
    | top => contradiction
    | pair a b =>
      change a < i ∨ a = i ∧ b < j at lt
      apply ih (a,b)
      rcases lt with hl | ⟨rfl,hr⟩
      · exact .left _ _ hl
      · exact .right _ hr
  constructor
  intro m
  cases m with
  | pair i j => exact pairAcc (i,j)
  | top =>
    constructor
    intro m hm
    cases m with
    | top => contradiction
    | pair a b => exact pairAcc (a,b)

def last : Nat → Nat
  | 0 => 1
  | t+1 => last t + t + 2

theorem twice (t : Nat) : 2 * last t = (t+1)*(t+2) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [last]
    rw [Nat.mul_succ (t+1+1), Nat.succ_mul (t+1) (t+2)]
    omega

theorem room (t : Nat) : 2*t + 1 ≤ last t := by
  induction t with
  | zero => exact Nat.le_refl 1
  | succ t ih => rw [last]; omega

theorem monotoneLast {a b : Nat} (le : a ≤ b) : last a ≤ last b := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [last]; omega

theorem gap {a b j : Nat} (lt : a < b) (k : j ≤ b) : last a < last b - j := by
  cases b with
  | zero => omega
  | succ b =>
    have := monotoneLast (by omega : a ≤ b)
    rw [last]
    omega

def label : Node → Mark
  | .root => .top
  | .first n => .pair (n+1) 0
  | .tail n t j => .pair n (last t - j)

variable {h : Hit}

theorem strict {x y : Node} (e : Edge h x y) : Before (label y) (label x) := by
  cases e with
  | ask => trivial
  | reply => simp [label, Before]
  | @tick n t j more =>
    have := work_le h n t
    have := room t
    simp [label, Before]
    omega

/-- Include zero further steps. In particular, an immediate stop remains in the cone. -/
inductive Reaches (h : Hit) (x : Node) : Node → Prop where
  | stay : Reaches h x x
  | step {y z : Node} (p : Reaches h x y) (e : Edge h y z) : Reaches h x z

theorem Reaches.keepsBelow {x y : Node} {m : Mark} (p : Reaches h x y)
    (lt : Before (label x) m) : Before (label y) m := by
  induction p with
  | stay => exact lt
  | step _ e ih => exact beforeTrans (strict e) ih

theorem firstShape {n : Nat} {x : Node} (p : Reaches h (.first n) x) :
    x = .first n ∨ ∃ t j, x = .tail n t j ∧ j ≤ work h n t := by
  induction p with
  | stay => exact .inl rfl
  | step _ e ih =>
    rcases ih with rfl | ⟨t,j,rfl,hj⟩
    · cases e with
      | reply _ t => exact .inr ⟨t,0,rfl,Nat.zero_le _⟩
    · cases e with
      | tick more => exact .inr ⟨t,j+1,rfl,more⟩

theorem secondShape {n t : Nat} {x : Node} (p : Reaches h (.tail n t 0) x) :
    ∃ j, x = .tail n t j ∧ j ≤ work h n t := by
  induction p with
  | stay => exact ⟨0,rfl,Nat.zero_le _⟩
  | step _ e ih =>
    obtain ⟨j,rfl,hj⟩ := ih
    cases e with
    | tick more => exact ⟨j+1,rfl,more⟩

theorem firstAbove {n i j : Nat} {x : Node} (p : Reaches h (.first n) x)
    (large : i+1 ≤ n) : Before (.pair i j) (label x) := by
  rcases firstShape p with rfl | ⟨t,k,rfl,_⟩ <;> simp [Before,label] <;> omega

theorem secondAbove {n t i j : Nat} {x : Node} (p : Reaches h (.tail n t 0) x)
    (old : Before (.pair i j) (label (.first n))) (large : j+1 ≤ t) :
    Before (.pair i j) (label x) := by
  obtain ⟨k,rfl,hk⟩ := secondShape p
  have := work_le h n t
  have := room t
  simp [Before,label] at old ⊢
  omega

theorem firstSeparated {a b : Nat} {x y : Node} (lt : a < b)
    (p : Reaches h (.first a) x) (q : Reaches h (.first b) y) :
    Before (label x) (label y) := by
  apply p.keepsBelow
  rcases firstShape q with rfl | ⟨t,j,rfl,hj⟩
  · simp [Before,label]
    omega
  · have := work_le h b t
    have := room t
    simp [Before,label]
    omega

theorem secondSeparated {a b n : Nat} {x y : Node} (lt : a < b)
    (p : Reaches h (.tail n a 0) x) (q : Reaches h (.tail n b 0) y) :
    Before (label x) (label y) := by
  apply p.keepsBelow
  obtain ⟨j,rfl,hj⟩ := secondShape q
  exact Or.inr ⟨rfl, gap lt (Nat.le_trans hj (work_le h n b))⟩

#print axioms beforeWF
#print axioms twice
#print axioms strict
#print axioms firstAbove
#print axioms secondAbove
#print axioms firstSeparated
#print axioms secondSeparated

end OrdinalProperties
