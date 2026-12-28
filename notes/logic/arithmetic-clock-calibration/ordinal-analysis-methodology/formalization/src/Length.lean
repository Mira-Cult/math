import Std

/-!
Search terms · controlled descent | omega squared | sharp length function |
lexicographic ranking | coefficient bound | extremal path

Path n s i j q starts at time s with label omega*i+j and stops just
before time q. Both coefficients are bounded at every time. The upper
proof uses a numerical potential, independently of the block argument.
-/

set_option autoImplicit false
set_option warningAsError true

namespace OrdinalProperties.Length

inductive Path (n : Nat) : Nat → Nat → Nat → Nat → Prop where
  | stop {s i j : Nat} (left : i ≤ n+s) (right : j ≤ n+s) : Path n s i j (s+1)
  | step {s i j k l q : Nat} (left : i ≤ n+s) (right : j ≤ n+s)
      (drops : k < i ∨ k = i ∧ l < j) (tail : Path n (s+1) k l q) :
      Path n s i j q

def potential (n s i j : Nat) := (n+s+j+2) * 2^i

variable {n s i j k l q : Nat}

theorem allowed (p : Path n s i j q) : i ≤ n+s ∧ j ≤ n+s := by
  cases p <;> constructor <;> assumption

theorem monotonePow {a b : Nat} (ab : a ≤ b) : 2^a ≤ 2^b := by
  induction ab with
  | refl => exact Nat.le_refl _
  | step _ h => rw [Nat.pow_succ]; omega

theorem stepBound (e : k < i ∨ k = i ∧ l < j) (hl : l ≤ n+(s+1)) :
    potential n (s+1) k l ≤ potential n s i j := by
  unfold potential
  rcases e with hk | ⟨rfl, hj⟩
  · calc
      _ ≤ ((n+s+j+2)*2) * 2^k := Nat.mul_le_mul_right _ (by omega)
      _ = (n+s+j+2) * 2^(k+1) := by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (2^k)]
      _ ≤ _ := Nat.mul_le_mul_left _ (monotonePow hk)
  · exact Nat.mul_le_mul_right _ (by omega)

theorem upper (p : Path n s i j q) : q + n + 1 ≤ potential n s i j := by
  induction p with
  | @stop s i j _ _ =>
    have h := Nat.mul_le_mul_left (n+s+j+2) (monotonePow (Nat.zero_le i))
    simp only [Nat.pow_zero, Nat.mul_one] at h
    unfold potential
    omega
  | step _ _ drops tail ih =>
    exact Nat.le_trans ih (stepBound drops (allowed tail).2)

theorem attain (n i j s : Nat) (hi : i ≤ n+s) (hj : j ≤ n+s) :
    ∃ q, Path n s i j q ∧ q + n + 1 = potential n s i j := by
  cases j with
  | succ j =>
    obtain ⟨q, p, e⟩ := attain n i j (s+1) (by omega) (by omega)
    refine ⟨q, .step hi hj (Or.inr ⟨rfl, Nat.lt_succ_self _⟩) p, ?_⟩
    rw [e]
    unfold potential
    rw [show n+(s+1)+j+2 = n+s+(j+1)+2 by omega]
  | zero =>
    cases i with
    | zero =>
      refine ⟨_, .stop hi hj, ?_⟩
      simp only [potential, Nat.pow_zero, Nat.mul_one]
      omega
    | succ i =>
      obtain ⟨q, p, e⟩ := attain n i (n+(s+1)) (s+1) (by omega) (by omega)
      refine ⟨q, .step hi hj (Or.inl (Nat.lt_succ_self _)) p, ?_⟩
      rw [e]
      unfold potential
      rw [show n+(s+1)+(n+(s+1))+2 = (n+s+0+2)*2 by omega,
          Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (2^i)]
termination_by (i,j)


def bound (n : Nat) := (n+1) * (2^(n+1)-1)

theorem identity (n : Nat) : bound n + n + 1 = potential n 0 n n := by
  have one : 1 ≤ 2^(n+1) := monotonePow (Nat.zero_le _)
  unfold bound potential
  calc
    _ = (n+1) * ((2^(n+1)-1)+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ = (n+1) * 2^(n+1) := by rw [Nat.sub_add_cancel one]
    _ = _ := by
      rw [Nat.pow_succ, Nat.mul_comm (2^n) 2, ← Nat.mul_assoc]
      rw [show (n+1)*2 = n+0+n+2 by omega]

theorem sharp (n : Nat) :
    (∀ i j q, Path n 0 i j q → q ≤ bound n) ∧ Path n 0 n n (bound n) := by
  constructor
  · intro i j q p
    obtain ⟨hi,hj⟩ := allowed p
    have cap : potential n 0 i j ≤ potential n 0 n n := by
      unfold potential
      apply Nat.le_trans (Nat.mul_le_mul_left _ (monotonePow (by omega : i ≤ n)))
      exact Nat.mul_le_mul_right _ (by omega)
    have := Nat.le_trans (upper p) cap
    rw [← identity] at this
    omega
  · obtain ⟨t,p,e⟩ := attain n n n 0 (by omega) (by omega)
    rw [← identity] at e
    have eq : t = bound n := by omega
    exact eq ▸ p

#print axioms upper
#print axioms attain
#print axioms sharp

end OrdinalProperties.Length
