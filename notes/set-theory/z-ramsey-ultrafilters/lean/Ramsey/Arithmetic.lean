module

public import Mathlib.Data.Nat.ModEq

/-!
# A two-color test for convexity of residue classes

For a positive distance, inspect its lowest nonzero ternary digit.
The value at zero will not be used.
-/

@[expose] public section

namespace Ramsey

/-- True when the least nonzero ternary digit of a positive distance is one. -/
def ternary (d : ℕ) : Bool :=
  if 0 < d ∧ d % 3 = 0 then ternary (d / 3) else decide (d % 3 = 1)
termination_by d
decreasing_by omega

/-- Two positive gaps with the same color cannot cancel the first nonzero
ternary digit of their sum. -/
theorem dvd_left_of_ternary_eq {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hc : ternary d = ternary e) (k : ℕ) (hs : 3 ^ k ∣ d + e) :
    3 ^ k ∣ d := by
  induction k generalizing d e with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ'] at hs ⊢
    have hmod : (d + e) % 3 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_mul_right 3 _) hs)
    by_cases h : d % 3 = 0
    · have h' : e % 3 = 0 := by omega
      conv_lhs at hc => rw [ternary, ite_eq_left ⟨hd, h⟩]
      conv_rhs at hc => rw [ternary, ite_eq_left ⟨he, h'⟩]
      have hsum : 3 ^ k ∣ d / 3 + e / 3 := by
        apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 3 by decide)
        rw [show 3 * (d / 3 + e / 3) = d + e by omega]
        exact hs
      have hdiv := ih (d := d / 3) (e := e / 3) (by omega) (by omega) hc hsum
      exact dvd_trans (Nat.mul_dvd_mul_left 3 hdiv)
        (dvd_of_eq (show 3 * (d / 3) = d by omega))
    · have h' : e % 3 ≠ 0 := by omega
      conv_lhs at hc => rw [ternary, ite_eq_right (by simp [h])]
      conv_rhs at hc => rw [ternary, ite_eq_right (by simp [h'])]
      by_cases hone : d % 3 = 1
      · have htwo : e % 3 ≠ 1 := by omega
        simp [hone, htwo] at hc
      · have htwo : e % 3 = 1 := by omega
        simp [hone, htwo] at hc

/-- On a ternary-homogeneous set, every congruence class modulo a power
of three is convex in the induced order. -/
theorem modEq_of_ternary_eq {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (hc : ternary (b - a) = ternary (c - b)) {k : ℕ}
    (hac : a ≡ c [MOD 3 ^ k]) : a ≡ b [MOD 3 ^ k] := by
  apply (Nat.modEq_iff_dvd' hab.le).mpr
  apply dvd_left_of_ternary_eq (by omega) (by omega) hc k
  rw [show b - a + (c - b) = c - a by omega]
  exact (Nat.modEq_iff_dvd' (hab.trans hbc).le).mp hac

end Ramsey
