module

public import Krzyz.AbelData
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerical lower bounds in the Abel contour estimate

The positive contributions in the contour argument use a logarithmic
closed form at two values of b. We only assume that identity for the
bounds on F. All decimals below are exact rationals. Comparisons of
logarithms are reduced to estimates on the exponential series.
-/

open Real
open Krzyz.Profile (R R_pos)
@[expose] public section
noncomputable section
namespace Krzyz.Abel

private lemma exp_two_upper : exp 2 < 7.38906 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
  exact (mul_self_lt_mul_self (exp_pos 1).le exp_one_lt_d9).trans (by norm_num)

/-- Lower comparison for the first logarithm at 2π. -/
private lemma exp_lower_arg_two_pi :
    exp (0.8813 * 2) < (1 + 0.7071) / (1 - 0.7071) := by
  rw [show (0.8813 : ℝ) * 2 = 2 - 0.2374 by norm_num, exp_sub, div_lt_iff₀ (exp_pos _)]
  refine exp_two_upper.trans_le ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_exp_of_nonneg (x := 0.2374) (by norm_num) 5) (by norm_num))
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Upper comparison for the second logarithm at 2π. -/
private lemma exp_upper_arg_two_pi :
    (1 + 0.5528) / (1 - 0.5528) < exp (0.6225 * 2) := by
  rw [show (0.6225 : ℝ) * 2 = 1 + 0.245 by norm_num, exp_add]
  refine lt_of_lt_of_le ?_ (mul_le_mul exp_one_gt_d9.le
    (sum_le_exp_of_nonneg (x := 0.245) (by norm_num) 5) (by positivity) (exp_pos _).le)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Lower comparison for the first logarithm at 7.5. -/
private lemma exp_lower_arg_75 :
    exp (1.0016 * 2) < (1 + 0.7623) / (1 - 0.7623) := by
  rw [show (1.0016 : ℝ) * 2 = 2 + 0.0032 by norm_num, exp_add]
  refine lt_of_le_of_lt (mul_le_mul exp_two_upper.le
    (exp_bound_div_one_sub_of_interval (x := 0.0032) (by norm_num) (by norm_num))
    (exp_pos _).le (by norm_num)) ?_
  norm_num

/-- Upper comparison for the second logarithm at 7.5. -/
private lemma exp_upper_arg_75 :
    (1 + 0.61564) / (1 - 0.61564) < exp (0.7180 * 2) := by
  rw [show (0.7180 : ℝ) * 2 = 1 + 0.436 by norm_num, exp_add]
  refine lt_of_lt_of_le ?_ (mul_le_mul exp_one_gt_d9.le
    (sum_le_exp_of_nonneg (x := 0.436) (by norm_num) 6) (by positivity) (exp_pos _).le)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma lower_term {x b u c d : ℝ} (hc : 0 ≤ c)
    (hxu : u ≤ √x) (hx : √x < 1) (hb : 0 < b) (hd : √b ≤ d)
    (he : exp (c * 2) < (1 + u) / (1 - u)) :
    c / d < log ((1 + √x) / (1 - √x)) / 2 / √b := by
  have hx' := sub_pos.mpr hx
  have h : c < log ((1 + √x) / (1 - √x)) / 2 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), lt_log_iff_exp_lt (by positivity)]
    exact he.trans_le (div_le_div₀ (by positivity) (by linarith) hx' (by linarith))
  exact div_lt_div₀ h hd (hc.trans h.le) (sqrt_pos_of_pos hb)

private lemma upper_term {x b v c d : ℝ} (hv : v < 1) (hc : 0 ≤ c)
    (hxv : √x ≤ v) (hd : 0 < d) (hb : d ≤ √b)
    (he : (1 + v) / (1 - v) < exp (c * 2)) :
    log ((1 + √x) / (1 - √x)) / 2 / √b < c / d := by
  have hx' := sub_pos.mpr (hxv.trans_lt hv)
  have h : log ((1 + √x) / (1 - √x)) / 2 < c := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), log_lt_iff_lt_exp (by positivity)]
    exact lt_of_le_of_lt (div_le_div₀ (by linarith [sqrt_nonneg x])
      (by linarith) (sub_pos.mpr hv) (by linarith)) he
  exact div_lt_div₀ h hb hc hd

section ClosedForm

variable (hF : ∀ {b : ℝ}, 2 * π ≤ b → F b = (b + 4) *
  (log ((1 + √(1 - π / b)) / (1 - √(1 - π / b))) / 2 / √b -
    log ((1 + √((b - π) / (b + 4))) / (1 - √((b - π) / (b + 4)))) / 2 / √(b + 4)))

include hF

/-- The explicit rational estimate before rounding down to 1.6. -/
theorem F_two_pi_numeric :
    10.28 * (0.8813 / 2.5067 - 0.6225 / 3.2067) < F (2 * π) := by
  have hu : 1 - π / (2 * π) = 1 / 2 := by field_simp; ring
  rw [hF le_rfl, hu, show 2 * π - π = π by ring]
  have hs : √(2 * π) ≤ 2.5067 := by
    rw [sqrt_le_iff]
    exact ⟨by norm_num, by linarith [pi_lt_d4]⟩
  have ht : 3.2067 ≤ √(2 * π + 4) := by
    rw [le_sqrt (by norm_num) (by positivity)]
    linarith [pi_gt_d4]
  have hv : √(π / (2 * π + 4)) ≤ 0.5528 := by
    rw [sqrt_le_iff, div_le_iff₀ (by positivity)]
    exact ⟨by norm_num, by linarith [pi_lt_d4]⟩
  have hx : 0.7071 ≤ √(1 / 2) := by
    rw [le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h₁ := lower_term (by norm_num) hx ((sqrt_lt' (by norm_num)).mpr (by norm_num))
    (by positivity) hs exp_lower_arg_two_pi
  have h₂ := upper_term (by norm_num) (by norm_num) hv (by norm_num) ht exp_upper_arg_two_pi
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (show 10.28 ≤ 2 * π + 4 by linarith [pi_gt_d2]) (by norm_num))
    (mul_lt_mul_of_pos_left (sub_lt_sub h₁ h₂) (by positivity))

theorem F_two_pi_gt : 1.6 < F (2 * π) :=
  lt_trans (by norm_num) (F_two_pi_numeric hF)

/-- The explicit rational estimate before rounding down to 1.76. -/
theorem F_75_numeric :
    11.5 * (1.0016 / 2.7387 - 0.7180 / 3.3911) < F 7.5 := by
  rw [hF (by linarith [pi_lt_d2]), show (7.5 : ℝ) + 4 = 11.5 by norm_num]
  have hs : √(7.5) ≤ 2.7387 := by rw [sqrt_le_iff]; norm_num
  have ht : 3.3911 ≤ √(11.5) := by
    rw [le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hv : √((7.5 - π) / 11.5) ≤ 0.61564 := by
    rw [sqrt_le_iff, div_le_iff₀ (by norm_num)]
    exact ⟨by norm_num, by linarith [pi_gt_d4]⟩
  have hπ : π / 7.5 ≤ 0.41888 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith [pi_lt_d4]
  have hx : 0.7623 ≤ √(1 - π / 7.5) := by
    rw [le_sqrt (by norm_num) (by linarith only [hπ])]
    linarith only [hπ]
  have hu : √(1 - π / 7.5) < 1 := by
    rw [sqrt_lt' (by norm_num)]
    linarith only [show 0 < π / 7.5 by positivity]
  have h₁ := lower_term (by norm_num) hx hu (by norm_num) hs exp_lower_arg_75
  have h₂ := upper_term (by norm_num) (by norm_num) hv (by norm_num) ht exp_upper_arg_75
  exact mul_lt_mul_of_pos_left (sub_lt_sub h₁ h₂) (by norm_num)

theorem F_75_gt : 1.76 < F 7.5 :=
  lt_trans (by norm_num) (F_75_numeric hF)

end ClosedForm

private lemma log_pi_div_R : 0.2 < log (π / R) := by
  rw [lt_log_iff_exp_lt (div_pos pi_pos R_pos)]
  refine lt_trans (b := 1.222) ?_ ?_
  · refine lt_of_le_of_lt (exp_bound' (by norm_num) (by norm_num) (n := 4) (by norm_num)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [lt_div_iff₀ R_pos, R]
    linarith [pi_gt_d4]

/-- A lower bound for the part on [R,π] and the correction on [π,2π].
This estimate does not require the closed form for F. -/
theorem positive_correction_gt :
    0.14 < 2 / √(π + 4) * (2 * log (π / R) - 1 + log 2) +
      2 / √(2 * π + 4) * (1 / R ^ 2 - 1 / (4 * π ^ 2)) := by
  have hs : 2 / 2.68 < 2 / √(π + 4) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    rw [sqrt_lt' (by norm_num)]
    linarith [pi_lt_d2]
  have ht : 2 / 3.21 < 2 / √(2 * π + 4) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    rw [sqrt_lt' (by norm_num)]
    linarith [pi_lt_d4]
  have hlog : 0.093 < 2 * log (π / R) - 1 + log 2 := by
    linarith [log_pi_div_R, log_two_gt_d9]
  have hR : R ^ 2 < 2.571 ^ 2 := by
    rw [sq, sq]
    exact mul_self_lt_mul_self R_pos.le (by unfold R; linarith [pi_lt_d4])
  have hπ : 4 * 3.14 ^ 2 < 4 * π ^ 2 := by
    rw [sq, sq]
    exact mul_lt_mul_of_pos_left (mul_self_lt_mul_self (by norm_num) pi_gt_d2) (by norm_num)
  have hcorr : 0.125 < 1 / R ^ 2 - 1 / (4 * π ^ 2) := by
    exact lt_trans (by norm_num) (sub_lt_sub
      (one_div_lt_one_div_of_lt (pow_pos R_pos 2) hR)
      (one_div_lt_one_div_of_lt (by norm_num) hπ))
  exact lt_trans (by norm_num) (add_lt_add
    (mul_lt_mul hs hlog.le (by norm_num) (by positivity))
    (mul_lt_mul ht hcorr.le (by norm_num) (by positivity)))

end Krzyz.Abel
