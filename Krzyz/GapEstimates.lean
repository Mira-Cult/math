module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Numerical bounds near a model gap in §5

For the height comparison one only needs an upper bound on the displacement
from x to q. For the real root ξ, comparing the cotangent to its elementary
upper bound gives a quadratic inequality on the whole relevant range.
-/

open Set Real
@[expose] public section
noncomputable section
namespace Krzyz.Gap

variable {x y ξ q : ℝ}

/-- Doubling the angle in a lower bound for sin(5/8) gives the cosine bound. -/
lemma cos_five_fourths_lt : cos (5 / 4) < exp (-1) := by
  have hs : 7 / 12 < sin (5 / 8) := by
    linarith [sin_gt_sub_cube (show (0 : ℝ) < 5 / 8 by norm_num)]
  have hc : cos (5 / 4) < 1 / 3 := by
    rw [show (5 / 4 : ℝ) = 2 * (5 / 8) by norm_num, cos_two_mul_eq_one_sub]
    nlinarith [sq_nonneg (sin (5 / 8) - 7 / 12)]
  rw [exp_neg, ← one_div]
  exact hc.trans (one_div_lt_one_div_of_lt (exp_pos 1) exp_one_lt_three)

/-- A point within 3/10 of the right model endpoint has x > 5/4
since the displacement y sin(x) / sinh(y) is at most one. -/
theorem cos_lt_of_near_end (hx : x ∈ Icc 0 (π / 2)) (hy : 0 < y)
    (hq : 1 + π / 2 - 3 / 10 ≤ x + y * sin x / sinh y) :
    cos x < exp (-1) := by
  have hs : y * sin x / sinh y ≤ 1 := by
    rw [div_le_one (sinh_pos_iff.mpr hy)]
    exact (mul_le_of_le_one_right hy.le (sin_le_one x)).trans (self_le_sinh_iff.mpr hy.le)
  have hxl : 5 / 4 < x := by linarith [pi_gt_d2]
  have hxr : x ≤ π := by linarith [hx.2, pi_pos]
  exact (cos_lt_cos_of_nonneg_of_le_pi (by norm_num) hxr hxl).trans cos_five_fourths_lt

/-- The exact algebraic margin at height one is positive since e² > 7. -/
theorem height_one_margin : 3 / 7 < 1 - exp (-1) * cosh 1 := by
  have he : 8 / 3 < exp 1 := by linarith [exp_one_gt_d9]
  have he' : 7 < exp 1 ^ 2 := by nlinarith
  have he0 := exp_pos 1
  rw [cosh_eq, exp_neg]
  field_simp
  linarith

/-- When both height and cosine are bounded by the height-one values,
the derivative contribution from the primary branch exceeds 3/7. -/
theorem primary_margin (hy : y ∈ Icc 0 1) (hx : cos x ≤ exp (-1)) :
    3 / 7 < 1 - cos x * cosh y := by
  have hcy : cosh y ≤ cosh 1 := cosh_le_cosh.mpr (by
    rw [abs_of_nonneg hy.1, abs_one]; exact hy.2)
  exact height_one_margin.trans_le
    (sub_le_sub_left (mul_le_mul hx hcy (cosh_pos _).le (exp_pos _).le) _)

/-- For q ≥ π the real branch solving q = ξ + cot(ξ / 2)
in the first quadrant lies below 9/10. -/
theorem root_lt (hξ : ξ ∈ Ioo 0 (π / 2)) (hq : π ≤ q)
    (he : q = ξ + cot (ξ / 2)) : ξ < 9 / 10 := by
  have h0 := hξ.1
  have ht := lt_tan (half_pos h0) (show ξ / 2 < π / 2 by linarith [hξ.2, pi_pos])
  have hcot : cot (ξ / 2) < 2 / ξ := by
    rw [← tan_inv_eq_cot, show 2 / ξ = (ξ / 2)⁻¹ by field_simp]
    exact (inv_lt_inv₀ ((half_pos h0).trans ht) (half_pos h0)).mpr ht
  by_contra! hge
  have hupper : ξ ≤ 20 / 9 := by linarith [hξ.2, pi_lt_four]
  have hb : ξ + 2 / ξ ≤ 9 / 10 + 20 / 9 := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr hupper)]
  linarith [pi_gt_d2]

/-- The contribution from the real branch is bounded by ξ²/2. -/
theorem real_margin (hξ : ξ ∈ Ioo 0 (π / 2)) (hq : π ≤ q)
    (he : q = ξ + cot (ξ / 2)) : 1 - cos ξ < 81 / 200 := by
  have hb := root_lt hξ hq he
  have hs : 0 < sin (ξ / 2) :=
    sin_pos_of_pos_of_lt_pi (half_pos hξ.1) (by linarith [hξ.2, pi_pos])
  have hs' : sin (ξ / 2) < 9 / 20 := by linarith [sin_lt (half_pos hξ.1)]
  have hc := cos_two_mul_eq_one_sub (ξ / 2)
  rw [show 2 * (ξ / 2) = ξ by ring] at hc
  nlinarith

/-- Positivity from the two margins in the short overlap. -/
theorem slope_of_margins (hp : 3 / 7 < 1 - cos x * cosh y)
    (hr : 1 - cos ξ < 81 / 200) :
    0 < (1 - cos x * cosh y) / exp 1 - (1 - cos ξ) / exp 1 :=
  sub_pos.mpr (div_lt_div_of_pos_right (by linarith) (exp_pos _))

/-- In the open gap only the sign of cos ξ is needed. -/
theorem slope_in_gap {A : ℝ} (ha : 1 / exp 1 ≤ A) (hξ : ξ ∈ Ioo 0 (π / 2)) :
    0 < A - (1 - cos ξ) / exp 1 := by
  have hc := cos_pos_of_mem_Ioo (show ξ ∈ Ioo (-(π / 2)) (π / 2) from
    ⟨by linarith [hξ.1, pi_pos], hξ.2⟩)
  exact sub_pos.mpr ((div_lt_div_of_pos_right (sub_lt_self 1 hc) (exp_pos _)).trans_le ha)

end Krzyz.Gap
