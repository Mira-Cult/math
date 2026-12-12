module

public import Krzyz.AbelData
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Upper bound for the Abel ray at its right endpoint

The linear factor of the kernel has modulus at most one on this ray.
The remaining Laplace integrals have parameter one half and are
evaluated by the Gamma integral.
-/

open Set MeasureTheory Real

@[expose] public section

noncomputable section
namespace Krzyz.Abel

private lemma laplace_half {c : ℝ} (hc : 0 < c) :
    (∫ y in Ioi (0 : ℝ), exp (-(c * y)) / √y) = √π / √c := by
  calc
    _ = ∫ y in Ioi (0 : ℝ), y ^ ((1 : ℝ) / 2 - 1) * exp (-(c * y)) := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro y hy
      dsimp only
      rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num,
        Real.rpow_neg (mem_Ioi.mp hy).le, ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm]
    _ = _ := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hc, Real.Gamma_one_half_eq,
        ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
      ring

private lemma integrable_laplace_half {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ => exp (-(c * y)) / √y) (Ioi 0) := by
  by_contra hn
  have hz := (integral_undef hn).symm.trans (laplace_half hc)
  exact (div_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr hc)).ne hz

private lemma majorant_div_sqrt (y : ℝ) :
    majorant y / √y = C * (exp (-(1 * y)) / √y) +
      (exp 1 - 1 - C) * (exp (-(2 * y)) / √y) := by
  rw [majorant, add_div, mul_div_assoc, mul_div_assoc, one_mul, neg_mul]

theorem integrable_majorant_div_sqrt :
    IntegrableOn (fun y : ℝ => majorant y / √y) (Ioi 0) := by
  simp_rw [majorant_div_sqrt]
  exact ((integrable_laplace_half zero_lt_one).integrable.const_mul C).add
    ((integrable_laplace_half zero_lt_two).integrable.const_mul (exp 1 - 1 - C))

theorem integral_majorant_div_sqrt :
    (∫ y in Ioi (0 : ℝ), majorant y / √y) = √π * (C + (exp 1 - 1 - C) / √2) := by
  simp_rw [majorant_div_sqrt]
  rw [integral_add ((integrable_laplace_half zero_lt_one).integrable.const_mul C)
    ((integrable_laplace_half zero_lt_two).integrable.const_mul (exp 1 - 1 - C)),
    integral_const_mul, integral_const_mul, laplace_half zero_lt_one,
    laplace_half zero_lt_two, Real.sqrt_one]
  ring

private lemma majorant_mass_lt : √π * (C + (exp 1 - 1 - C) / √2) < 2.96 := by
  have hp : √π ≤ 1.773 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, Real.pi_lt_d4.le.trans (by norm_num)⟩
  have ht : (1.414 : ℝ) ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hc : C ≤ 1.544 := by
    rw [C, cosh_eq]
    linarith only [exp_one_lt_d9, exp_neg_one_lt_d9]
  have hd : exp 1 - 1 - C ≤ 0.176 := by
    rw [C, cosh_eq]
    linarith only [exp_one_lt_d9, exp_neg_one_gt_d9]
  have hdiv : (exp 1 - 1 - C) / √2 ≤ 0.176 / 1.414 :=
    div_le_div₀ (by norm_num) hd (by norm_num) ht
  calc
    _ ≤ √π * (1.544 + 0.176 / 1.414) :=
      mul_le_mul_of_nonneg_left (add_le_add hc hdiv) (Real.sqrt_nonneg _)
    _ ≤ 1.773 * (1.544 + 0.176 / 1.414) :=
      mul_le_mul_of_nonneg_right hp (by norm_num)
    _ < 2.96 := by norm_num

/-- Every point above the endpoint has a linear denominator at least
as large in norm as the numerator, even for negative endpoints. -/
theorem norm_kernel_self_le (b : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ‖kernel b ((b : ℂ) + y * Complex.I)‖ ≤ 1 / √y := by
  have h : ‖(b : ℂ) + 4‖ ≤ ‖(b : ℂ) + y * Complex.I + 4‖ := by
    rw [show (b : ℂ) + 4 = ((b + 4 : ℝ) : ℂ) by simp, Complex.norm_real, Real.norm_eq_abs]
    simpa using Complex.abs_re_le_norm ((b : ℂ) + y * Complex.I + 4)
  have hs : ‖((b : ℂ) - ((b : ℂ) + y * Complex.I)) ^ (1 / 2 : ℂ)‖ = √y := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_real, ← Real.sqrt_eq_rpow, sub_add_cancel_left,
      norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hy]
  rw [kernel, norm_div, norm_mul, hs, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right (div_le_one_of_le₀ h (norm_nonneg _)) (Real.sqrt_nonneg _)

/-- The bound holds for every real endpoint. Only the norm estimate in
`Bounds` is used. -/
theorem norm_ray_self_lt {V : ℂ → ℂ} (hv : Bounds V) (b : ℝ) :
    ‖ray V b b‖ < 2.96 := by
  refine lt_of_le_of_lt (b := ∫ y in Ioi (0 : ℝ), majorant y / √y) ?_
    (integral_majorant_div_sqrt.trans_lt majorant_mass_lt)
  apply norm_integral_le_of_norm_le integrable_majorant_div_sqrt.integrable
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
  have hm := hv.norm b y (mem_Ioi.mp hy).le
  rw [norm_mul, Complex.norm_I, mul_one, norm_mul]
  exact (mul_le_mul hm (norm_kernel_self_le b (mem_Ioi.mp hy).le)
    (norm_nonneg _) ((norm_nonneg _).trans hm)).trans_eq (by rw [← mul_div_assoc, mul_one])

theorem re_ray_self_lt {V : ℂ → ℂ} (hv : Bounds V) (b : ℝ) :
    (ray V b b).re < 2.96 :=
  (Complex.re_le_norm _).trans_lt (norm_ray_self_lt hv b)

end Krzyz.Abel
