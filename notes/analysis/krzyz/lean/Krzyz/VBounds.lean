module

public import Krzyz.Radial
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Radial bounds for the model contour

We prove the three estimates in (3) of the Abel argument and the sine
comparison on the first half period. On the ray through π the integral
of the nonnegative radial majorant is known exactly at radius one.
Monotonicity and the chord inequality for the quotient bound its value
at smaller radii.
-/

open Set MeasureTheory Real
open Complex (I)

@[expose] public section
noncomputable section
namespace Krzyz.Abel

variable {X : ℂ → ℂ}

private lemma radius_mem (y : ℝ) (hy : 0 ≤ y) : exp (-y) ∈ Ioc (0 : ℝ) 1 :=
  ⟨exp_pos _, exp_le_one_iff.mpr (neg_nonpos.mpr hy)⟩

private lemma radius_product {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : r * t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hr.1 ht.1, (mul_le_of_le_one_left ht.1 hr.2).trans ht.2⟩

private lemma radial_upper {q : ℂ} (hq : 0 ≤ q.im) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : 0 ≤ (radial q t).im := by
  rw [radial, Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re]
  exact sub_nonneg.mpr ((log_nonpos ht.1.le ht.2).trans hq)

private lemma radius_radial (q : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖z (radial q t)‖ = exp (-q.im) * t := by
  rw [z, Complex.norm_exp, Complex.I_mul_re, radial, Complex.sub_im,
    Complex.mul_I_im, Complex.ofReal_re, neg_sub, sub_eq_add_neg,
    add_comm, exp_add, exp_log ht]

private lemma pi_radial (y : ℝ) {t : ℝ} (ht : 0 < t) :
    radial ((π : ℂ) + y * I) t = radial (π : ℂ) (exp (-y) * t) := by
  rw [radial, radial, log_mul (exp_pos _).ne' ht.ne', log_exp,
    Complex.ofReal_add, Complex.ofReal_neg]
  ring

private lemma z_pi_height (y : ℝ) :
    z ((π : ℂ) + y * I) = -(exp (-y) : ℂ) := by
  rw [z, mul_add, mul_comm I (π : ℂ), ← mul_assoc, mul_comm I (y : ℂ),
    mul_assoc, Complex.I_mul_I, mul_neg_one, Complex.exp_add,
    Complex.exp_pi_mul_I, Complex.ofReal_exp, Complex.ofReal_neg, neg_one_mul]

private lemma upper_height (x y : ℝ) (hy : 0 ≤ y) :
    0 ≤ ((x : ℂ) + y * I).im := by simp [hy]

section Ray

variable
    (hv : ∀ q : ℂ, 0 ≤ q.im → v X q = (Real.exp 1 : ℂ) / 2 * z q +
      ∫ t in (0 : ℝ)..1, w X (radial q t))
    (hwπ : ∀ t ∈ Ioc (0 : ℝ) 1, w X (radial (π : ℂ) t) = -(U X t : ℂ))

include hv hwπ in
private lemma v_pi_height (y : ℝ) (hy : 0 ≤ y) :
    v X ((π : ℂ) + y * I) =
      -↑(exp 1 / 2 * exp (-y) + ∫ t in (0 : ℝ)..1, U X (exp (-y) * t)) := by
  have heq : (∫ t in (0 : ℝ)..1, w X (radial ((π : ℂ) + y * I) t)) =
      ∫ t in (0 : ℝ)..1, -(U X (exp (-y) * t) : ℂ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    dsimp only
    rw [pi_radial y ht.1]
    have hr := radius_mem y hy
    exact hwπ _ ⟨mul_pos hr.1 ht.1, (mul_le_of_le_one_left ht.1.le hr.2).trans ht.2.le⟩
  rw [hv _ (upper_height π y hy), z_pi_height, heq,
    intervalIntegral.integral_neg, intervalIntegral.integral_ofReal,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

include hv hwπ in
private lemma integral_U (hX : ModelInverse X) :
    (∫ t in (0 : ℝ)..1, U X t) = exp 1 / 2 - 1 := by
  have heq := v_pi_height hv hwπ 0 le_rfl
  simp only [Complex.ofReal_zero, zero_mul, add_zero, neg_zero, exp_zero, mul_one,
    one_mul, v, V, hX.pi, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    sin_pi, cos_pi, Complex.ofReal_neg, Complex.ofReal_one, zero_sub] at heq
  have hr := congrArg Complex.re heq
  simp only [mul_neg_one, neg_neg, Complex.I_mul_re, Complex.sub_im,
    Complex.I_mul_im, Complex.I_im, Complex.ofReal_re, Complex.neg_re] at hr
  linarith

end Ray

private lemma radial_U_integrable (hc : ContinuousOn (U X) (Icc 0 1))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t => U X (r * t)) volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    (hc.comp (continuousOn_id.const_mul r) (fun _ ht => radius_product hr ht))

private lemma radial_U_lower (hU0 : U X 0 = 0)
    (hc : ContinuousOn (U X) (Icc 0 1))
    (hm : MonotoneOn (fun r => quotient (U X r)) (Icc 0 1))
    (hid : ∀ r ∈ Icc (0 : ℝ) 1, U X r = r * quotient (U X r))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    C * r ≤ exp 1 / 2 * r + ∫ t in (0 : ℝ)..1, U X (r * t) := by
  have hstep : ∀ t ∈ Icc (0 : ℝ) 1, r * exp (-1) * t ≤ U X (r * t) := by
    intro t ht
    have hrt := radius_product hr ht
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h := hm h0 hrt hrt.1
    simp only [hU0, quotient, zero_sub, add_zero, div_one] at h
    rw [hid _ hrt, mul_right_comm]
    exact mul_le_mul_of_nonneg_left h hrt.1
  have hi : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have hle := intervalIntegral.integral_mono_on zero_le_one
    (hi.const_mul (r * exp (-1))) (radial_U_integrable hc hr) hstep
  rw [intervalIntegral.integral_const_mul, integral_id] at hle
  rw [C, cosh_eq]
  linarith

private lemma radial_U_upper (hU0 : U X 0 = 0)
    (hc : ContinuousOn (U X) (Icc 0 1))
    (hcv : ConvexOn ℝ (Icc 0 1) (fun r => quotient (U X r)))
    (hid : ∀ r ∈ Icc (0 : ℝ) 1, U X r = r * quotient (U X r))
    (h1 : (∫ t in (0 : ℝ)..1, U X t) = exp 1 / 2 - 1)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    exp 1 / 2 * r + (∫ t in (0 : ℝ)..1, U X (r * t)) ≤
      C * r + (exp 1 - 1 - C) * r ^ 2 := by
  have hstep : ∀ t ∈ Icc (0 : ℝ) 1,
      U X (r * t) ≤ r * (1 - r) * exp (-1) * t + r ^ 2 * U X t := by
    intro t ht
    have hrt := radius_product hr ht
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h := hcv.2 h0 ht (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)
    simp only [smul_eq_mul, mul_zero, zero_add, hU0, quotient,
      zero_sub, add_zero, div_one] at h
    rw [hid _ hrt]
    refine (mul_le_mul_of_nonneg_left h hrt.1).trans_eq ?_
    conv_rhs => rw [hid _ ht, quotient]
    ring
  have hi : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have ha := hi.const_mul (r * (1 - r) * exp (-1))
  have hb := (hc.intervalIntegrable_of_Icc zero_le_one (μ := volume)).const_mul (r ^ 2)
  have hle := intervalIntegral.integral_mono_on zero_le_one
    (radial_U_integrable hc hr) (ha.add hb) hstep
  rw [intervalIntegral.integral_add ha hb, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, h1] at hle
  rw [C, cosh_eq]
  linarith

/-- The norm bound with two exponential terms and the one-sided estimates on the ray through π. -/
theorem bounds_V (hX : ModelInverse X)
    (hv : ∀ q : ℂ, 0 ≤ q.im → v X q = (Real.exp 1 : ℂ) / 2 * z q +
      ∫ t in (0 : ℝ)..1, w X (radial q t))
    (hw : ∀ q : ℂ, 0 ≤ q.im → ‖w X q‖ ≤ U X ‖z q‖)
    (hwπ : ∀ t ∈ Ioc (0 : ℝ) 1, w X (radial (π : ℂ) t) = -(U X t : ℂ))
    (hU0 : U X 0 = 0)
    (hc : ContinuousOn (U X) (Icc 0 1))
    (hm : MonotoneOn (fun r => quotient (U X r)) (Icc 0 1))
    (hcv : ConvexOn ℝ (Icc 0 1) (fun r => quotient (U X r)))
    (hid : ∀ r ∈ Icc (0 : ℝ) 1, U X r = r * quotient (U X r)) :
    Bounds (V X) := by
  constructor
  · intro x y hy
    let q : ℂ := (x : ℂ) + y * I
    have hq : 0 ≤ q.im := upper_height x y hy
    have him : q.im = y := by simp [q]
    have hr : exp (-y) ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (radius_mem y hy)
    have hnorm : ‖(exp 1 : ℂ) / 2 * z q‖ = exp 1 / 2 * exp (-y) := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le,
        z, Complex.norm_exp, Complex.I_mul_re, him]
      simp
    have hle : ‖∫ t in (0 : ℝ)..1, w X (radial q t)‖ ≤
        ∫ t in (0 : ℝ)..1, U X (exp (-y) * t) := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
        (radial_U_integrable hc hr)
      apply Filter.Eventually.of_forall
      intro t ht
      have h := hw _ (radial_upper hq ht)
      rw [radius_radial q ht.1, him] at h
      exact h
    have he : exp (-2 * y) = exp (-y) ^ 2 := by
      rw [sq, ← exp_add]
      congr 1
      ring
    change ‖V X q‖ ≤ majorant y
    have hV : ‖V X q‖ = ‖v X q‖ := by rw [v, norm_mul, Complex.norm_I, one_mul]
    rw [hV, hv _ hq, majorant, he]
    exact (norm_add_le _ _).trans ((add_le_add hnorm.le hle).trans
      (radial_U_upper hU0 hc hcv hid (integral_U hv hwπ hX) hr))
  · intro y hy
    have h := congrArg Complex.im (v_pi_height hv hwπ y hy)
    simpa only [v, Complex.I_mul_im, Complex.neg_im, Complex.ofReal_im, neg_zero] using h
  · intro y hy
    have h := congrArg Complex.re (v_pi_height hv hwπ y hy)
    simp only [v, Complex.I_mul_re, Complex.neg_re, Complex.ofReal_re, neg_inj] at h
    rw [h]
    exact radial_U_lower hU0 hc hm hid (Ioc_subset_Icc_self (radius_mem y hy))

/-- The imaginary part of the radial integral is nonnegative on the upper semicircle. -/
theorem sin_re_lower
    (hv : ∀ q : ℂ, 0 ≤ q.im → v X q = (Real.exp 1 : ℂ) / 2 * z q +
      ∫ t in (0 : ℝ)..1, w X (radial q t))
    (hint : ∀ q : ℂ, 0 ≤ q.im →
      IntervalIntegrable (fun t : ℝ => w X (radial q t)) volume 0 1)
    (hwim : ∀ t ∈ Icc (0 : ℝ) π, ∀ r ∈ Ioc (0 : ℝ) 1,
      0 ≤ (w X (radial t r)).im) :
    ∀ t ∈ Icc (0 : ℝ) π, exp 1 / 2 * sin t ≤ (Complex.sin (X t)).re := by
  intro t ht
  have ht0 : 0 ≤ (t : ℂ).im := by simp
  have hn : 0 ≤ (∫ r in (0 : ℝ)..1, w X (radial t r)).im := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hcomm : (∫ r in Ioc (0 : ℝ) 1, (w X (radial t r)).im) =
        (∫ r in Ioc (0 : ℝ) 1, w X (radial t r)).im := integral_im (hint t ht0).1
    rw [← hcomm]
    apply integral_nonneg_of_ae
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall
      (fun r hr => hwim t ht r hr))
  have hvim : (v X t).im = (Complex.sin (X t)).re := by
    rw [v, Complex.I_mul_im, V, Complex.sub_re, Complex.sub_re,
      ← Complex.ofReal_cos, mul_assoc, ← Complex.ofReal_mul, Complex.I_mul_re,
      Complex.ofReal_im, neg_zero, sub_zero, Complex.I_re, sub_zero]
  have hz : ((exp 1 : ℂ) / 2 * z t).im = exp 1 / 2 * sin t := by
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_div, Complex.mul_im,
      Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re, z, Complex.exp_im,
      Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_im, neg_zero, exp_zero,
      one_mul, Complex.ofReal_re]
  rw [← hvim, hv t ht0, Complex.add_im, hz]
  exact le_add_of_nonneg_right hn

end Krzyz.Abel
