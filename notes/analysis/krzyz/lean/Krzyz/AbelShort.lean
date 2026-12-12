module

public import Krzyz.AbelData
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The first part of the next period

For `2π ≤ b ≤ 15/2`, the half-period preceding `2π` contributes more than
two to the integral of `-p k`. The loss after `2π` is less than `31/10`.
We keep the endpoint singularity in the integrable factor `1 / √(b - t)`.
-/

open Set Real MeasureTheory intervalIntegral
@[expose] public section
noncomputable section
namespace Krzyz.Abel

variable {p : ℝ → ℝ} {a b d : ℝ}

/-- The upper tangent estimate needed on the short final interval. -/
theorem upper_of_deriv_le (hc : Continuous p) (ho : Function.Odd p)
    (hd : DifferentiableOn ℝ p (Ioo 0 π)) (hbound : ∀ t ∈ Ioo 0 π, deriv p t ≤ 3 / 2) :
    ∀ t ∈ Icc 0 π, p t ≤ 3 / 2 * t := by
  have hz : p 0 = 0 := by
    have he := ho 0
    rw [neg_zero] at he
    linarith
  intro t ht
  rcases ht.1.eq_or_lt with he | ht0
  · simp [← he, hz]
  have hsub : Ioo 0 t ⊆ Ioo 0 π := Ioo_subset_Ioo le_rfl ht.2
  obtain ⟨u, hu, hu'⟩ := exists_deriv_eq_slope p ht0 hc.continuousOn (hd.mono hsub)
  have h := hbound u (hsub hu)
  rwa [hu', hz, sub_zero, sub_zero, div_le_iff₀ ht0] at h

private theorem integrable_div_sqrt_sub {f : ℝ → ℝ}
    (had : a ≤ d) (hdb : d ≤ b) (hf : ContinuousOn f (Icc a d)) :
    IntervalIntegrable (fun t => f t / √(b - t)) volume a d := by
  have hi := (intervalIntegrable_rpow' (a := b - a) (b := b - d)
    (show -1 < -(1 / 2 : ℝ) by norm_num)).comp_sub_left b
  simp only [sub_sub_cancel] at hi
  have hf' : ContinuousOn f (uIcc a d) := by rwa [uIcc_of_le had]
  refine IntervalIntegrable.congr ?_ (hi.continuousOn_mul hf')
  intro t ht
  rw [uIoc_of_le had] at ht
  simp only [rpow_neg (sub_nonneg.mpr (ht.2.trans hdb)), sqrt_eq_rpow, div_eq_mul_inv]

private theorem integrable_mul_k (hc : Continuous p) (ha : 0 ≤ a) (had : a ≤ d) (hdb : d ≤ b) :
    IntervalIntegrable (fun t => p t * k b t) volume a d := by
  have hf : ContinuousOn (fun t => p t * ((b + 4) / (t + 4))) (Icc a d) := by
    refine hc.continuousOn.mul (continuousOn_const.div (by fun_prop) ?_)
    intro t ht
    linarith [ht.1]
  simpa only [k, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using
    integrable_div_sqrt_sub had hdb hf

/-- A cubic bound for the denominator on the short range.
For `u = √(b - t) ≥ 4/3`, use
`4(b+4) - 3(t+4)u = (8-b)(3u-4) + 3(u-2)^2(u+4)`. -/
private theorem three_quarters_le_k {t : ℝ} (ht : 0 ≤ t) (htb : t < b) (hb : b ≤ 8) :
    3 / 4 ≤ k b t := by
  let u := √(b - t)
  have hu : 0 < u := sqrt_pos.2 (sub_pos.mpr htb)
  have hs : u ^ 2 = b - t := sq_sqrt (sub_nonneg.mpr htb.le)
  unfold k
  rw [le_div_iff₀ (mul_pos (by linarith) hu)]
  change 3 / 4 * ((t + 4) * u) ≤ b + 4
  rcases le_total u (4 / 3) with h | h
  · linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ t + 4 by linarith)]
  · have h₁ : 0 ≤ (8 - b) * (3 * u - 4) := mul_nonneg (by linarith) (by linarith)
    have h₂ : 0 ≤ (u - 2) ^ 2 * (u + 4) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith only [h₁, h₂, congrArg (fun z => z * u) hs]

private theorem first_half_bound (hc : Continuous p) (ho : Function.Odd p)
    (hp : Function.Periodic p (2 * π))
    (hlow : ∀ t ∈ Icc 0 π, exp 1 / 2 * sin t ≤ p t)
    (hb : b ∈ Icc (2 * π) (15 / 2)) :
    (∫ t in π..2 * π, p t * k b t) < -2 := by
  have hπ : π ≤ 2 * π := by linarith [pi_pos]
  have hsin : IntervalIntegrable (fun t => 3 / 4 * (exp 1 / 2) * sin t) volume π (2 * π) :=
    (continuous_const.mul continuous_sin).intervalIntegrable _ _
  have h := integrable_mul_k hc pi_pos.le hπ hb.1
  refine lt_of_le_of_lt (integral_mono_on_of_le_Ioo hπ h hsin ?_) ?_
  · intro t ht
    have hu : 2 * π - t ∈ Icc 0 π := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hl := hlow _ hu
    have hz : 0 ≤ p (2 * π - t) :=
      (mul_nonneg (by positivity) (sin_nonneg_of_mem_Icc hu)).trans hl
    rw [hp.sub_eq', ho t, sin_two_pi_sub] at hl
    rw [hp.sub_eq', ho t] at hz
    have hk := three_quarters_le_k (pi_pos.le.trans ht.1.le)
      (ht.2.trans_le hb.1) (by linarith [hb.2])
    linarith only [hl, mul_le_mul_of_nonpos_left hk (neg_nonneg.mp hz)]
  · rw [intervalIntegral.integral_const_mul, integral_sin, cos_pi, cos_two_pi]
    linarith [exp_one_gt_d9]

private theorem integral_linear_div_sqrt (hab : a ≤ b) :
    (∫ t in a..b, (t - a) / √(b - t)) = 4 / 3 * (b - a) * √(b - a) := by
  let g : ℝ → ℝ := fun t => 2 / 3 * (3 * a - 2 * b - t) * √(b - t)
  have hc : ContinuousOn g (Icc a b) := by unfold g; fun_prop
  have hi : IntervalIntegrable (fun t => (t - a) / √(b - t)) volume a b :=
    integrable_div_sqrt_sub hab le_rfl (by fun_prop)
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt g ((t - a) / √(b - t)) t := by
    have hbt : 0 < b - t := sub_pos.mpr ht.2
    have hs : 0 < √(b - t) := sqrt_pos.mpr hbt
    have h₁ : HasDerivAt (fun x => 3 * a - 2 * b - x) (-1) t :=
      (hasDerivAt_id' t).const_sub _
    have h₂ : HasDerivAt (fun x => b - x) (-1) t := (hasDerivAt_id' t).const_sub _
    have h := (h₁.const_mul (2 / 3 : ℝ)).mul (h₂.sqrt hbt.ne')
    convert h using 1
    field_simp
    nlinarith [sq_sqrt hbt.le]
  rw [integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi]
  simp only [g, sub_self, sqrt_zero]
  ring

private theorem final_point_bound (hp : Function.Periodic p (2 * π))
    (hup : ∀ t ∈ Icc 0 π, p t ≤ 3 / 2 * t) (hb : b ≤ 15 / 2)
    {t : ℝ} (ht : t ∈ Ioo (2 * π) b) :
    p t * k b t ≤ 27 / 16 * ((t - 2 * π) / √(b - t)) := by
  have hu : t - 2 * π ∈ Icc 0 π :=
    ⟨sub_nonneg.mpr ht.1.le, by linarith [pi_gt_three, ht.2]⟩
  have h := hup _ hu
  rw [hp.sub_eq] at h
  have ht0 : 0 < t := two_pi_pos.trans ht.1
  have hb0 : 0 < b := ht0.trans ht.2
  have hk : (b + 4) / (t + 4) ≤ 9 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [pi_gt_d2, ht.1]
  calc
    p t * k b t = (p t * ((b + 4) / (t + 4))) / √(b - t) := by
      simp only [k, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm]
    _ ≤ (3 / 2 * (t - 2 * π) * (9 / 8)) / √(b - t) :=
      div_le_div_of_nonneg_right
        (mul_le_mul h hk (by positivity) (mul_nonneg (by norm_num) hu.1)) (sqrt_nonneg _)
    _ = _ := by ring

private theorem final_half_bound (hc : Continuous p) (hp : Function.Periodic p (2 * π))
    (hup : ∀ t ∈ Icc 0 π, p t ≤ 3 / 2 * t) (hb : b ∈ Icc (2 * π) (15 / 2)) :
    (∫ t in 2 * π..b, p t * k b t) < 31 / 10 := by
  have h := integrable_mul_k hc two_pi_pos.le hb.1 le_rfl
  have hi : IntervalIntegrable (fun t => (t - 2 * π) / √(b - t)) volume (2 * π) b :=
    integrable_div_sqrt_sub hb.1 le_rfl (by fun_prop)
  refine lt_of_le_of_lt (integral_mono_on_of_le_Ioo hb.1 h (hi.const_mul (27 / 16))
    (fun _ ht => final_point_bound hp hup hb.2 ht)) ?_
  rw [intervalIntegral.integral_const_mul, integral_linear_div_sqrt hb.1]
  have hd : b - 2 * π ≤ 11 / 9 := by linarith [pi_gt_d2, hb.2]
  have hs : √(b - 2 * π) ≤ 10 / 9 := by
    rw [sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  linarith only [mul_le_mul hd hs (sqrt_nonneg _) (by norm_num)]

/-- The short-range bound in the contour estimate. It requires only the
pointwise sine and linear bounds on the first half-period. -/
theorem neg_integral_p_short (hc : Continuous p) (ho : Function.Odd p)
    (hp : Function.Periodic p (2 * π))
    (hlow : ∀ t ∈ Icc 0 π, exp 1 / 2 * sin t ≤ p t)
    (hup : ∀ t ∈ Icc 0 π, p t ≤ 3 / 2 * t)
    (hb : b ∈ Icc (2 * π) (15 / 2)) :
    -(11 / 10 : ℝ) < -(∫ t in π..b, p t * k b t) := by
  have hi := integrable_mul_k hc pi_pos.le (show π ≤ 2 * π by linarith [pi_pos]) hb.1
  have hj := integrable_mul_k hc two_pi_pos.le hb.1 le_rfl
  rw [← integral_add_adjacent_intervals hi hj]
  linarith only [first_half_bound hc ho hp hlow hb, final_half_bound hc hp hup hb]

end Krzyz.Abel
