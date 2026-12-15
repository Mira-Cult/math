module

public import Krzyz.AbelData
public import Krzyz.AbelPrefix
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Positive contributions to the Abel integral

We retain the correction term up to twice the first half-period and use
different constant lower bounds for the kernel on the two intervals.
-/

@[expose] public section
noncomputable section

open Set Real MeasureTheory
open Krzyz.Profile (R R_pos R_lt_pi)

namespace Krzyz.Abel

/-- The geometric mean bound on the kernel is used strictly below its
singular endpoint. -/
private lemma kernel_bound {t u b : ℝ} (ht : 0 < t) (htu : t ≤ u) (htb : t < b) :
    2 / √(u + 4) ≤ k b t := by
  have hx : 0 < t + 4 := by positivity
  have hy : 0 < b - t := sub_pos.mpr htb
  have ham : 2 * √(t + 4) * √(b - t) ≤ b + 4 := by
    nlinarith only [sq_nonneg (√(t + 4) - √(b - t)), sq_sqrt hx.le, sq_sqrt hy.le]
  calc
    2 / √(u + 4) ≤ 2 / √(t + 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (sqrt_le_sqrt (add_le_add_left htu 4))
    _ ≤ k b t := by
      unfold k
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      calc
        2 * ((t + 4) * √(b - t)) =
            2 * √(t + 4) * √(b - t) * √(t + 4) := by
              rw [show 2 * √(t + 4) * √(b - t) * √(t + 4) =
                2 * ((√(t + 4))^2 * √(b - t)) by ring, sq_sqrt hx.le]
        _ ≤ _ := mul_le_mul_of_nonneg_right ham (by positivity)

/-- Absorb the regular factor of the kernel into the continuous data. -/
private lemma weighted_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable (fun t => f t * k b t) volume a b := by
  have hc : ContinuousOn (fun t => f t * ((b + 4) / (t + 4))) (Icc a b) := by
    apply hf.mul
    refine continuousOn_const.div (continuousOn_id.add continuousOn_const) ?_
    intro t ht
    have ht' : 0 < t := ha.trans_le ht.1
    change t + 4 ≠ 0
    positivity
  simpa only [k, div_mul_eq_div_div, mul_div_assoc] using
    AbelPrefix.intervalIntegrable_div_sqrt_sub hab hc

private lemma cont_main {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => 2 / t) (Icc a b) := by
  exact continuousOn_const.div continuousOn_id (fun _ ht => (ha.trans_le ht.1).ne')

private lemma cont_correction {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => 2 / t^3) (Icc a b) := by
  exact continuousOn_const.div (continuousOn_id.pow 3)
    (fun _ ht => (pow_pos (ha.trans_le ht.1) 3).ne')

private lemma integral_main :
    (∫ t in R..π, 2 / t) = 2 * log (π / R) := by
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul,
    integral_inv_of_pos R_pos pi_pos]

private lemma integral_correction :
    (∫ t in R..(2*π), 2 / t^3) = 1 / R^2 - 1 / (4 * π^2) := by
  have h := integral_zpow (a := R) (b := 2*π) (n := -3)
    (Or.inr ⟨by norm_num, notMem_uIcc_of_lt R_pos (by positivity)⟩)
  norm_num [zpow_neg] at h
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul, h]
  ring

/-- Use the sign of s - p before applying the pointwise lower bound on s.
The correction has a smaller weight that can also be used after π. -/
private lemma early_gain {b : ℝ} {s p : ℝ → ℝ}
    (hb : 2 * π ≤ b)
    (hs : ContinuousOn s (Icc R b)) (hp : ContinuousOn p (Icc R b))
    (hslo : ∀ t ∈ Icc R b, 2 / t + 2 / t^3 ≤ s t)
    (hp_le : ∀ t ∈ Icc R π, p t ≤ s t)
    (hpint : (∫ t in R..π, p t) = 1 - log 2) :
    2 / √(π + 4) * (2 * log (π / R) - 1 + log 2) +
      2 / √(2*π + 4) * (∫ t in R..π, 2 / t^3) ≤
        ∫ t in R..π, (s t - p t) * k b t := by
  have hπ : π < 2 * π := by linarith [pi_pos]
  have hπb : π ≤ b := hπ.le.trans hb
  have hr : R ≤ π := R_lt_pi.le
  have hsub : Icc R π ⊆ Icc R b := Icc_subset_Icc le_rfl hπb
  have hmain : IntervalIntegrable (fun t : ℝ => 2 / t) volume R π :=
    (cont_main R_pos).intervalIntegrable_of_Icc hr
  have hcorr : IntervalIntegrable (fun t : ℝ => 2 / t^3) volume R π :=
    (cont_correction R_pos).intervalIntegrable_of_Icc hr
  have hpi : IntervalIntegrable p volume R π :=
    (hp.mono hsub).intervalIntegrable_of_Icc hr
  have hi : IntervalIntegrable (fun t => (s t - p t) * k b t) volume R π :=
    (weighted_integrable R_pos (hr.trans hπb) (hs.sub hp)).mono_set (by
      rw [uIcc_of_le hr, uIcc_of_le (hr.trans hπb)]
      exact hsub)
  let A := 2 / √(π + 4)
  let B := 2 / √(2*π + 4)
  have hA : 0 ≤ A := by unfold A; positivity
  have hAB : B ≤ A := div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (sqrt_le_sqrt (add_le_add_left hπ.le 4))
  have h := intervalIntegral.integral_mono_on hr
    (((hmain.sub hpi).const_mul A).add (hcorr.const_mul B)) hi (by
      intro t ht
      have ht0 : 0 < t := R_pos.trans_le ht.1
      have hk : A ≤ k b t := kernel_bound ht0 ht.2 (ht.2.trans_lt (hπ.trans_le hb))
      calc
        A * (2 / t - p t) + B * (2 / t^3) ≤
            A * (2 / t - p t) + A * (2 / t^3) :=
              add_le_add_right (mul_le_mul_of_nonneg_right hAB (by positivity)) _
        _ = A * (2 / t + 2 / t^3 - p t) := by ring
        _ ≤ A * (s t - p t) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right (hslo t (hsub ht)) _) hA
        _ ≤ k b t * (s t - p t) :=
          mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr (hp_le t ht))
        _ = _ := mul_comm _ _)
  rw [intervalIntegral.integral_add ((hmain.sub hpi).const_mul A) (hcorr.const_mul B),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hmain hpi, integral_main, hpint,
    show 2 * log (π / R) - (1 - log 2) = 2 * log (π / R) - 1 + log 2 by ring] at h
  exact h

/-- On the second interval we discard the nonnegative tail beyond twice π.
The pointwise comparison is on the open interval, so b = 2π is allowed. -/
private lemma late_gain {b : ℝ} {s : ℝ → ℝ}
    (hb : 2 * π ≤ b) (hs : ContinuousOn s (Icc π b))
    (hslo : ∀ t ∈ Icc π b, 2 / t + 2 / t^3 ≤ s t) :
    2 / √(2*π + 4) * (∫ t in π..(2*π), 2 / t^3) ≤
      (∫ t in π..b, s t * k b t) - F b := by
  have hπ : π ≤ 2 * π := by linarith [pi_pos]
  have hπb := hπ.trans hb
  let B := 2 / √(2*π + 4)
  let f := fun t => (s t - 2 / t) * k b t
  have hi : IntervalIntegrable f volume π b :=
    weighted_integrable pi_pos hπb (hs.sub (cont_main pi_pos))
  have hi' : IntervalIntegrable f volume π (2*π) := hi.mono_set (by
    rw [uIcc_of_le hπ, uIcc_of_le hπb]
    exact Icc_subset_Icc le_rfl hb)
  have hcorr : IntervalIntegrable (fun t : ℝ => 2 / t^3) volume π (2*π) :=
    (cont_correction pi_pos).intervalIntegrable_of_Icc hπ
  have hk (t : ℝ) (ht : 0 < t) : 0 ≤ k b t := by
    have hb0 : 0 < b := pi_pos.trans_le hπb
    unfold k
    positivity
  have hpoint (t : ℝ) (ht : t ∈ Icc π b) : 2 / t^3 ≤ s t - 2 / t := by
    exact le_sub_iff_add_le'.mpr (hslo t ht)
  calc
    B * (∫ t in π..(2*π), 2 / t^3) =
        ∫ t in π..(2*π), B * (2 / t^3) :=
      (intervalIntegral.integral_const_mul B (fun t => 2 / t^3)).symm
    _ ≤ ∫ t in π..(2*π), f t := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hπ (hcorr.const_mul B) hi'
      intro t ht
      have ht0 : 0 < t := pi_pos.trans ht.1
      have ht' : t ∈ Icc π b := ⟨ht.1.le, ht.2.le.trans hb⟩
      have hB : B ≤ k b t := kernel_bound ht0 ht.2.le (ht.2.trans_le hb)
      calc
        B * (2 / t^3) ≤ k b t * (s t - 2 / t) :=
          mul_le_mul hB (hpoint t ht') (by positivity) (hk t ht0)
        _ = f t := mul_comm _ _
    _ ≤ ∫ t in π..b, f t := by
      apply intervalIntegral.integral_mono_interval le_rfl hπ hb _ hi
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := pi_pos.trans ht.1
      exact mul_nonneg ((show 0 ≤ 2 / t^3 by positivity).trans
        (hpoint t ⟨ht.1.le, ht.2⟩)) (hk t ht0)
    _ = _ := by
      unfold f F
      simp_rw [sub_mul]
      exact intervalIntegral.integral_sub (weighted_integrable pi_pos hπb hs)
        (weighted_integrable pi_pos hπb (cont_main pi_pos))

/-- Equation (2) of the Abel contour argument. The only numerical input
is the lower bound on the two explicit elementary integrals. -/
theorem J_lower {b : ℝ} {s p : ℝ → ℝ}
    (hb : 2 * π ≤ b)
    (hs : ContinuousOn s (Icc R b)) (hp : ContinuousOn p (Icc R b))
    (hslo : ∀ t ∈ Icc R b, 2 / t + 2 / t^3 ≤ s t)
    (hp_le : ∀ t ∈ Icc R π, p t ≤ s t)
    (hpint : (∫ t in R..π, p t) = 1 - log 2)
    (hnum : 0.14 < 2 / √(π + 4) * (2 * log (π / R) - 1 + log 2) +
      2 / √(2*π + 4) * (1 / R^2 - 1 / (4 * π^2))) :
    0.14 + F b - (∫ t in π..b, p t * k b t) < J s p b := by
  have hπ : π ≤ 2 * π := by linarith [pi_pos]
  have hπb := hπ.trans hb
  have hr := R_lt_pi.le
  have hrb := hr.trans hπb
  have hsub : Icc π b ⊆ Icc R b := Icc_subset_Icc hr le_rfl
  have hs' := hs.mono hsub
  have hp' := hp.mono hsub
  have hc₁ : IntervalIntegrable (fun t : ℝ => 2 / t^3) volume R π :=
    (cont_correction R_pos).intervalIntegrable_of_Icc hr
  have hc₂ : IntervalIntegrable (fun t : ℝ => 2 / t^3) volume π (2*π) :=
    (cont_correction pi_pos).intervalIntegrable_of_Icc hπ
  have gain := add_le_add (early_gain hb hs hp hslo hp_le hpint)
    (late_gain hb hs' (fun t ht => hslo t (hsub ht)))
  rw [add_assoc, ← mul_add, intervalIntegral.integral_add_adjacent_intervals hc₁ hc₂,
    integral_correction] at gain
  have total := hnum.trans_le gain
  have hi₁ : IntervalIntegrable (fun t => (s t - p t) * k b t) volume R π :=
    (weighted_integrable R_pos hrb (hs.sub hp)).mono_set (by
      rw [uIcc_of_le hr, uIcc_of_le hrb]
      exact Icc_subset_Icc le_rfl hπb)
  have hi₂ : IntervalIntegrable (fun t => (s t - p t) * k b t) volume π b :=
    weighted_integrable pi_pos hπb (hs'.sub hp')
  have split :
      (∫ t in π..b, (s t - p t) * k b t) =
      (∫ t in π..b, s t * k b t) - (∫ t in π..b, p t * k b t) := by
    simp_rw [sub_mul]
    exact intervalIntegral.integral_sub (weighted_integrable pi_pos hπb hs')
      (weighted_integrable pi_pos hπb hp')
  unfold J
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, split]
  linarith only [total]

end Krzyz.Abel
