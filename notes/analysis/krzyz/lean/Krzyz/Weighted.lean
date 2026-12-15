module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Weighted positivity from prefix positivity

This file isolates the real-variable implication used for the weighted-tail
comparison in the inverse-phase argument.  No claim about the coefficient
problem or the Abel identity is made here.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace Krzyz.Weighted

/-- The extra weight used on the right tail in §5 of the inverse-phase
manuscript. -/
def tailWeight (x l t : ℝ) : ℝ := (t + 4) / ((t - x) * Real.sqrt (t - l))

/-- A positive weight with nonpositive derivative preserves strict positivity
of an integrable function whose interval prefixes are nonnegative and whose
total integral is strictly positive.  Absolute continuity allows the density
to be merely integrable (and thus to have an integrable endpoint singularity).
-/
theorem integral_pos_of_nonneg_prefix
    {R b : ℝ} (hRb : R < b) {g w : ℝ → ℝ}
    (hg : IntervalIntegrable g volume R b)
    (hprefix : ∀ t ∈ Icc R b, 0 ≤ ∫ s in R..t, g s)
    (htotal : 0 < ∫ s in R..b, g s)
    (hw : AbsolutelyContinuousOnInterval w R b)
    (hw_pos : ∀ t ∈ Icc R b, 0 < w t)
    (hw_deriv : ∀ t ∈ Icc R b, deriv w t ≤ 0) :
    0 < ∫ t in R..b, g t * w t := by
  let G : ℝ → ℝ := fun t ↦ ∫ s in R..t, g s
  have hG : AbsolutelyContinuousOnInterval G R b := by
    simpa [G] using hg.absolutelyContinuousOnInterval_intervalIntegral
      (c := R) (by
        rw [uIcc_of_le hRb.le]
        exact ⟨le_rfl, hRb.le⟩)
  have hG_deriv : ∀ᵐ t ∂volume, t ∈ uIoc R b → deriv G t = g t := by
    filter_upwards [hg.ae_hasDerivAt_integral] with t ht
    intro htI
    have hder : HasDerivAt G (g t) t := by
      simpa [G] using ht (uIoc_subset_uIcc htI) R (by
        rw [uIcc_of_le hRb.le]
        exact ⟨le_rfl, hRb.le⟩)
    exact hder.deriv
  have hparts := hw.integral_mul_deriv_eq_deriv_mul hG
  have hmain :
      (∫ t in R..b, g t * w t) =
        w b * (∫ t in R..b, g t) - ∫ t in R..b, deriv w t * G t := by
    calc
      (∫ t in R..b, g t * w t) = ∫ t in R..b, w t * deriv G t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hG_deriv] with t ht
        intro htI
        rw [ht htI]
        ring
      _ = w b * G b - w R * G R - ∫ t in R..b, deriv w t * G t := hparts
      _ = w b * (∫ t in R..b, g t) - ∫ t in R..b, deriv w t * G t := by
        simp [G, intervalIntegral.integral_same]
  have hweighted_prefix_nonpos :
      (∫ t in R..b, deriv w t * G t) ≤ 0 := by
    have hneg : 0 ≤ ∫ t in R..b, -(deriv w t * G t) := by
      apply intervalIntegral.integral_nonneg hRb.le
      intro t ht
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (hw_deriv t ht) (hprefix t ht))
    exact neg_nonneg.mp (by simpa only [intervalIntegral.integral_neg] using hneg)
  have hendpoint : 0 < w b * (∫ t in R..b, g t) :=
    mul_pos (hw_pos b ⟨hRb.le, le_rfl⟩) htotal
  rw [hmain]
  linarith

lemma tailWeight_deriv_neg {l x t : ℝ} (hlx : l < x) (hx4 : -4 ≤ x) (hxt : x < t) :
    deriv (tailWeight x l) t < 0 := by
  have htl := sub_pos.mpr (hlx.trans hxt)
  have hs := Real.sqrt_pos.mpr htl
  have htx := sub_pos.mpr hxt
  have hd := hasDerivAt_id' t
  have hs' := ((hd.sub_const l).sqrt htl.ne')
  have hn := (hd.add_const 4).fun_div
    ((hd.sub_const x).fun_mul hs') (mul_pos htx hs).ne'
  unfold tailWeight
  rw [hn.deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (mul_pos htx hs))
  have hp : 0 < (t + 4) * ((t - x) * (1 / (2 * Real.sqrt (t - l)))) :=
    mul_pos (by linarith) (mul_pos htx (by positivity))
  have hq : 0 ≤ (x + 4) * Real.sqrt (t - l) := mul_nonneg (by linarith) hs.le
  linarith

/-- The weight used after (D) has all its required properties even at x = −4. -/
theorem tailWeight_integral_pos
    {l x R b : ℝ} (hlx : l < x) (hx4 : -4 ≤ x) (hxR : x < R) (hRb : R < b)
    {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume R b)
    (hprefix : ∀ t ∈ Icc R b, 0 ≤ ∫ s in R..t, g s)
    (htotal : 0 < ∫ s in R..b, g s) :
    0 < ∫ t in R..b, g t * tailWeight x l t := by
  have hxt {t : ℝ} (ht : t ∈ Icc R b) : x < t := hxR.trans_le ht.1
  have htl {t : ℝ} (ht : t ∈ Icc R b) : 0 < t - l := sub_pos.mpr (hlx.trans (hxt ht))
  have hden {t : ℝ} (ht : t ∈ Icc R b) : 0 < (t - x) * Real.sqrt (t - l) :=
    mul_pos (sub_pos.mpr (hxt ht)) (Real.sqrt_pos.mpr (htl ht))
  apply integral_pos_of_nonneg_prefix hRb hg hprefix htotal
  · apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hRb.le]
    unfold tailWeight
    exact (contDiffOn_id.add contDiffOn_const).div
      ((contDiffOn_id.sub contDiffOn_const).mul
        ((contDiffOn_id.sub contDiffOn_const).sqrt fun _ ht => (htl ht).ne'))
      fun _ ht => (hden ht).ne'
  · exact fun t ht => div_pos (by linarith [hxt ht]) (hden ht)
  · exact fun t ht => (tailWeight_deriv_neg hlx hx4 (hxt ht)).le

end Krzyz.Weighted
