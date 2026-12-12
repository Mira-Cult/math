module

public import Krzyz.ProfileGerms
public import Krzyz.ProfileOrder
public import Krzyz.Radial
public import Krzyz.Primitive

/-!
# The model primitive for the interval comparison

The two sines have the same real trace over the central slit. Their
real parts cancel there, while the imaginary trace of the slit sine
contributes exactly the restricted model height. The radial bound for V
controls the primary sine after subtracting the growing cosine term.
-/

open Set Filter Topology Complex ComplexConjugate Asymptotics MeasureTheory
open scoped Real

@[expose] public section
noncomputable section
namespace Krzyz.Profile

open Krzyz.Phase
open Krzyz.Slit (upper)
open Krzyz.Average (W H)

variable {g : Graph atoms 1} (s : g.SlitData (-(π / 2)) 0 (π / 2) 0)
  {X : ℂ → ℂ} {l r t x : ℝ}

/-- The real boundary value of the sum of the two model holomorphic functions. -/
def L (t : ℝ) : ℝ :=
  ((sin (s.Z t)).re - (sin (g.X₀ t)).re) / Real.exp 1

theorem hasDerivAt_L (t : ℝ) :
    HasDerivAt (L s) (((cos (s.Z t)).re - (cos (g.X₀ t)).re) / Real.exp 1) t := by
  have hz := reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sin_Z₀ s t)
  have hx := reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sin_X₀ g t)
  have h := (hz.sub hx).div_const (Real.exp 1)
  simp only [reCLM_apply, sub_re, sub_sub_sub_cancel_right] at h
  exact h

theorem L_continuous : Continuous (L s) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_L s t).continuousAt

theorem L_zero (ht : t ∈ Icc (-R) R) : L s t = 0 := by
  rw [← slit_χ_left g, ← slit_χ_right g] at ht
  rw [L, s.boundary t ht, sin_conj, conj_re, sub_self, zero_div]

theorem L_right (ht : R < t) :
    L s t = (Real.sin (s.Z t).re - (sin (g.X₀ t)).re) / Real.exp 1 := by
  rw [L, Profile.sin_re, (Z_right s ht).1, Real.cosh_zero, mul_one]

theorem hasDerivAt_L_right (ht : R < t) :
    HasDerivAt (L s) ((Real.cos (s.Z t).re - (cos (g.X₀ t)).re) / Real.exp 1) t := by
  have hd := hasDerivAt_L s t
  rwa [Profile.cos_re, (Z_right s ht).1, Real.cosh_zero, mul_one] at hd

private lemma L_neg_right (ht : R < t) : L s (-t) = -L s t := by
  have he : g.χ.symm (-t) = -g.χ.symm t := by
    apply g.χ.injective
    rw [OrderIso.apply_symm_apply, chi_odd, OrderIso.apply_symm_apply]
  have hx : g.X₀ (-t) = -conj (g.X₀ t) := by
    apply Complex.ext <;> simp [Graph.X₀, he, graphPoint, graph_w_even]
  rw [L, L, Z_neg_right s ht, hx, sin_neg, sin_neg, sin_conj, neg_re, neg_re, conj_re]
  ring

theorem L_odd (t : ℝ) : L s (-t) = -L s t := by
  by_cases hr : R < t
  · exact L_neg_right s hr
  by_cases hl : t < -R
  · simpa only [neg_neg] using (congrArg Neg.neg (L_neg_right s (lt_neg.mp hl))).symm
  rw [L_zero s (t := t) ⟨not_lt.mp hl, not_lt.mp hr⟩,
    L_zero s (t := -t) ⟨neg_le_neg (not_lt.mp hr), neg_le.mp (not_lt.mp hl)⟩, neg_zero]

/-- The restricted height appears with a negative sign from the conjugate branch. -/
theorem sin_Z_height (t : ℝ) :
    (sin (s.Z t)).im / Real.exp 1 = -(Ioo (-R) R).indicator (ψ g) t := by
  by_cases ht : t ∈ Ioo (-R) R
  · rw [indicator_of_mem ht]
    rw [← slit_χ_left g, ← slit_χ_right g] at ht
    rw [s.boundary _ (Ioo_subset_Icc_self ht), sin_conj, conj_im, neg_div, ψ]
  have hi := s.im_trace t
  rw [slit_χ_left, slit_χ_right, ite_eq_right ht] at hi
  rw [indicator_of_notMem ht, Profile.sin_im, hi, Real.sinh_zero, mul_zero, zero_div, neg_zero]

/-! ## The holomorphic sum and its estimates -/

private def joint (X : ℂ → ℂ) (z : ℂ) : ℂ :=
  I * cos z + (sin (s.Z z) - sin (X z)) / (Real.exp 1 : ℂ)

private lemma joint_analytic (hX : IsPrimary atoms 1 X) :
    AnalyticOnNhd ℂ (joint s X) upper :=
  fun z hz => (analyticAt_const.mul Complex.analyticAt_cos).add
    (((sin_Z_analytic s z hz).sub (sin_X_analytic hX z hz)).div_const)

private lemma joint_radial (X : ℂ → ℂ) (z : ℂ) :
    joint s X z = (sin (s.Z z) - Abel.V X z - I) / (Real.exp 1 : ℂ) := by
  have hn : (Real.exp 1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  rw [joint, Abel.V]
  field_simp
  ring

private lemma majorant_bound {y : ℝ} (hy : 0 ≤ y) :
    Abel.majorant y ≤ |Abel.C| + |Real.exp 1 - 1 - Abel.C| := by
  have h (a u : ℝ) (hu : u ≤ 0) : a * Real.exp u ≤ |a| :=
    (mul_le_mul_of_nonneg_right (le_abs_self a) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg a) (Real.exp_le_one_iff.mpr hu))
  exact add_le_add (h _ _ (neg_nonpos.mpr hy)) (h _ _ (by linarith))

private lemma joint_bound (hv : Abel.Bounds (Abel.V X)) :
    ∃ M : ℝ, ∀ z ∈ upper, ‖joint s X z‖ ≤ M := by
  obtain ⟨B, -, hB⟩ := s.bounded
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn
    Complex.continuous_sin.continuousOn
  refine ⟨(A + (|Abel.C| + |Real.exp 1 - 1 - Abel.C|) + 1) / ‖(Real.exp 1 : ℂ)‖, ?_⟩
  intro z hz
  have hi : 0 ≤ z.im := (show 0 < z.im from hz).le
  have hsin := hA (s.Z z) (by rw [Metric.mem_closedBall, dist_zero_right]; exact hB z hi)
  have hV := (hv.norm z.re z.im hi).trans (majorant_bound hi)
  rw [re_add_im] at hV
  rw [joint_radial, norm_div]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add hsin hV)) norm_I.le)) (norm_nonneg _)

private lemma joint_trace (t : ℝ) :
    I * cos (t : ℂ) + (sin (s.Z t) - sin (g.X₀ t)) / (Real.exp 1 : ℂ) =
      (L s t : ℂ) - (((ψ g t - Real.cos t) + (Ioo (-R) R).indicator (ψ g) t : ℝ) : ℂ) * I := by
  apply Complex.ext
  · rw [add_re, I_mul_re, cos_ofReal_im, div_ofReal_re, sub_re, sub_re, ofReal_re,
      mul_I_re, ofReal_im, L]
    ring
  · rw [add_im, I_mul_im, cos_ofReal_re, div_ofReal_im, sub_im, sub_im, ofReal_im,
      mul_I_im, ofReal_re, sub_div, sin_Z_height]
    unfold ψ
    ring

private lemma joint_limit (hX : IsPrimary atoms 1 X) (t : ℝ) :
    Tendsto (joint s X) (𝓝[upper] (t : ℂ))
      (𝓝 ((L s t : ℂ) - (((ψ g t - Real.cos t) +
        (Ioo (-R) R).indicator (ψ g) t : ℝ) : ℂ) * I)) := by
  rw [← joint_trace s]
  exact (((Complex.continuous_cos.tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds).const_mul I).add
    (((sin_Z_limit s t).sub (sin_X_limit g hX t)).div_const _)

private lemma joint_linear (hX : IsPrimary atoms 1 X) (t : ℝ) :
    (fun z => joint s X z - ((L s t : ℂ) - (((ψ g t - Real.cos t) +
      (Ioo (-R) R).indicator (ψ g) t : ℝ) : ℂ) * I))
      =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖) := by
  rw [← joint_trace s]
  have hc := ((Complex.hasDerivAt_cos (t : ℂ)).isBigO_sub.norm_right.mono
    (nhdsWithin_le_nhds (s := upper))).const_mul_left I
  have hs := ((sin_Z_linear s t).sub (sin_X_linear g hX t)).const_mul_left
    ((Real.exp 1 : ℂ)⁻¹)
  apply (hc.add hs).congr' _ (EventuallyEq.refl _ _)
  filter_upwards with z
  simp only [joint, Graph.SlitData.Z₀]
  ring

/-- Formula (C) on any bounded open interval, with the restricted profile
added to F. The linear estimate holds even at either model endpoint. -/
theorem primitive (hX : IsPrimary atoms 1 X) (hv : Abel.Bounds (Abel.V X))
    (hx : x ∈ Ioo l r) :
    IntegrableOn (fun t => (L s t - L s x) / ((t - x) * W l r t)) (Ioo l r) ∧
    (ψ g x - Real.cos x) + (Ioo (-R) R).indicator (ψ g) x -
      H l r (fun y => (ψ g y - Real.cos y) + (Ioo (-R) R).indicator (ψ g) y) x =
      W l r x / π * (∫ t in Ioo l r, (L s t - L s x) / ((t - x) * W l r t)) :=
  Average.primitive (L := L s)
    (J := fun y => (ψ g y - Real.cos y) + (Ioo (-R) R).indicator (ψ g) y)
    hx (joint_analytic s hX) (joint_bound s hv) (joint_limit s hX) (joint_linear s hX x)

end Krzyz.Profile
