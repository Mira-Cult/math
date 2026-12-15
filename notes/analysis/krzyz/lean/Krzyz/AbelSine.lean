module

public import Krzyz.AbelData
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The real sine estimates in the Abel contour argument

The small inverse branch satisfies a lower bound on its sine.
On the large branch the integral from the right endpoint of the
model interval to π has a closed form. We change variables in the
forward direction so that no inverse derivative at the endpoint
is needed.
-/

open Set MeasureTheory Real
open Krzyz.Profile (R R_pos R_lt_pi)
@[expose] public section
noncomputable section
namespace Krzyz.Abel

/-! ## Lower bound along the small branch -/

/-- The comparison with the cotangent after multiplication by `sin x`.
The resulting function extends smoothly through zero. -/
lemma sin_comparison {x : ℝ} (hx : 0 < x) (hπ : x ≤ π / 2) :
    0 < (x ^ 2 - 2) * sin x + 2 * x * cos x := by
  let f (y : ℝ) := (y ^ 2 - 2) * sin y + 2 * y * cos y
  have hd (y : ℝ) : HasDerivAt f (y ^ 2 * cos y) y := by
    have h := hasDerivAt_id' y
    convert ((((h.fun_pow 2).sub_const 2).fun_mul (hasDerivAt_sin y)).fun_add
      ((h.const_mul 2).fun_mul (hasDerivAt_cos y))) using 1
    norm_num
    ring
  have hm : StrictMonoOn f (Icc 0 (π / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y _ =>
      (hd y).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro y hy
    rw [(hd y).deriv]
    exact mul_pos (sq_pos_of_pos hy.1)
      (cos_pos_of_mem_Ioo ⟨by linarith [hy.1, pi_pos], hy.2⟩)
  have h0 : f 0 = 0 := by simp [f]
  exact h0 ▸ hm (left_mem_Icc.mpr (by positivity)) (show x ∈ Icc 0 (π / 2) from ⟨hx.le, hπ⟩) hx

lemma cot_half_mul_sin {x : ℝ} (hx : 0 < x) (hπ : x ≤ π) :
    cot (x / 2) * sin x = 1 + cos x := by
  have hs := (sin_pos_of_pos_of_lt_pi (show 0 < x / 2 by positivity)
    (by linarith [pi_pos])).ne'
  have h : 2 * (x / 2) = x := by ring
  have hd := sin_two_mul (x / 2)
  have hc := cos_two_mul (x / 2)
  rw [h] at hd hc
  rw [cot_eq_cos_div_sin, hd, hc]
  field_simp
  ring

theorem sin_lower_strict {t ξ : ℝ} (ht : R ≤ t) (hξ : 0 < ξ) (hπ : ξ ≤ π / 2)
    (he : t = ξ + cot (ξ / 2)) : 2 / t + 2 / t ^ 3 < sin ξ := by
  have ht0 := R_pos.trans_le ht
  have hs := sin_pos_of_pos_of_lt_pi hξ (by linarith [pi_pos])
  have hts : t * sin ξ = ξ * sin ξ + (1 + cos ξ) := by
    rw [he, add_mul, cot_half_mul_sin hξ (by linarith [pi_pos])]
  have hid : (t * (t * sin ξ - 2) - sin ξ) * sin ξ =
      ((ξ ^ 2 - 2) * sin ξ + 2 * ξ * cos ξ) * sin ξ := by
    linear_combination
      (t * sin ξ + ξ * sin ξ - 1 + cos ξ) * hts + sin_sq_add_cos_sq ξ
  have hbound : sin ξ < t * (t * sin ξ - 2) := by
    apply sub_pos.mp
    apply pos_of_mul_pos_left _ hs.le
    rw [hid]
    exact mul_pos (sin_comparison hξ hπ) hs
  have htwo : 2 < t * sin ξ := by
    exact sub_pos.mp (pos_of_mul_pos_right (hs.trans hbound) ht0.le)
  have h := htwo.trans (mul_lt_mul_of_pos_left hbound ht0)
  field_simp
  linarith

theorem sin_lower {t ξ : ℝ} (ht : R ≤ t) (hξ : 0 < ξ) (hπ : ξ ≤ π / 2)
    (he : t = ξ + cot (ξ / 2)) : 2 / t + 2 / t ^ 3 ≤ sin ξ :=
  (sin_lower_strict ht hξ hπ he).le

/-! ## The forward phase and its large branch -/

/-- The real phase on each of the two branches. -/
def realPhase (x : ℝ) : ℝ := x + cot (x / 2)

theorem Q_ofReal (x : ℝ) : Phase.Q Profile.atoms 1 x = (realPhase x : ℂ) := by
  rw [Profile.Q_eq, realPhase]
  push_cast
  rfl

theorem realPhase_half_pi : realPhase (π / 2) = R := by
  apply Complex.ofReal_injective
  rw [← Q_ofReal, Profile.Q_pi_div_two]

theorem realPhase_pi : realPhase π = π := by
  simp [realPhase, cot_eq_cos_div_sin]

theorem hasDerivAt_realPhase {x : ℝ} (hx : cos x ≠ 1) :
    HasDerivAt realPhase (-cos x / (1 - cos x)) x := by
  have h := (Profile.hasDerivAt_Q_model ((Profile.regular_real_iff x).mpr hx)).real_of_complex
  have he : -Complex.cos x / (1 - Complex.cos x) = ((-cos x / (1 - cos x) : ℝ) : ℂ) := by
    push_cast
    rfl
  simpa only [he, Q_ofReal, Complex.ofReal_re] using h

private lemma cos_nonpos_on_large {x : ℝ} (hx : x ∈ Icc (π / 2) π) : cos x ≤ 0 :=
  cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2, pi_pos])

private lemma large_deriv {x : ℝ} (hx : x ∈ Icc (π / 2) π) :
    HasDerivAt realPhase (-cos x / (1 - cos x)) x :=
  hasDerivAt_realPhase (by linarith [cos_nonpos_on_large hx])

theorem realPhase_strictMonoOn : StrictMonoOn realPhase (Icc (π / 2) π) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx => (large_deriv hx).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro x hx
  have hc := cos_neg_of_pi_div_two_lt_of_lt hx.1 (by linarith [hx.2, pi_pos])
  rw [(large_deriv (Ioo_subset_Icc_self hx)).deriv]
  exact div_pos (neg_pos.mpr hc) (by linarith)

theorem realPhase_mapsTo : MapsTo realPhase (Icc (π / 2) π) (Icc R π) := by
  intro x hx
  have h := realPhase_strictMonoOn.monotoneOn
  have hπ : π / 2 ≤ π := by linarith [pi_pos]
  exact ⟨realPhase_half_pi ▸ h (left_mem_Icc.mpr hπ) hx hx.1,
    realPhase_pi ▸ h hx (right_mem_Icc.mpr hπ) hx.2⟩

/-! ## The integral over the large branch -/

private def primitive (x : ℝ) : ℝ := -cos x - log (1 - cos x)

private lemma primitive_deriv {x : ℝ} (hx : x ∈ Icc (π / 2) π) :
    HasDerivAt primitive (sin x * (-cos x / (1 - cos x))) x := by
  have hc : 1 - cos x ≠ 0 := by linarith [cos_nonpos_on_large hx]
  have h := hasDerivAt_cos x
  convert h.neg.fun_sub ((h.const_sub 1).log hc) using 1
  · rfl
  field_simp
  ring

private lemma integral_primitive :
    (∫ x in π / 2..π, sin x * (-cos x / (1 - cos x))) = 1 - log 2 := by
  have hπ : π / 2 ≤ π := by linarith [pi_pos]
  have hcont : ContinuousOn (fun x : ℝ => sin x * (-cos x / (1 - cos x))) (Icc (π / 2) π) :=
    continuous_sin.continuousOn.mul
      (continuous_cos.neg.continuousOn.div (continuous_const.sub continuous_cos).continuousOn
        (fun _ hx => by linarith [cos_nonpos_on_large hx]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := primitive) (fun _ hx => primitive_deriv (by rwa [uIcc_of_le hπ] at hx))
    (hcont.intervalIntegrable_of_Icc hπ)]
  simp [primitive, show (1 : ℝ) + 1 = 2 by norm_num]

/-- The change of variables only needs the values of `p` on the
parametrized interval. The phase derivative vanishes at its left
endpoint, which poses no problem for forward substitution. -/
theorem integral_p_of_phase {p : ℝ → ℝ}
    (hp : ∀ x ∈ Icc (π / 2) π, p (x + cot (x / 2)) = sin x) :
    (∫ t in R..π, p t) = 1 - log 2 := by
  have hπ : π / 2 ≤ π := by linarith [pi_pos]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := π / 2) (b := π) (f := realPhase)
    (f' := fun x => -cos x / (1 - cos x)) (g := p)
    (by
      rw [uIcc_of_le hπ]
      exact fun x hx => (large_deriv hx).continuousAt.continuousWithinAt)
    (by
      rw [min_eq_left hπ, max_eq_right hπ]
      exact fun _ hx => large_deriv (Ioo_subset_Icc_self hx))
    (by
      rw [min_eq_left hπ, max_eq_right hπ]
      intro x hx
      have hc := cos_nonpos_on_large (Ioo_subset_Icc_self hx)
      exact div_nonneg (neg_nonneg.mpr hc) (by linarith))
  rw [realPhase_half_pi, realPhase_pi] at hsub
  rw [← hsub, ← integral_primitive]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hπ]
  intro x hx
  simp only [Function.comp_apply, realPhase, hp x hx]

/-- If `X` is the right inverse in the large interval, its values are
forced by strict monotonicity there. -/
theorem integral_sin {X : ℝ → ℝ} (hX : MapsTo X (Icc R π) (Icc (π / 2) π))
    (he : ∀ t ∈ Icc R π, t = X t + cot (X t / 2)) :
    (∫ t in R..π, sin (X t)) = 1 - log 2 := by
  apply integral_p_of_phase
  intro x hx
  have hm := realPhase_mapsTo hx
  have hinv : X (realPhase x) = x :=
    realPhase_strictMonoOn.injOn (hX hm) hx (he _ hm).symm
  exact congrArg sin hinv

theorem integral_p {p X : ℝ → ℝ} (hX : MapsTo X (Icc R π) (Icc (π / 2) π))
    (he : ∀ t ∈ Icc R π, t = X t + cot (X t / 2))
    (hp : EqOn p (fun t => sin (X t)) (Icc R π)) :
    (∫ t in R..π, p t) = 1 - log 2 := by
  rw [intervalIntegral.integral_congr (show EqOn p (fun t => sin (X t)) (uIcc R π) by
    rwa [uIcc_of_le R_lt_pi.le]), integral_sin hX he]

theorem intervalIntegrable_p {p X : ℝ → ℝ} (hX : MapsTo X (Icc R π) (Icc (π / 2) π))
    (he : ∀ t ∈ Icc R π, t = X t + cot (X t / 2))
    (hp : EqOn p (fun t => sin (X t)) (Icc R π)) :
    IntervalIntegrable p volume R π := by
  apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
  rw [integral_p hX he hp]
  have hl := log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
  exact ne_of_gt (by linarith)

end Krzyz.Abel
