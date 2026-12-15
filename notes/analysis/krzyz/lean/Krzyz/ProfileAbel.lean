module

public import Krzyz.ProfileMonotone
public import Krzyz.AbelEstimate

/-!
# The two real branches in the Abel integral

On the short interval next to R the derivative argument compares the
two sine traces. After π the periodic trace is nonpositive. This supplies
the sign for the first period, as well as the real-variable hypotheses
in the contour estimate.
-/

open Set Real
open scoped ComplexConjugate
@[expose] public section
noncomputable section
namespace Krzyz.Profile
open Phase

variable {g : Graph atoms 1} (s : g.SlitData (-(π/2)) 0 (π/2) 0)
    {X : ℂ → ℂ} {t b : ℝ}

def primarySine (g : Graph atoms 1) (t : ℝ) := (Complex.sin (g.X₀ t)).re
def slitSine (t : ℝ) := (Complex.sin (s.Z t)).re

theorem L_sine (t : ℝ) :
    L s t = (slitSine s t - primarySine g t) / exp 1 := rfl

lemma primarySine_cont (g : Graph atoms 1) : Continuous (primarySine g) :=
  Complex.continuous_re.comp (Complex.continuous_sin.comp g.X₀_continuous)

lemma slitSine_cont : Continuous (slitSine s) :=
  Complex.continuous_re.comp (Complex.continuous_sin.comp s.continuous_trace)

lemma primarySine_odd (g : Graph atoms 1) : Function.Odd (primarySine g) := by
  intro t
  simp only [primarySine, X₀_odd, Complex.sin_neg, Complex.sin_conj, Complex.neg_re,
    Complex.conj_re]

lemma primarySine_periodic (g : Graph atoms 1) : Function.Periodic (primarySine g) (2 * π) := by
  intro t
  simp only [primarySine, X₀_translate, Complex.sin_add_two_pi]

lemma primarySine_deriv (g : Graph atoms 1) (t : ℝ) :
    HasDerivAt (primarySine g) ((Complex.cos (g.X₀ t)).re - 1) t := by
  have hs := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sin_X₀ g t)
  simp only [Complex.reCLM_apply, Complex.sub_re, Complex.one_re] at hs
  exact hs

theorem primarySine_upper (g : Graph atoms 1) :
    ∀ t ∈ Icc 0 π, primarySine g t ≤ 3/2 * t := by
  refine Abel.upper_of_deriv_le (primarySine_cont g) (primarySine_odd g)
    (fun t _ => (primarySine_deriv g t).differentiableAt.differentiableWithinAt) ?_
  intro t _
  rw [(primarySine_deriv g t).deriv]
  exact p_slope_le (by rw [g.X₀_value]; exact Complex.ofReal_im t)

lemma slitSine_lower (ht : R ≤ t) : 2/t + 2/t^3 ≤ slitSine s t := by
  rcases ht.eq_or_lt with h | h
  · subst t
    have he : R = π / 2 + cot (π / 4) := by
      have h : cot (π / 4) = 1 := by
        rw [cot_eq_cos_div_sin, cos_pi_div_four, sin_pi_div_four, div_self (by positivity)]
      rw [h]
      unfold R
      ring
    have hv : slitSine s R = sin (π/2) := by
      rw [← slit_χ_right g, slitSine, s.boundary _ ⟨s.order.le, le_rfl⟩,
        Complex.sin_conj, Complex.conj_re, Graph.X₀, g.χ.symm_apply_apply,
        graphPoint, s.arc.zeroRight]
      simp
    rw [hv]
    exact Abel.sin_lower le_rfl (by positivity) le_rfl (by
      rw [show π/2/2 = π/4 by ring]; exact he)
  obtain ⟨hz, hx, he⟩ := Z_right s h
  rw [slitSine, sin_re, hz, Real.cosh_zero, mul_one]
  exact Abel.sin_lower ht hx.1 hx.2.le he

theorem primarySine_integral
    (hgap : ∀ t ∈ Icc R π, (g.X₀ t).im = 0 ∧ (g.X₀ t).re ∈ Icc (π/2) π ∧
      t = (g.X₀ t).re + cot ((g.X₀ t).re / 2)) :
    (∫ t in R..π, primarySine g t) = 1 - log 2 := by
  apply Abel.integral_p (X := fun t => (g.X₀ t).re) (fun _ ht => (hgap _ ht).2.1)
    (fun _ ht => (hgap _ ht).2.2)
  intro t ht
  rw [primarySine, sin_re, (hgap _ ht).1, Real.cosh_zero, mul_one]

lemma sine_at_R : primarySine g R = slitSine s R := by
  have h := L_zero s (t := R) ⟨by linarith [R_pos], le_rfl⟩
  rw [L_sine] at h
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (Real.exp_pos 1).ne')).symm

lemma sine_lt (hX : Abel.ModelInverse X) (htX : ∀ t : ℝ, X t = g.X₀ t)
    (ht : t ∈ Ioc R (2 * π)) : primarySine g t < slitSine s t := by
  rcases le_total t π with h|h
  · have hR : R ≤ 2 * π - R + 3 / 10 := by linarith [R_lt_pi]
    have hp := L_increasing s ⟨le_rfl, hR⟩
      ⟨ht.1.le, by linarith [R_lt_pi]⟩ ht.1
    rw [L_zero s (t := R) ⟨by linarith [R_pos], le_rfl⟩, L_sine] at hp
    exact sub_pos.mp ((div_pos_iff_of_pos_right (exp_pos 1)).mp hp)
  have ht₀ : 0 < t := pi_pos.trans_le h
  have hpos : 0 < slitSine s t :=
    (show 0 < 2/t + 2/t^3 by positivity).trans_le (slitSine_lower s ht.1.le)
  have ht' : 2*π - t ∈ Icc 0 π := ⟨by linarith [ht.2], by linarith⟩
  have hp := hX.sine_lower _ ht'
  rw [htX] at hp
  have ha : 0 ≤ primarySine g (2 * π - t) :=
    (mul_nonneg (by positivity) (sin_nonneg_of_mem_Icc ht')).trans hp
  rw [show 2*π - t = -t + 2*π by ring, primarySine_periodic, primarySine_odd] at ha
  exact (neg_nonneg.mp ha).trans_lt hpos

theorem J_pos (hX : Abel.ModelInverse X) (htX : ∀ t : ℝ, X t = g.X₀ t)
    (hgap : ∀ t ∈ Icc R π, (g.X₀ t).im = 0 ∧ (g.X₀ t).re ∈ Icc (π/2) π ∧
      t = (g.X₀ t).re + cot ((g.X₀ t).re / 2)) (hb : R < b) :
    0 < Abel.J (slitSine s) (primarySine g) b :=
  Abel.J_pos hX (slitSine_cont s) (primarySine_cont g) (primarySine_odd g)
    (primarySine_periodic g) (fun t => by rw [htX]; rfl) (primarySine_upper g)
    (primarySine_integral hgap) (fun _ ht => slitSine_lower s ht)
    (sine_at_R s) (fun _ ht => sine_lt s hX htX ht) hb

theorem abel_positive (hX : Abel.ModelInverse X) (htX : ∀ t : ℝ, X t = g.X₀ t)
    (hgap : ∀ t ∈ Icc R π, (g.X₀ t).im = 0 ∧ (g.X₀ t).re ∈ Icc (π/2) π ∧
      t = (g.X₀ t).re + cot ((g.X₀ t).re / 2)) (hb : R < b) :
    0 < AbelPrefix.transform (fun t => L s t / (t + 4)) R b := by
  have he : Abel.J (slitSine s) (primarySine g) b = ((b + 4) * exp 1) *
      AbelPrefix.transform (fun t => L s t / (t + 4)) R b := by
    rw [Abel.J, AbelPrefix.transform, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [Abel.k, L_sine]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp
  have hp := J_pos s hX htX hgap hb
  rw [he] at hp
  have hb' := R_pos.trans hb
  exact pos_of_mul_pos_right hp (by positivity)

end Krzyz.Profile
