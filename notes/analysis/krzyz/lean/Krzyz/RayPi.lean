module

public import Krzyz.RayPiKernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Lower bound at π for the contour proof of the Abel estimate

The uniform quadratic minorant integrates to 161/150. The upper-half-plane
hypotheses enter only through the boundary estimates and ray integrability.
-/

open Set MeasureTheory Real
@[expose] public section
noncomputable section
namespace Krzyz.Abel

namespace RayPi

/-- A common minorant for the negative real part of the integrand at π. -/
def minorant (y : ℝ) : ℝ := 23 / 20 * (exp (-y) - 1 / 30 * (exp (-y) * y ^ 2))

private lemma second_moment :
    (∫ y : ℝ in Ioi 0, exp (-y) * y ^ 2) = 2 := by
  have h := Gamma_eq_integral (show (0 : ℝ) < (↑(2 : ℕ) : ℝ) + 1 by norm_num)
  rw [Gamma_nat_eq_factorial, add_sub_cancel_right] at h
  simp_rw [rpow_natCast] at h
  norm_num [Nat.factorial] at h
  exact h.symm

lemma minorant_integral :
    IntegrableOn minorant (Ioi 0) ∧ (∫ y in Ioi 0, minorant y) = 161 / 150 := by
  have h₂ : Integrable (fun y : ℝ => exp (-y) * y ^ 2) (volume.restrict (Ioi 0)) := by
    by_contra h
    have he := second_moment
    rw [integral_undef h] at he
    norm_num at he
  have h₁ : Integrable (fun y : ℝ => exp (-y)) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_neg_Ioi 0
  refine ⟨(h₁.sub (h₂.const_mul (1 / 30 : ℝ))).const_mul _, ?_⟩
  unfold minorant
  rw [integral_const_mul, integral_sub h₁ (h₂.const_mul (1 / 30 : ℝ)),
    integral_const_mul, integral_exp_neg_Ioi_zero, second_moment]
  norm_num

lemma minorant_le {V : ℂ → ℂ} {b y : ℝ} (hv : Bounds V) (hb : 7.5 ≤ b) (hy : 0 ≤ y) :
    minorant y ≤ -(V ((π : ℂ) + y * Complex.I) * kernel b ((π : ℂ) + y * Complex.I) *
      Complex.I).re := by
  obtain ⟨hk, hbound⟩ := kernel_lower hb y
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, hv.re y hy,
    mul_zero, zero_mul, mul_one, zero_sub, zero_add, neg_neg]
  calc
    _ = exp (-y) * (23 / 20 * (1 - y ^ 2 / 30)) := by unfold minorant; ring
    _ ≤ exp (-y) * (C * (kernel b ((π : ℂ) + y * Complex.I)).re) :=
      mul_le_mul_of_nonneg_left hbound (exp_pos _).le
    _ = C * exp (-y) * (kernel b ((π : ℂ) + y * Complex.I)).re := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hv.im y hy) hk

end RayPi

/-- Contribution of the upward ray through π for all b ≥ 7.5. -/
theorem ray_pi_lower {V : ℂ → ℂ} {b : ℝ} (hv : Bounds V) (hb : 7.5 ≤ b)
    (hi : IntegrableOn (fun y : ℝ => V ((π : ℂ) + y * Complex.I) *
      kernel b ((π : ℂ) + y * Complex.I) * Complex.I) (Ioi (0 : ℝ))) :
    1.07 < -(ray V b π).re := by
  obtain ⟨hm, he⟩ := RayPi.minorant_integral
  unfold ray
  rw [← RCLike.re_eq_complex_re, ← integral_re hi, ← integral_neg]
  exact lt_of_lt_of_le (by rw [he]; norm_num : (1.07 : ℝ) < ∫ y in Ioi 0, RayPi.minorant y)
    (integral_mono_ae hm hi.re.neg ((ae_restrict_mem measurableSet_Ioi).mono
      fun _ hy => RayPi.minorant_le hv hb (le_of_lt hy)))

end Krzyz.Abel
