module

public import Krzyz.RayCombination
public import Krzyz.AbelLower
public import Krzyz.AbelF
public import Krzyz.AbelNumerics
public import Krzyz.AbelShort
public import Krzyz.AbelSine
public import Krzyz.ModelBounds

/-!
# The Abel estimate from the two rays and the real contribution

The first piece of the inequality follows by positivity. On the
second piece the linear bound for p suffices. The last piece uses
both rays, with a strict margin 0.14 + 1.76 − 1.89.
-/

open Real Set MeasureTheory
open Krzyz.Profile (R R_pos R_lt_pi)
@[expose] public section
noncomputable section
namespace Krzyz.Abel

variable {s p : ℝ → ℝ} {b : ℝ}

lemma intervalIntegrable_k (hc : Continuous s) (hb : R ≤ b) :
    IntervalIntegrable (fun t => s t * k b t) volume R b := by
  have hd : ContinuousOn (fun t => s t * (b + 4) / (t + 4)) (Icc R b) :=
    (hc.continuousOn.mul continuousOn_const).div (by fun_prop)
      (fun t ht => ne_of_gt (by linarith [R_pos, ht.1]))
  convert! AbelPrefix.intervalIntegrable_div_sqrt_sub hb hd using 1
  ext t
  unfold k
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma J_pos_initial (hs : Continuous s) (hp : Continuous p)
    (hl : R < b) (hr : b ≤ 2 * π)
    (hsp : ∀ t ∈ Ioc R (2 * π), p t < s t) :
    0 < J s p b := by
  rw [J, intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo]
  have hpos (t : ℝ) (ht : t ∈ Ioo R b) : 0 < (s t - p t) * k b t := by
    have he := sub_pos.mpr (hsp t ⟨ht.1, ht.2.le.trans hr⟩)
    have ht₀ := R_pos.trans ht.1
    have hb₀ := R_pos.trans hl
    have hd := sub_pos.mpr ht.2
    unfold k
    positivity
  have hi : IntegrableOn (fun t => (s t - p t) * k b t) (Ioo R b) := by
    have h := intervalIntegrable_iff.mp (intervalIntegrable_k (hs.sub hp) hl.le)
    exact h.mono_set (Ioo_subset_Ioc_self.trans Ioc_subset_uIoc)
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => (hpos t ht).le) hi).mpr ?_
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hl)).trans_le
    (measure_mono fun t ht => ⟨(hpos t ht).ne', ht⟩)

theorem J_pos {X : ℂ → ℂ} (hX : ModelInverse X)
    (hs : Continuous s) (hc : Continuous p) (ho : Function.Odd p)
    (hp : Function.Periodic p (2 * π)) (hval : ∀ t : ℝ, (Complex.sin (X t)).re = p t)
    (hu : ∀ t ∈ Icc 0 π, p t ≤ 3/2 * t)
    (hint : (∫ t in R..π, p t) = 1 - log 2)
    (hslo : ∀ t ∈ Ici R, 2/t + 2/t^3 ≤ s t)
    (hat : p R = s R) (hsp : ∀ t ∈ Ioc R (2*π), p t < s t)
    (hb : R < b) : 0 < J s p b := by
  rcases le_total b (2 * π) with h | h
  · exact J_pos_initial hs hc hb h hsp
  have hcomp (t) (ht : t ∈ Icc R π) : p t ≤ s t := by
    rcases ht.1.eq_or_lt with rfl | hR
    · exact hat.le
    exact (hsp t ⟨hR, ht.2.trans (by linarith [pi_pos])⟩).le
  have hj := J_lower h hs.continuousOn hc.continuousOn
    (fun _ ht => hslo _ ht.1) hcomp hint positive_correction_gt
  rcases le_total b 7.5 with he | he
  · have hl : ∀ t ∈ Icc 0 π, exp 1 / 2 * sin t ≤ p t :=
      fun t ht => (hX.sine_lower t ht).trans_eq (hval t)
    have hw := neg_integral_p_short hc ho hp hl hu ⟨h, by linarith⟩
    have hf := (F_two_pi_gt F_eq).trans_le (strictMonoOn_F.monotoneOn
      (le_refl _) h h)
    linarith
  have hh (t : ℝ) : (V X t).re = p t := by
    simp only [V, Complex.sub_re, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_cos, hval, Complex.ofReal_im, Complex.I_re]
    ring
  have hw := trace_weight_lt hX.regular_V hX.bounds hh he
  have hπ : 2 * π ≤ 7.5 := by linarith [Real.pi_lt_d2]
  have hf := (F_75_gt F_eq).trans_le
    (strictMonoOn_F.monotoneOn hπ h he)
  linarith

end Krzyz.Abel
