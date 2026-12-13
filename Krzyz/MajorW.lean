module

public import Krzyz.Radial

/-!
# The modulus and upper half-disk estimates for the inverse

In the contour argument, the model inverse takes values in the closed
upper half-plane. Its exponential solves the disk equation even on the
boundary. The Cayley quotient gives the modulus estimate, sharp on
the negative radius. Its sign on the upper half-disk follows by
continuity along each radius.
-/

open Set Complex
open scoped Real ComplexConjugate

@[expose] public section
noncomputable section
namespace Krzyz.Abel

private lemma cayley_re (a : ℂ) :
    ((1 + a) / (1 - a)).re = (1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 := by
  rw [div_re, ← add_div, Complex.sq_norm, Complex.sq_norm]
  congr 1
  simp only [add_re, sub_re, add_im, sub_im, one_re, one_im, normSq_apply]
  ring

private lemma cayley_bound {a : ℂ} (ha : ‖a‖ ≤ 1) (hne : a ≠ 1) :
    (1 - ‖a‖) / (1 + ‖a‖) ≤ ((1 + a) / (1 - a)).re := by
  have hp : 0 < ‖1 - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hn : ‖1 - a‖ ≤ 1 + ‖a‖ := by simpa using norm_sub_le 1 a
  rw [cayley_re]
  calc
    _ = (1 - ‖a‖ ^ 2) / (1 + ‖a‖) ^ 2 := by
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_left
      (by nlinarith [norm_nonneg a]) (sq_pos_of_pos hp)
      (pow_le_pow_left₀ hp.le hn 2)

namespace ModelInverse

variable {X : ℂ → ℂ} (hX : ModelInverse X)

include hX

theorem w_ne_one {q : ℂ} (hq : 0 ≤ q.im) : w X q ≠ 1 := by
  simpa only [Profile.node_eq, one_mul, Phase.lift, Nat.cast_one, div_one, w, z]
    using hX.regular q hq 0

/-- The fixed point equation holds also on the unit circle. -/
theorem w_eq {q : ℂ} (hq : 0 ≤ q.im) :
    w X q = z q * Complex.exp (-((1 + w X q) / (1 - w X q))) := by
  have he := hX.value q hq
  simp only [Phase.Q, Phase.Y, Fin.sum_univ_one, Profile.mass_eq,
    ofReal_one, one_mul, Phase.term, Profile.node_eq, herglotz, Phase.lift,
    Nat.cast_one, div_one] at he
  have hi : I * X q = I * q + -((1 + w X q) / (1 - w X q)) := by
    have hj := congrArg (I * ·) he
    rw [mul_sub, ← mul_assoc, I_mul_I, neg_one_mul] at hj
    exact sub_eq_iff_eq_add.mp hj
  exact (congrArg Complex.exp hi).trans (Complex.exp_add _ _)

theorem norm_w_le_one {q : ℂ} (hq : 0 ≤ q.im) : ‖w X q‖ ≤ 1 := by
  rw [w, z, norm_exp, I_mul_re, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (hX.height q hq)

private lemma norm_w_mul {q : ℂ} (hq : 0 ≤ q.im) :
    ‖w X q‖ * Real.exp ((1 + w X q) / (1 - w X q)).re = ‖z q‖ := by
  have hn := congrArg norm (hX.w_eq hq)
  rw [norm_mul, norm_exp, neg_re, Real.exp_neg] at hn
  rw [hn, mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]

theorem T_norm_w_le {q : ℂ} (hq : 0 ≤ q.im) : T ‖w X q‖ ≤ ‖z q‖ := by
  rw [T, ← hX.norm_w_mul hq]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp_of_le
    (cayley_bound (hX.norm_w_le_one hq) (hX.w_ne_one hq))) (norm_nonneg _)

theorem norm_w_le {q : ℂ} (hq : 0 ≤ q.im) : ‖w X q‖ ≤ ‖z q‖ := by
  refine le_trans ?_ (hX.T_norm_w_le hq)
  have hn : 0 ≤ (1 - ‖w X q‖) / (1 + ‖w X q‖) :=
    div_nonneg (sub_nonneg.mpr (hX.norm_w_le_one hq)) (by positivity)
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr hn)

omit hX in
private lemma radial_real_upper {t r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    radial (t : ℂ) r ∈ Slit.upper := by
  simpa [Slit.upper, radial] using Real.log_neg hr.1 hr.2

omit hX in
private lemma radial_real_nonneg {t r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    0 ≤ (radial (t : ℂ) r).im := by
  simpa [radial] using Real.log_nonpos hr.1.le hr.2

omit hX in
private lemma norm_z_radial_real (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖z (radial (t : ℂ) r)‖ = r := by
  simp [z, norm_exp, radial, Real.exp_log hr]

/-- The vertical line through π is fixed by reflection in that line. -/
theorem re_X_radial_pi {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    (X (radial (π : ℂ) r)).re = π := by
  rcases hr.2.eq_or_lt with he | hl
  · simp [he, radial, hX.pi]
  let q := radial (π : ℂ) r
  have hq : q ∈ Slit.upper := radial_real_upper ⟨hr.1, hl⟩
  have hrq : q.re = π := by simp [q, radial]
  have hu := hX.primary.2 q hq
  have hp : -conj (X q) + (Phase.period 1 : ℂ) ∈ Slit.upper := by
    simpa [Slit.upper] using hu.1
  have h : Phase.Q Profile.atoms 1 (-conj (X q) + (Phase.period 1 : ℂ)) = q := by
    rw [Phase.periodic _ (by decide), Profile.Q_neg, Phase.conj_Q, hu.2.1]
    apply Complex.ext
    · simp [Phase.period, hrq]
      ring
    · simp
  have he := congrArg Complex.re (hu.2.2.1 _ hp h)
  simp [Phase.period] at he
  change (X q).re = π
  linarith

/-- At a negative radius the inverse exponential is negative real. -/
theorem w_radial_pi {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    w X (radial (π : ℂ) r) = -(U X r : ℂ) := by
  rw [U, ite_eq_right hr.1.ne']
  apply Complex.ext
  · simp [w, z, norm_exp, exp_re, hX.re_X_radial_pi hr]
  · simp [w, z, exp_im, hX.re_X_radial_pi hr]

theorem U_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : U X r ∈ Icc (0 : ℝ) 1 := by
  rcases hr.1.eq_or_lt with he | hp
  · simp [← he, U]
  rw [U, ite_eq_right hp.ne']
  exact ⟨norm_nonneg _, hX.norm_w_le_one (radial_real_nonneg ⟨hp, hr.2⟩)⟩

/-- Equality in the modulus estimate on the negative radius. -/
theorem T_U {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : T (U X r) = r := by
  rcases hr.1.eq_or_lt with he | hp
  · simp [← he, U, T]
  have hi : r ∈ Ioc (0 : ℝ) 1 := ⟨hp, hr.2⟩
  have h := hX.norm_w_mul (q := radial (π : ℂ) r) (radial_real_nonneg hi)
  have hn : ‖w X (radial (π : ℂ) r)‖ = U X r := by rw [U, ite_eq_right hp.ne']
  rw [norm_z_radial_real _ hp, hn, hX.w_radial_pi hi, sub_neg_eq_add, ← sub_eq_add_neg,
    ← ofReal_one, ← ofReal_sub, ← ofReal_add, ← ofReal_div, ofReal_re] at h
  exact h

private lemma im_w_of_real {t : ℝ} (ht : t ∈ Icc (0 : ℝ) π) :
    0 ≤ (w X (t : ℂ)).im := by
  rw [w, z, exp_im, I_mul_im]
  exact mul_nonneg (Real.exp_nonneg _) (Real.sin_nonneg_of_mem_Icc (hX.arc t ht))

/-- A real value of the inverse exponential forces the original
exponential to be real, which excludes the open upper semicircle. -/
theorem im_w_radial_ne_zero {t r : ℝ} (ht : t ∈ Ioo (0 : ℝ) π)
    (hr : r ∈ Ioc (0 : ℝ) 1) : (w X (radial t r)).im ≠ 0 := by
  let q := radial (t : ℂ) r
  have hq : 0 ≤ q.im := radial_real_nonneg hr
  have hrq : q.re = t := by simp [q, radial]
  intro he
  change (w X q).im = 0 at he
  rw [w, z, exp_im, I_mul_im, mul_eq_zero] at he
  have hs := he.resolve_left (Real.exp_pos _).ne'
  have hv := Profile.Q_re (X q)
  rw [hX.value q hq, hrq, hs, zero_div, add_zero] at hv
  exact (Real.sin_pos_of_mem_Ioo ht).ne' (hv.symm ▸ hs)

private lemma im_w_radial_zero_angle {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (w X (radial (0 : ℂ) r)).im = 0 := by
  let q := radial (0 : ℂ) r
  have hq : q ∈ Slit.upper := by simpa [q] using radial_real_upper (t := 0) hr
  have hrq : q.re = 0 := by simp [q, radial]
  have hu := hX.primary.2 q hq
  have hp : -conj (X q) ∈ Slit.upper := by simpa [Slit.upper] using hu.1
  have h : Phase.Q Profile.atoms 1 (-conj (X q)) = q := by
    rw [Profile.Q_neg, Phase.conj_Q, hu.2.1]
    exact Complex.ext (by simp [hrq]) (by simp)
  have he := congrArg Complex.re (hu.2.2.1 _ hp h)
  simp only [neg_re, conj_re] at he
  have hrx : (X q).re = 0 := by linarith
  change (w X q).im = 0
  simp [w, z, exp_im, hrx]

/-- The inverse exponential preserves the upper half of the closed
disk along every nonzero radius. -/
theorem im_w_radial_nonneg {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) π)
    (hr : r ∈ Ioc (0 : ℝ) 1) : 0 ≤ (w X (radial t r)).im := by
  rcases hr.2.eq_or_lt with he | hl
  · simpa [he, radial] using hX.im_w_of_real ht
  rcases ht.1.eq_or_lt with he | hp
  · rw [← he, ofReal_zero, hX.im_w_radial_zero_angle ⟨hr.1, hl⟩]
  rcases ht.2.eq_or_lt with he | ht'
  · rw [he, hX.w_radial_pi hr]
    simp
  have hlog : ContinuousOn Real.log (Icc r 1) :=
    Real.continuousOn_log.mono fun _ hs => (hr.1.trans_le hs.1).ne'
  have hg : ContinuousOn (radial t) (Icc r 1) :=
    continuousOn_const.sub ((continuous_ofReal.comp_continuousOn hlog).mul continuousOn_const)
  have hm : MapsTo (radial t) (Icc r 1) (closure Slit.upper) := by
    intro s hs
    rw [Slit.upper, closure_setOfPred_lt_im]
    exact radial_real_nonneg ⟨hr.1.trans_le hs.1, hs.2⟩
  have hc : ContinuousOn (fun s => (w X (radial t s)).im) (Icc r 1) :=
    continuous_im.comp_continuousOn
      (continuous_exp.comp_continuousOn (continuousOn_const.mul (hX.cont.comp hg hm)))
  have h1 : 0 ≤ (w X (radial t 1)).im := by
    simpa [radial] using hX.im_w_of_real ht
  by_contra! hn
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hr.2 hc
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hn.le, h1⟩)
  exact hX.im_w_radial_ne_zero ⟨hp, ht'⟩ ⟨hr.1.trans_le hs.1, hs.2⟩ he

end ModelInverse
end Krzyz.Abel
