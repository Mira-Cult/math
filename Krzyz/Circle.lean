module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Double zeros on the unit circle

If the boundary values P(z)/zⁿ are real and nonnegative then the
polynomial P and its derivative vanish at every boundary zero.
-/

@[expose] public section
noncomputable section
namespace Krzyz

open Filter Topology Complex

lemma derivative_on_real_axis {g : ℂ → ℂ} {d : ℂ} (hd : HasDerivAt g d 0)
    (h0 : g 0 = 0) (h : ∀ t : ℝ, 0 ≤ (g t).re ∧ (g t).im = 0) :
    d = 0 := by
  have hr : IsLocalMin (fun t : ℝ => (g t).re) 0 := by
    filter_upwards with t
    simpa only [ofReal_zero, h0, zero_re] using (h t).1
  have hi : IsLocalMin (fun t : ℝ => (I * g t).re) 0 := by
    filter_upwards with t
    simp only [ofReal_zero, h0, mul_zero, zero_re, I_mul_re, (h t).2, neg_zero, le_refl]
  have hc : HasDerivAt g d ((0 : ℝ) : ℂ) := by simpa using hd
  apply Complex.ext
  · exact hr.hasDerivAt_eq_zero hc.real_of_complex
  · simpa using hi.hasDerivAt_eq_zero (hc.const_mul I).real_of_complex

theorem double_zero (n : ℕ) (P : Polynomial ℂ) {z : ℂ} (hz : ‖z‖ = 1)
    (h0 : P.eval z = 0)
    (h : ∀ w : ℂ, ‖w‖ = 1 → ∃ r : ℝ, 0 ≤ r ∧ P.eval w = w ^ n * r) :
    P.derivative.eval z = 0 := by
  have zn : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact zero_lt_one)
  let u (t : ℂ) := z * Complex.exp (t * I)
  have hu : u 0 = z := by simp [u]
  have hunit (t : ℝ) : ‖u t‖ = 1 := by simp [u, hz, norm_exp_ofReal_mul_I]
  have hdu : HasDerivAt u (z * I) 0 := by
    simpa [u] using (((hasDerivAt_id' (0 : ℂ)).mul_const I).cexp.const_mul z)
  have hden : u 0 ^ n ≠ 0 := by rw [hu]; exact pow_ne_zero n zn
  have hd := ((P.hasDerivAt _).comp 0 hdu).fun_div (hdu.fun_pow n) hden
  have he := derivative_on_real_axis hd (by simp [hu, h0]) (by
    intro t
    obtain ⟨r, hr, hr'⟩ := h _ (hunit t)
    have hnz : u t ≠ 0 := norm_pos_iff.mp (by rw [hunit]; exact zero_lt_one)
    simp [hr', mul_div_cancel_left₀ _ (pow_ne_zero n hnz), hr])
  simpa [hu, h0, zn, pow_ne_zero n zn, Complex.I_ne_zero] using he

end Krzyz
