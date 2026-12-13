module

public import Krzyz.Primary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Positivity on the primary sheet

A termwise estimate gives Re Q'(z) > 0 even when Q(z) is real,
provided z is still in the upper half-plane. This includes the open
arcs and does not assume any global critical-point information.
-/

open Set Filter Topology Complex
@[expose] public section
noncomputable section
namespace Krzyz.Phase
open Krzyz.Slit (upper upper_open)

variable {n N : ℕ} {f : ℂ → ℂ} (a : Atoms N f) {z : ℂ}

private lemma cayley_re (w : ℂ) :
    ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, div_re]
  simp only [one_re, one_im, sub_re, add_re, sub_im, add_im, normSq_apply]
  ring

private lemma sinh_factor (b : ℝ) :
    Real.sinh b * (2 * Real.exp (-b)) = 1 - Real.exp (-b) ^ 2 := by
  rw [Real.sinh_eq, Real.exp_neg]
  field_simp

lemma term_slope_norm {v : ℂ} (hv : ‖v‖ = 1) (n : ℕ) (z : ℂ) :
    Real.sinh (z.im / n) * ‖-2 * (v * lift n z) / (1 - v * lift n z) ^ 2‖ =
      (term n v z).re := by
  rw [term, herglotz, cayley_re, norm_div, norm_pow, norm_mul, norm_neg, norm_ofNat,
    norm_mul, hv, one_mul, lift_norm, neg_div, ← mul_div_assoc, sinh_factor]

theorem slope_estimate (hn : 1 ≤ n) (hz : z ∈ upper) :
    Real.sinh (z.im / n) * ‖slope a n (lift n z) + n‖ ≤ (Y a n z).im := by
  have hp : 0 < z.im / n := div_pos hz (by positivity)
  rw [slope, sub_add_cancel, Y, I_mul_im, re_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sinh_pos_iff.mpr hp).le)
  rw [Finset.mul_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  rw [norm_mul, Complex.norm_of_nonneg (a.positive j).le, mul_left_comm, term_slope_norm (a.unit j)]
  simp

/-- Re Q' is positive on and above the lifted boundary, at positive height. -/
theorem re_deriv_pos (hn : 1 ≤ n) (hz : z ∈ upper) (hq : 0 ≤ (Q a n z).im) :
    0 < (deriv (Q a n) z).re := by
  have hn' : (0 : ℝ) < n := by positivity
  have hb : 0 < z.im / n := div_pos hz hn'
  have hlt := (div_lt_iff₀ hn').mp (Real.self_lt_sinh_iff.mpr hb)
  rw [Q, sub_im] at hq
  have hs := (slope_estimate a hn hz).trans (sub_nonneg.mp hq)
  have hnorm := lt_of_mul_lt_mul_left (hs.trans_lt hlt) (Real.sinh_pos_iff.mpr hb).le
  have hr := (Complex.re_le_norm _).trans_lt hnorm
  rw [add_re, natCast_re] at hr
  rw [(hasDerivAt_Q a hn (regular_nonreal a hn (ne_of_gt hz))).deriv,
    ← Complex.ofReal_natCast, div_ofReal_re, neg_re]
  exact div_pos (by linarith) hn'

private lemma inv_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < w⁻¹.re := by
  have hn : w ≠ 0 := by intro h; simp [h] at hw
  rw [inv_re]
  exact div_pos hw (normSq_pos.mpr hn)

namespace IsPrimary

variable {a} {X : ℂ → ℂ} (h : IsPrimary a n X)

include h

theorem derivative (hn : 1 ≤ n) {q : ℂ} (hq : q ∈ upper) :
    deriv X q = (deriv (Q a n) (X q))⁻¹ ∧ 0 < (deriv X q).re := by
  obtain ⟨hz, hv, _⟩ := h.2 q hq
  have ha := analytic_Q a (regular_nonreal a hn (ne_of_gt hz))
  have he : id =ᶠ[𝓝 q] Q a n ∘ X := by
    filter_upwards [upper_open.mem_nhds hq] with w hw using (h.2 w hw).2.1.symm
  have hd := ((ha.differentiableAt.hasDerivAt.comp q
    (h.1 q hq).differentiableAt.hasDerivAt).congr_of_eventuallyEq he).unique (hasDerivAt_id _)
  have hd' := (inv_eq_of_mul_eq_one_right hd).symm
  refine ⟨hd', ?_⟩
  rw [hd']
  exact inv_re_pos (re_deriv_pos a hn hz (hv.symm ▸ (show 0 < q.im from hq).le))

/-- Through every positive-height point mapping to the real line, the
primary inverse extends analytically with positive real derivative part.
The final germ equality records agreement on the upper side. -/
theorem continuation (hn : 1 ≤ n) (hz : z ∈ upper) {t : ℝ} (ht : Q a n z = t) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G t ∧ G t = z ∧ Q a n ∘ G =ᶠ[𝓝 (t : ℂ)] id ∧
      0 < (deriv G t).re ∧ ∀ᶠ w in 𝓝[upper] (t : ℂ), G =ᶠ[𝓝 w] X := by
  have hp := re_deriv_pos a hn hz (by simp [ht])
  have ha := analytic_Q a (regular_nonreal a hn (ne_of_gt hz))
  have hd := ha.hasStrictDerivAt
  have hnz : deriv (Q a n) z ≠ 0 := by intro he; simp [he] at hp
  let G := hd.localInverse (Q a n) (deriv (Q a n) z) z hnz
  have hg : AnalyticAt ℂ G (Q a n z) := ha.analyticAt_localInverse hnz
  have hv : G (Q a n z) = z := (hd.eventually_left_inverse hnz).self_of_nhds
  have hi : Q a n ∘ G =ᶠ[𝓝 (Q a n z)] id := hd.eventually_right_inverse hnz
  have hg' : deriv G (Q a n z) = (deriv (Q a n) z)⁻¹ := (hd.to_localInverse hnz).hasDerivAt.deriv
  rw [← ht]
  refine ⟨G, hg, hv, hi, hg'.symm ▸ inv_re_pos hp, ?_⟩
  have hmem := hg.continuousAt.eventually (upper_open.eventually_mem (hv.symm ▸ hz))
  filter_upwards [self_mem_nhdsWithin, (hmem.and hi).eventually_nhds.filter_mono
    nhdsWithin_le_nhds] with w hw hnear
  filter_upwards [hnear, upper_open.mem_nhds hw] with y hy hy'
  exact (h.2 y hy').2.2.1 _ hy.1 hy.2

end IsPrimary
end Krzyz.Phase
