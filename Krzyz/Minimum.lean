module

public import Krzyz.AverageContinuity
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Applying the average estimate at a negative minimum in a model gap -/

open Set Filter Topology MeasureTheory Real
@[expose] public section
noncomputable section
namespace Krzyz.Average

variable {l r x M : ℝ} {F : ℝ → ℝ}

/-- A strictly positive value of sin x is enough to force a short side. -/
theorem short_side_of_negative_min
    (hm : ∀ z ∈ Ioo l r, ∫ t in outside l r, density l r z t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M) (h1 : ∀ t, F t ≤ 1)
    (hx : x ∈ Ioo l r) (hs : 0 < sin x)
    (hneg : -cos x < H l r F x)
    (hmin : IsLocalMin (fun y => -cos y - H l r F y) x) :
    min (x - l) (r - x) < (1 + cos x) / sin x := by
  have hd := (H_differentiableAt_of_mass hm hF hB hx).hasDerivAt
  have heq : deriv (H l r F) x = sin x := by
    have h := hmin.hasDerivAt_eq_zero ((hasDerivAt_cos x).neg.sub hd)
    linarith
  have hab := abs_deriv_H_le_of_mass hm hF hB h1 hx
  rw [heq, abs_of_pos hs] at hab
  have ha := sub_pos.mpr hx.1
  have hb := sub_pos.mpr hx.2
  let d := min (x - l) (r - x)
  have hpos : 0 < d := lt_min ha hb
  have hrec : (1 / (x - l) + 1 / (r - x)) / 2 ≤ 1 / d := by
    linarith [one_div_le_one_div_of_le hpos (min_le_left _ _),
      one_div_le_one_div_of_le hpos (min_le_right _ _)]
  have hm1 : 0 ≤ 1 - H l r F x := sub_nonneg.mpr (H_le_of_mass hm hF hB h1 x)
  have hsin : sin x < (1 + cos x) / d := by
    refine (hab.trans (mul_le_mul_of_nonneg_right hrec hm1)).trans_lt ?_
    rw [one_div, inv_mul_eq_div]
    exact div_lt_div_of_pos_right (by linarith) hpos
  rw [lt_div_iff₀ hpos, mul_comm] at hsin
  exact (lt_div_iff₀ hs).mpr hsin

private lemma sin_one_lower : (91 : ℝ) / 109 < sin 1 := by
  have hs : 23 / 48 < sin (1 / 2) := by
    linarith [sin_gt_sub_cube (show (0 : ℝ) < 1 / 2 by norm_num)]
  have hc : 1339 / 1536 ≤ cos (1 / 2) := by
    have h := (abs_le.mp (cos_bound (x := 1 / 2) (by norm_num))).1
    norm_num at h
    linarith
  have he := sin_two_mul (1 / 2)
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at he
  have hprod := mul_lt_mul_of_pos_right hs
    (show 0 < cos (1 / 2) by linarith)
  linarith

/-- A bound for the trigonometric ratio in the right half of the gap.
The estimate sin(1) > 91/109 allows the final comparison to be squared. -/
theorem gap_ratio_lt (hr : 1 + π / 2 < x) (hx : x < π) :
    (1 + cos x) / sin x < 3 / 10 := by
  have hcos := cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ 1 + π / 2 by positivity) hx.le hr.le
  rw [cos_add_pi_div_two] at hcos
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < x by linarith [pi_pos]) hx
  have h1 : 0 < 1 + cos x := by
    have h := neg_one_le_cos x
    by_contra! hn
    have heq : cos x = -1 := by linarith
    nlinarith [sin_sq_add_cos_sq x]
  have hn : 91 + 109 * cos x < 0 := by linarith [sin_one_lower]
  have hsquare : (1 + cos x) ^ 2 < (3 / 10 * sin x) ^ 2 := by
    nlinarith [mul_neg_of_pos_of_neg h1 hn, sin_sq_add_cos_sq x]
  rw [div_lt_iff₀ hs]
  nlinarith

variable {ψ : ℝ → ℝ}
variable (hm : ∀ z ∈ Ioo l r, ∫ t in outside l r, density l r z t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
include hm hF hB

/-- A negative value of the comparison is witnessed by a negative local
minimum in the open interval. At the ends the average is exactly F. -/
theorem exists_negative_min (hψ : Continuous ψ) (hp : ∀ y, 0 ≤ ψ y)
    (hneg : F x + ψ x - H l r F x < 0) :
    ∃ z ∈ Ioo l r, F z + ψ z - H l r F z < 0 ∧
      IsLocalMin (fun y => F y + ψ y - H l r F y) z := by
  have inside (y : ℝ) (h : F y + ψ y - H l r F y < 0) : y ∈ Ioo l r := by
    by_contra hy
    rw [H, ite_eq_right hy] at h
    linarith [hp y]
  have hx := inside x hneg
  have hc : Continuous (fun y => F y + ψ y - H l r F y) :=
    (hF.add hψ).sub (H_continuous_of_mass hm hF hB)
  have hx' := Ioo_subset_Icc_self hx
  obtain ⟨z, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hx'⟩ hc.continuousOn
  have hz : F z + ψ z - H l r F z < 0 := lt_of_le_of_lt (hmin hx') hneg
  have hi := inside z hz
  exact ⟨z, hi, hz, hmin.isLocalMin (Icc_mem_nhds hi.1 hi.2)⟩

/-- At a negative minimum in the reduced gap, one end of the interval is
strictly less than 3/10 away. The case x = π is excluded by H F ≤ 1. -/
theorem short_side_of_gap_min (h1 : ∀ t, F t ≤ 1)
    (hx : x ∈ Ioo l r) (hgap : x ∈ Ioc (1 + π / 2) π)
    (hψ : ∀ᶠ y in 𝓝 x, ψ y = 0) (hcos : ∀ᶠ y in 𝓝 x, F y = -cos y)
    (hneg : F x + ψ x - H l r F x < 0)
    (hmin : IsLocalMin (fun y => F y + ψ y - H l r F y) x) :
    min (x - l) (r - x) < 3 / 10 := by
  have ha : -cos x < H l r F x := by
    rw [hψ.self_of_nhds, hcos.self_of_nhds, add_zero] at hneg
    exact sub_neg.mp hneg
  have hπ : x < π := by
    rcases hgap.2.eq_or_lt with he | he
    · rw [he, cos_pi, neg_neg] at ha
      exact False.elim (ha.not_ge (H_le_of_mass hm hF hB h1 π))
    · exact he
  have hs := sin_pos_of_pos_of_lt_pi (lt_trans (by positivity) hgap.1) hπ
  refine (short_side_of_negative_min hm hF hB h1 hx hs ha ?_).trans (gap_ratio_lt hgap.1 hπ)
  apply hmin.congr
  filter_upwards [hψ, hcos] with y hψy hFy
  simp [hψy, hFy]

end Krzyz.Average
