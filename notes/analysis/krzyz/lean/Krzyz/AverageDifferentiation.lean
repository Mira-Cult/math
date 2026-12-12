module

public import Krzyz.AverageDensity
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation of interval averages in §5

A neighborhood of each interior point admits a common integrable
majorant for the differentiated integrands. After differentiation,
use the pointwise sharp bound at the given point, with integrand 1 − F.
-/

open Set Filter Topology MeasureTheory
@[expose] public section
noncomputable section
namespace Krzyz.Average

variable {l r x y t M : ℝ} {F : ℝ → ℝ}

namespace Regularity

private lemma near_exterior
    (hy : |y - x| < min (x - l) (r - x) / 2) (ht : t ∈ outside l r) :
    |x - t| ≤ 2 * |y - t| := by
  have hd : min (x - l) (r - x) ≤ |x - t| := by
    rcases ht with h | h
    · exact (min_le_left _ _).trans ((sub_le_sub_left (le_of_lt h) _).trans (le_abs_self _))
    · rw [abs_sub_comm]
      exact (min_le_right _ _).trans ((sub_le_sub_right (le_of_lt h) _).trans (le_abs_self _))
  rw [abs_sub_comm y x] at hy
  linarith [abs_sub_le x y t]

/-- The neighborhood does not depend on the exterior variable. -/
private def window (l r x : ℝ) := {y | y ∈ Ioo l r ∧
    |y - x| < min (x - l) (r - x) / 2 ∧ W l r y < 2 * W l r x ∧ speed l r y < 2 * speed l r x}

private lemma window_mem (hx : x ∈ Ioo l r) : window l r x ∈ 𝓝 x := by
  have hs : ContinuousAt (speed l r) x := by
    have h1 := (sub_pos.mpr hx.1).ne'
    have h2 := (sub_pos.mpr hx.2).ne'
    unfold speed
    fun_prop (disch := assumption)
  have hw := (weight_derivative hx).continuousAt
  have hd := half_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  filter_upwards [Ioo_mem_nhds hx.1 hx.2, Metric.ball_mem_nhds x hd,
    hw.tendsto.eventually (gt_mem_nhds (show W l r x < 2 * W l r x by linarith [weight_pos hx])),
    hs.tendsto.eventually (gt_mem_nhds (show speed l r x < 2 * speed l r x by
      linarith [speed_pos hx]))] with y hy hdist hw' hs'
  exact ⟨hy, by simpa [Metric.mem_ball, Real.dist_eq] using hdist, hw', hs'⟩

private lemma bound_window (hx : x ∈ Ioo l r) (hy : y ∈ window l r x)
    (ht : t ∈ outside l r) (hB : ∀ t, |F t| ≤ M) :
    ‖density l r y t * rate l r y t * F t‖ ≤ (8 * speed l r x * M) * density l r x t := by
  obtain ⟨hy, hd, hw, hs⟩ := hy
  have hp := positive hx ht
  have hq := positive hy ht
  have hm : 0 ≤ M := (abs_nonneg _).trans (hB t)
  have hs' := speed_pos hx
  have hxy : density l r y t ≤ 4 * density l r x t := by
    refine (compare_density hy hx ht (near_exterior hd ht)).trans ?_
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (weight_pos hx)).mpr (by linarith)) hp.le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hq]
  calc
    _ ≤ (4 * density l r x t) * (2 * speed l r x) * M := by
      gcongr
      · exact (abs_rate_le hy ht).trans hs.le
      · exact hB t
    _ = _ := by ring

lemma derivative_integral (hx : x ∈ Ioo l r) (hm : ∫ t in outside l r, density l r x t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M) :
    HasDerivAt (H l r F) (∫ t in outside l r, density l r x t * rate l r x t * F t) x := by
  have hd (y : ℝ) : Measurable (density l r y) := by unfold density S; fun_prop
  have hr : Measurable (rate l r x) := by unfold rate; fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (outside l r))
    (F := fun y t => density l r y t * F t)
    (F' := fun y t => density l r y t * rate l r y t * F t)
    (bound := fun t => (8 * speed l r x * M) * density l r x t)
    (window_mem hx)
    (Eventually.of_forall fun y => ((hd y).mul hF.measurable).aestronglyMeasurable)
    (integrable_mul hm hF hB)
    (((hd x).mul hr).mul hF.measurable).aestronglyMeasurable
    (ae_exterior.mono fun _ ht _ hy => bound_window hx hy ht hB)
    ((integrable_of_mass hm).const_mul _)
    (ae_exterior.mono fun t ht _ hy => (density_derivative hy.1 ht).mul_const (F t))
  apply h.2.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact ite_eq_left hy

variable (hm : ∀ y ∈ Ioo l r, ∫ t in outside l r, density l r y t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
include hm hF hB

lemma const_sub (c : ℝ) :
    H l r (fun t => c - F t) = fun z => c - H l r F z := by
  funext z
  by_cases hz : z ∈ Ioo l r
  · simp only [H, ite_eq_left hz, mul_sub]
    rw [integral_sub ((integrable_of_mass (hm z hz)).mul_const c)
      (integrable_mul (hm z hz) hF hB), integral_mul_const, hm z hz, one_mul]
  · simp [H, hz]

lemma integral_deriv_le (hx : x ∈ Ioo l r) (hpos : ∀ t, 0 ≤ F t) :
    |deriv (H l r F) x| ≤ speed l r x * H l r F x := by
  rw [(derivative_integral hx (hm x hx) hF hB).deriv]
  have hm' := (integrable_mul (hm x hx) hF hB).const_mul (speed l r x)
  have he : ∫ t in outside l r, speed l r x * (density l r x t * F t) =
      speed l r x * H l r F x := by rw [integral_const_mul, H, ite_eq_left hx]
  rw [← he, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hm'
  filter_upwards [ae_exterior] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (positive hx ht), abs_of_nonneg (hpos t)]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_rate_le hx ht) (positive hx ht).le) (hpos t)).trans_eq
    (by ring)

end Regularity

open Regularity

variable (hm : ∀ y ∈ Ioo l r, ∫ t in outside l r, density l r y t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
include hm hF hB

/-- Interior differentiability of the average of a bounded continuous function. -/
theorem H_differentiableAt_of_mass (hx : x ∈ Ioo l r) :
    DifferentiableAt ℝ (H l r F) x :=
  (derivative_integral hx (hm x hx) hF hB).differentiableAt

/-- An upper bound on the boundary data bounds the average everywhere. -/
theorem H_le_of_mass {c : ℝ} (hc : ∀ t, F t ≤ c) (x : ℝ) : H l r F x ≤ c := by
  have he := congrFun (const_sub hm hF hB c) x
  rw [← sub_nonneg, ← he, H]
  split
  · rename_i hx
    exact integral_nonneg_of_ae (ae_exterior.mono fun t ht =>
      mul_nonneg (positive hx ht).le (sub_nonneg.mpr (hc t)))
  · exact sub_nonneg.mpr (hc x)

/-- The derivative estimate at an interior point in a gap of the model intervals. -/
theorem abs_deriv_H_le_of_mass (h1 : ∀ t, F t ≤ 1) (hx : x ∈ Ioo l r) :
    |deriv (H l r F) x| ≤ (1 / (x - l) + 1 / (r - x)) / 2 * (1 - H l r F x) := by
  have hb : ∀ t, |1 - F t| ≤ 1 + M := by
    intro t
    exact (abs_sub _ _).trans (add_le_add (by simp) (hB t))
  have h := integral_deriv_le (F := fun t => 1 - F t) hm (continuous_const.sub hF) hb hx
    (fun t => sub_nonneg.mpr (h1 t))
  have d := ((H_differentiableAt_of_mass hm hF hB hx).hasDerivAt.const_sub (1 : ℝ)).deriv
  rw [const_sub hm hF hB 1, d, abs_neg] at h
  exact h

end Krzyz.Average
