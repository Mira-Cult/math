module

public import Krzyz.AverageDifferentiation

/-!
# Continuity of the interval average at the ends in §5

Away from a fixed neighborhood of an endpoint e the density at x
is bounded by a constant times W(x) times the density at a fixed
interior point. Hence the integral of the boundary oscillation is
small near the endpoint. The interior case follows by differentiation.
-/

open Set Filter Topology MeasureTheory
@[expose] public section
noncomputable section
namespace Krzyz.Average

variable {l r e x y t M ε δ : ℝ} {F : ℝ → ℝ}

namespace Regularity

private lemma weight_zero (hlr : l < r) (he : e ∉ Ioo l r) : W l r e = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  by_cases h : e ≤ l
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (h.trans hlr.le))
  · have hr : r ≤ e := le_of_not_gt fun h' => he ⟨lt_of_not_ge h, h'⟩
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hlr.le.trans hr)) (sub_nonpos.mpr hr)

/-- The distance ratio is bounded uniformly over exterior points away from e. -/
private lemma ratio_away (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (hδ : 0 < δ)
    (he : |x - e| < δ / 2) (ht : δ ≤ |t - e|) :
    |y - t| ≤ (1 + (r - l) / (δ / 2)) * |x - t| := by
  have hd : δ / 2 ≤ |x - t| := by
    have h := abs_sub_le t x e
    rw [abs_sub_comm t x] at h
    linarith
  have hxy : |y - x| ≤ r - l := abs_le.mpr
    ⟨by linarith [hy.1, hx.2], by linarith [hx.1, hy.2]⟩
  have hrl : 0 < r - l := sub_pos.mpr (lt_trans hx.1 hx.2)
  have hbound := mul_le_mul_of_nonneg_left hd (div_nonneg hrl.le (half_pos hδ).le)
  rw [div_mul_cancel₀ _ (half_pos hδ).ne'] at hbound
  linarith [abs_sub_le y x t]

/-- A pointwise majorant with separate near and far contributions. -/
private lemma oscillation (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (ht : t ∈ outside l r)
    (hB : ∀ t, |F t| ≤ M) (hε : 0 < ε) (hδ : 0 < δ)
    (hlocal : ∀ t, |t - e| < δ → |F t - F e| < ε) (he : |x - e| < δ / 2) :
    ‖density l r x t * (F e - F t)‖ ≤ ε * density l r x t +
      ((1 + (r - l) / (δ / 2)) / W l r y * (2 * M) * W l r x) * density l r y t := by
  have hp := positive hx ht
  have hq := positive hy ht
  have hw := weight_pos hx
  have hv := weight_pos hy
  have hm := (abs_nonneg (F t)).trans (hB t)
  have hr := sub_pos.mpr (lt_trans hx.1 hx.2)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp, abs_sub_comm (F e)]
  rcases lt_or_ge |t - e| δ with h | h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hlocal t h).le hp.le
  · apply le_add_of_nonneg_of_le (mul_nonneg hε.le hp.le)
    have hd := compare_density hx hy ht (ratio_away hx hy hδ he h)
    have hdiff : |F t - F e| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hB t, hB e])
    calc
      _ ≤ (W l r x * (1 + (r - l) / (δ / 2)) / W l r y * density l r y t) *
          (2 * M) := mul_le_mul hd hdiff (abs_nonneg _) (hp.le.trans hd)
      _ = _ := by ring

variable (hm : ∀ z ∈ Ioo l r, ∫ t in outside l r, density l r z t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
include hm hF hB

private lemma average_oscillation (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r)
    (hε : 0 < ε) (hδ : 0 < δ) (hlocal : ∀ t, |t - e| < δ → |F t - F e| < ε)
    (he : |x - e| < δ / 2) :
    |H l r F x - F e| ≤ ε + (1 + (r - l) / (δ / 2)) / W l r y * (2 * M) * W l r x := by
  let C := (1 + (r - l) / (δ / 2)) / W l r y * (2 * M) * W l r x
  let g (t : ℝ) := ε * density l r x t + C * density l r y t
  have hg : Integrable g (volume.restrict (outside l r)) :=
    ((integrable_of_mass (hm x hx)).const_mul ε).add ((integrable_of_mass (hm y hy)).const_mul C)
  have hi : ∫ t in outside l r, g t = ε + C := by
    unfold g
    rw [integral_add ((integrable_of_mass (hm x hx)).const_mul ε)
      ((integrable_of_mass (hm y hy)).const_mul C), integral_const_mul, integral_const_mul,
      hm x hx, hm y hy, mul_one, mul_one]
  rw [abs_sub_comm, ← congrFun (const_sub hm hF hB (F e)) x, H, ite_eq_left hx, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg ?_).trans_eq hi
  exact ae_exterior.mono fun _ ht => oscillation hx hy ht hB hε hδ hlocal he

/-- Off the open interval, including both endpoints, the average is continuous. -/
lemma continuousAt_exterior (hlr : l < r) (he : e ∉ Ioo l r) : ContinuousAt (H l r F) e := by
  have hy : (l + r) / 2 ∈ Ioo l r := ⟨by linarith, by linarith⟩
  refine Metric.continuousAt_iff.mpr ?_
  intro ε hε
  obtain ⟨δ, hδ, hlocal⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := e)) _ (half_pos hε)
  simp only [Real.dist_eq] at hlocal
  let C := (1 + (r - l) / (δ / 2)) / W l r ((l + r) / 2) * (2 * M)
  have hc : ContinuousAt (fun x => C * W l r x) e := by unfold W; fun_prop
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.mp hc _ (half_pos hε)
  simp only [weight_zero hlr he, mul_zero, Real.dist_eq, sub_zero] at hη'
  refine ⟨min (δ / 2) η, lt_min (half_pos hδ) hη, ?_⟩
  intro x hx
  rw [Real.dist_eq] at hx
  obtain ⟨hd, hsmall⟩ := lt_min_iff.mp hx
  have hf : H l r F e = F e := ite_eq_right he
  rw [hf, Real.dist_eq]
  by_cases hin : x ∈ Ioo l r
  · have hav := average_oscillation (e := e) hm hF hB hin hy (half_pos hε) hδ (@hlocal) hd
    have hbound : C * W l r x < ε / 2 := lt_of_le_of_lt (le_abs_self _) (hη' hsmall)
    exact hav.trans_lt (by change ε / 2 + C * W l r x < ε; linarith)
  · rw [H, ite_eq_right hin]
    exact (hlocal (hd.trans (half_lt_self hδ))).trans (half_lt_self hε)

end Regularity

/-- The interval average of any bounded continuous function is continuous on ℝ. -/
theorem H_continuous_of_mass (hm : ∀ z ∈ Ioo l r, ∫ t in outside l r, density l r z t = 1)
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M) : Continuous (H l r F) := by
  by_cases hlr : l < r
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ Ioo l r
    · exact (H_differentiableAt_of_mass hm hF hB hx).continuousAt
    · exact Regularity.continuousAt_exterior hm hF hB hlr hx
  · have he : H l r F = F := by
      funext x
      exact ite_eq_right (fun hx : x ∈ Ioo l r => hlr (lt_trans hx.1 hx.2))
    exact he.symm ▸ hF

end Krzyz.Average
