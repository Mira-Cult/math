module

public import Krzyz.Boundary
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Asymptotics

/-!
# Vanishing of horizontal integrals in the upper half-plane

For a holomorphic function with quadratic decay, close the segment
[-T,T] at height y by three sides at distance at least T from zero.
Each of these sides has length at most 2T, so its integral tends to zero.
-/

open Set MeasureTheory Filter Topology Bornology Asymptotics Complex

@[expose] public section
noncomputable section
namespace Krzyz.Slit

variable {F : ℂ → ℂ} {y : ℝ}

private lemma upper_decay
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    ∃ C > 0, ∃ R : ℝ, ∀ T : ℝ, R ≤ T → 0 < T → ∀ z ∈ upper, T ≤ ‖z‖ →
      ‖F z‖ ≤ C / T ^ 2 := by
  obtain ⟨C, hC, hc⟩ := hdecay.exists_pos
  obtain ⟨R, _, hR⟩ := atTop_basis.cobounded_of_norm.eventually_iff.mp
    (eventually_inf_principal.mp hc.bound)
  refine ⟨C, hC, R, fun T ht ht' z hz hn => ?_⟩
  have hb := hR (show R ≤ ‖z‖ from ht.trans hn) hz
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (‖z‖ ^ 2)⁻¹), ← div_eq_mul_inv] at hb
  exact hb.trans (div_le_div_of_nonneg_left hC.le (by positivity) (by gcongr))

/-- Integrability on each horizontal line follows from continuity there
and the quadratic estimate at both ends. -/
theorem integrable_upper_line (hc : ContinuousOn F upper)
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹))
    (hy : 0 < y) : Integrable (fun t : ℝ => F (t + y * I)) := by
  have hu (t : ℝ) : (t : ℂ) + y * I ∈ upper := by simpa [upper] using hy
  have hcont : Continuous (fun t : ℝ => F (t + y * I)) :=
    hc.comp_continuous (f := fun t : ℝ => (t : ℂ) + y * I) (by fun_prop) hu
  apply hcont.locallyIntegrable.integrable_of_isBigO_cocompact _
    (integrable_inv_one_add_sq.integrableAtFilter _)
  obtain ⟨C, hC, R, hb⟩ := upper_decay hdecay
  apply IsBigO.of_bound (2 * C)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop R,
    tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with t hR ht
  have hn : ‖t‖ ≤ ‖(t : ℂ) + y * I‖ := by
    simpa [Real.norm_eq_abs] using abs_re_le_norm ((t : ℂ) + y * I)
  have hp : 0 < ‖t‖ := zero_lt_one.trans_le ht
  refine (hb ‖t‖ hR hp _ (hu t) hn).trans ?_
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1 + t ^ 2)⁻¹), ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity), mul_comm 2 C, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [Real.norm_eq_abs, sq_abs]
  have hs : 1 ≤ t ^ 2 := by simpa [Real.norm_eq_abs] using one_le_pow₀ ht (n := 2)
  linarith

private lemma edge_limit
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹))
    (a b : ℝ → ℝ) (p : ℝ → ℝ → ℂ)
    (he : ∀ᶠ T in atTop, |b T - a T| ≤ 2 * T ∧
      ∀ t ∈ uIoc (a T) (b T), p T t ∈ upper ∧ T ≤ ‖p T t‖) :
    Tendsto (fun T => ∫ t in a T..b T, F (p T t)) atTop (𝓝 0) := by
  obtain ⟨C, hC, R, hb⟩ := upper_decay hdecay
  apply squeeze_zero_norm' (a := fun T : ℝ => 2 * C / T) _
    (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [he, eventually_ge_atTop R, eventually_gt_atTop 0] with T ht hR hp
  have hbound (t) (hm : t ∈ uIoc (a T) (b T)) : ‖F (p T t)‖ ≤ C / T ^ 2 :=
    hb T hR hp _ (ht.2 t hm).1 (ht.2 t hm).2
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans ?_
  calc
    _ ≤ C / T ^ 2 * (2 * T) := mul_le_mul_of_nonneg_left ht.1 (by positivity)
    _ = 2 * C / T := by field_simp

private lemma top_limit
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T, F (t + T * I)) atTop (𝓝 0) := by
  apply edge_limit hdecay (fun T => -T) id (fun T t => t + T * I)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
  refine ⟨by simp [two_mul, abs_of_pos (add_pos ht ht)], fun t _ => ⟨by simpa [upper] using ht, ?_⟩⟩
  simpa [abs_of_pos ht] using abs_im_le_norm ((t : ℂ) + T * I)

private lemma side_limit
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹))
    (hy : 0 < y) (b : ℝ → ℝ) (hb : ∀ T > 0, |b T| = T) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in y..T, F (b T + t * I)) atTop (𝓝 0) := by
  apply edge_limit hdecay (fun _ => y) id (fun T t => b T + t * I)
  filter_upwards [eventually_ge_atTop y] with T ht
  have hp := hy.trans_le ht
  refine ⟨?_, fun t hm => ⟨?_, ?_⟩⟩
  · rw [id_eq, abs_of_nonneg (sub_nonneg.mpr ht)]
    linarith
  · rw [id_eq, uIoc_of_le ht] at hm
    simpa [upper] using hy.trans hm.1
  · simpa [hb T hp] using abs_re_le_norm ((b T : ℂ) + t * I)

private lemma rectangle (ha : AnalyticOnNhd ℂ F upper) (hy : 0 < y)
    {T : ℝ} (ht : y ≤ T) :
    (∫ t : ℝ in -T..T, F (t + y * I)) - (∫ t : ℝ in -T..T, F (t + T * I)) +
      I * (∫ t : ℝ in y..T, F (T + t * I)) -
      I * (∫ t : ℝ in y..T, F (-(T : ℂ) + t * I)) = 0 := by
  have hr := integral_boundary_rect_eq_zero_of_differentiableOn F
    (⟨-T, y⟩ : ℂ) (⟨T, T⟩ : ℂ) (ha.differentiableOn.mono (by
      intro z hz
      have hi : z.im ∈ uIcc y T := hz.2
      rw [uIcc_of_le ht] at hi
      exact hy.trans_le hi.1))
  simpa only [smul_eq_mul, ofReal_neg] using hr

/-- Cauchy-Goursat on expanding rectangles, keeping the base at y > 0. -/
theorem integral_upper_line (ha : AnalyticOnNhd ℂ F upper)
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹))
    (hy : 0 < y) : (∫ t : ℝ, F (t + y * I)) = 0 := by
  have hbase := intervalIntegral_tendsto_integral
    (integrable_upper_line ha.continuousOn hdecay hy) tendsto_neg_atTop_atBot tendsto_id
  have hright := side_limit hdecay hy id (fun _ ht => abs_of_pos ht)
  have hleft := side_limit hdecay hy (fun T => -T)
    (fun _ ht => (abs_neg _).trans (abs_of_pos ht))
  have hr := ((hbase.sub (top_limit hdecay)).add (hright.const_mul I)).sub (hleft.const_mul I)
  have he := tendsto_nhds_unique_of_eventuallyEq hr
    (tendsto_const_nhds (x := (0 : ℂ))) (by
      filter_upwards [eventually_ge_atTop y] with T ht
      simpa only [id_eq, ofReal_neg] using rectangle ha hy ht)
  simpa using he

end Krzyz.Slit
