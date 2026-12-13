module

public import Krzyz.CauchyPoint
public import Krzyz.Interval
public import Krzyz.SlitRoot

/-!
# Exterior values in the interval identity of §6

Apply the boundary point formula to B h. At either endpoint its growth
exponent is 1/2 − 2/3 = −1/6. The real trace of B outside the interval
has the sign opposite to x − t for every interior x, producing the
negative of the density average. This step does not exchange integrals.
-/

open Set Filter Topology Bornology Asymptotics Complex MeasureTheory

@[expose] public section
noncomputable section
namespace Krzyz.Average
open Krzyz.Slit (upper)

variable {l r t : ℝ} {h : ℂ → ℂ} {h₀ : ℝ → ℂ} {ρ : ℝ → ℝ}

private lemma outside_ne (hlr : l < r) (ht : t ∈ outside l r) :
    t ≠ l ∧ t ≠ r := by
  change t < l ∨ r < t at ht
  exact ht.elim (fun ht => ⟨ht.ne, (ht.trans hlr).ne⟩)
    (fun ht => ⟨(hlr.trans ht).ne', ht.ne'⟩)

private lemma outside_B_im (hlr : l < r) (ht : t ∈ outside l r) :
    (B l r t).im = 0 := by
  rw [B_ofReal hlr.le, traceB]
  change t < l ∨ r < t at ht
  rcases ht with ht | ht
  · simp [ht]
  · simp [ht, (hlr.trans ht).not_gt]

private lemma outside_B_re_ne (hlr : l < r) (ht : t ∈ outside l r) :
    (B l r t).re ≠ 0 := by
  intro he
  obtain ⟨hl, hr⟩ := outside_ne hlr ht
  exact B_ne_zero_ofReal hl hr (Complex.ext he (outside_B_im hlr ht))

/-- The sign of the real square root is fixed separately on the two
components of the exterior. -/
private lemma outside_sign (hlr : l < r) (ht : t ∈ outside l r)
    {x : ℝ} (hx : x ∈ Ioo l r) :
    Real.pi * |x - t| * S l r t = -(Real.pi * (B l r t).re) * (x - t) := by
  rw [B_ofReal hlr.le, traceB]
  change t < l ∨ r < t at ht
  rcases ht with ht | ht
  · rw [ite_eq_left ht, neg_re, ofReal_re, abs_of_pos (sub_pos.mpr (ht.trans hx.1))]
    ring
  · rw [ite_eq_right (hlr.trans ht).not_gt, ite_eq_left ht, ofReal_re,
      abs_of_neg (sub_neg.mpr (hx.2.trans ht))]
    ring

private lemma product_im_zero (hlr : l < r)
    (hreal : ∀ x ∈ outside l r, (h₀ x).im = 0) {x : ℝ} (hx : x ∉ Ioo l r) :
    (B l r x * h₀ x).im = 0 := by
  by_cases ho : x ∈ outside l r
  · simp [mul_im, outside_B_im hlr ho, hreal x ho]
  have he : x = l ∨ x = r := by
    change ¬(x < l ∨ r < x) at ho
    rw [not_or, not_lt, not_lt] at ho
    exact or_iff_not_imp_left.mpr fun hl =>
      (ho.2.eq_or_lt).resolve_right fun hr => hx ⟨ho.1.lt_of_ne (Ne.symm hl), hr⟩
  have hb : B l r x = 0 := by
    rcases he with rfl | rfl <;> simp [B]
  rw [hb, zero_mul, zero_im]

private lemma scaled_density (hlr : l < r) (ht : t ∈ outside l r)
    (hreal : ∀ x ∈ outside l r, (h₀ x).im = 0)
    (hrho : ∀ x ∈ Ioo l r, (h₀ x).re = ρ x) :
    (Ioo l r).indicator (fun x => ρ x * density l r x t) =
      fun x : ℝ => (-(Real.pi * (B l r t).re))⁻¹ * ((B l r x * h₀ x).im / (x - t)) := by
  funext x
  by_cases hx : x ∈ Ioo l r
  · rw [indicator_of_mem hx, density, outside_sign hlr ht hx, B_of_mem_Ioo hx]
    simp only [mul_im, mul_I_re, I_im, mul_one, ofReal_re, ofReal_im, neg_zero, zero_mul,
      zero_add, hrho x hx, div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [indicator_of_notMem hx, product_im_zero hlr hreal hx, zero_div, mul_zero]

private lemma product_decay (l r : ℝ)
    (hdecay : h =O[cobounded ℂ ⊓ 𝓟 upper] (fun z => (‖z‖ ^ 2)⁻¹)) :
    (fun z => B l r z * h z) =O[cobounded ℂ ⊓ 𝓟 upper] (fun z => ‖z‖⁻¹) := by
  have hb : B l r =O[cobounded ℂ] (fun z => ‖z‖) := by
    apply IsBigO.norm_right
    refine isBigO_of_div_tendsto_nhds ?_ 1 (tendsto_B_div l r)
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz using fun he => (hz he).elim
  apply ((hb.mono inf_le_left).mul hdecay).congr_right
  intro z
  by_cases hn : z = 0
  · simp [hn]
  field_simp

private lemma product_end {x : ℝ}
    (hb : B l r =O[𝓝 (x : ℂ)] (fun z => ‖z - x‖ ^ (1 / 2 : ℝ)))
    (hh : h =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ (-2 / 3 : ℝ))) :
    (fun z => B l r z * h z) =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ (-1 / 6 : ℝ)) := by
  apply ((hb.mono nhdsWithin_le_nhds).mul hh).congr_right
  intro z
  rw [← Real.rpow_add' (norm_nonneg _) (by norm_num : (1 / 2 : ℝ) + -2 / 3 ≠ 0)]
  norm_num

private lemma product_at_point (hlr : l < r) (ht : t ∈ outside l r)
    (hreal : (h₀ t).im = 0) (hat : AnalyticAt ℂ h (t : ℂ)) (he : h t = h₀ t) :
    (fun z => B l r z * h z - (((B l r t).re * (h₀ t).re : ℝ) : ℂ))
      =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖ ^ (1 : ℝ)) := by
  obtain ⟨hl, hr⟩ := outside_ne hlr ht
  have hb : (fun z => B l r z - B l r t) =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖) := by
    apply IsBigO.norm_right
    refine isBigO_of_div_tendsto_nhds ?_ _ (tendsto_B_slope hl hr)
    filter_upwards [self_mem_nhdsWithin] with z hz
    intro hz'
    rw [sub_eq_zero.mp hz'] at hz
    exact (lt_irrefl (0 : ℝ) hz).elim
  have hq : (((B l r t).re * (h₀ t).re : ℝ) : ℂ) = B l r t * h t := by
    rw [ofReal_mul, he]
    exact congrArg₂ (· * ·) (Complex.ext rfl (outside_B_im hlr ht).symm)
      (Complex.ext rfl hreal.symm)
  have h₁ := hb.mul ((hat.continuousAt.continuousWithinAt (s := upper)).tendsto.isBigO_one ℝ)
  have h₂ := (hat.differentiableAt.isBigO_sub.norm_right.mono
    (nhdsWithin_le_nhds (s := upper))).const_mul_left (B l r t)
  simp only [Real.rpow_one, hq, mul_one] at h₁ ⊢
  exact (h₁.add h₂).congr_left fun z => by ring

/-- Exterior identity for (5). The values of the boundary function at l
and r are arbitrary. Neither positivity nor global integrability of ρ
is needed for this fixed exterior point. -/
theorem hilbert_exterior (hlr : l < r) (ha : AnalyticOnNhd ℂ h upper)
    (hlim : ∀ x : ℝ, x ≠ l → x ≠ r → Tendsto h (𝓝[upper] (x : ℂ)) (𝓝 (h₀ x)))
    (hreal : ∀ x ∈ outside l r, (h₀ x).im = 0)
    (hrho : ∀ x ∈ Ioo l r, (h₀ x).re = ρ x)
    (hext : ∀ x ∈ outside l r, AnalyticAt ℂ h (x : ℂ) ∧ h x = h₀ x)
    (hdecay : h =O[cobounded ℂ ⊓ 𝓟 upper] (fun z => (‖z‖ ^ 2)⁻¹))
    (hleft : h =O[𝓝[upper] (l : ℂ)] (fun z => ‖z - l‖ ^ (-2 / 3 : ℝ)))
    (hright : h =O[𝓝[upper] (r : ℂ)] (fun z => ‖z - r‖ ^ (-2 / 3 : ℝ)))
    (ht : t ∈ outside l r) :
    IntegrableOn (fun x => ρ x * density l r x t) (Ioo l r) ∧
      (h₀ t).re = -(∫ x in Ioo l r, ρ x * density l r x t) := by
  let F (z : ℂ) := B l r z * h z
  let f (x : ℝ) := B l r x * h₀ x
  have hF : AnalyticOnNhd ℂ F upper := (analyticOnNhd_B l r).mul ha
  have hl (x : ℝ) (hx : x ∉ ({l, r} : Finset ℝ)) (_ : x ≠ t) :
      Tendsto F (𝓝[upper] (x : ℂ)) (𝓝 (f x)) := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact (tendsto_B_ofReal l r x).mul (hlim x hx.1 hx.2)
  have hs (x : ℝ) (hx : x ∈ ({l, r} : Finset ℝ)) (_ : x ≠ t) :
      ∃ a : ℝ, -1 < a ∧ F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a) := by
    refine ⟨-1 / 6, by norm_num, ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact product_end (isBigO_B_left hlr) hleft
    · exact product_end (isBigO_B_right hlr) hright
  have hp := product_at_point hlr ht (hreal t ht) (hext t ht).1 (hext t ht).2
  obtain ⟨hi, he⟩ := Slit.boundary_cauchy_point hF {l, r} hl hs
    (product_decay l r hdecay) zero_lt_one hp
  rw [← integrable_indicator_iff measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
    scaled_density hlr ht hreal hrho]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he]
  have hn := outside_B_re_ne hlr ht
  have hpi := Real.pi_ne_zero
  field_simp

end Krzyz.Average
