module

public import Krzyz.SlitRoot
public import Krzyz.CauchyPoint

/-!
# The interval primitive formula

Subtract only the real part of the boundary value at `x`, then divide
by the slit root `B`. The new boundary value at `x` is the real number
`-J x / W l r x`, so the boundary Cauchy identity applies to an ordinary
integral. Its interior and exterior parts yield (C). Taking the original
function to be the constant `-i` also gives the unit mass of the density.
-/

open Set MeasureTheory Filter Topology Bornology Asymptotics

@[expose] public section

noncomputable section
namespace Krzyz.Average

variable {l r x : ℝ} {L J : ℝ → ℝ} {C : ℂ → ℂ}

private def datum (L J : ℝ → ℝ) (t : ℝ) : ℂ :=
  (L t : ℂ) - (J t : ℂ) * Complex.I

private lemma weight_ne_zero (hx : x ∈ Ioo l r) : W l r x ≠ 0 :=
  (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))).ne'

private def line (l r x : ℝ) (L J : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((datum L J t - (L x : ℂ)) / B l r t).im / (t - x)

/-- The singularities at the endpoints have order at most one half.
The linear estimate at `x` controls the approach to the real value there. -/
private lemma line_integral (hx : x ∈ Ioo l r) (ha : AnalyticOnNhd ℂ C Slit.upper)
    (hb : ∃ M : ℝ, ∀ z ∈ Slit.upper, ‖C z‖ ≤ M)
    (hlim : ∀ t : ℝ, Tendsto C (𝓝[Slit.upper] (t : ℂ)) (𝓝 (datum L J t)))
    (hpt : (fun z => C z - datum L J x) =O[𝓝[Slit.upper] (x : ℂ)] (fun z => ‖z - x‖)) :
    Integrable (line l r x L J) ∧
      (∫ t, line l r x L J t) = Real.pi * (-J x / W l r x) := by
  let F := fun z : ℂ => (C z - (L x : ℂ)) / B l r z
  let f := fun t : ℝ => (datum L J t - (L x : ℂ)) / B l r t
  have hF : AnalyticOnNhd ℂ F Slit.upper := fun z hz =>
    ((ha z hz).sub analyticAt_const).div (analyticOnNhd_B l r z hz) (B_ne_zero l r hz)
  have hl (t : ℝ) (ht : t ∉ ({l, r} : Finset ℝ)) (_ : t ≠ x) :
      Tendsto F (𝓝[Slit.upper] (t : ℂ)) (𝓝 (f t)) := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    exact ((hlim t).sub_const _).div (tendsto_B_ofReal l r t) (B_ne_zero_ofReal ht.1 ht.2)
  have he (t : ℝ) (ht : t ∈ ({l, r} : Finset ℝ)) (_ : t ≠ x) :
      ∃ a : ℝ, -1 < a ∧ F =O[𝓝[Slit.upper] (t : ℂ)] (fun z => ‖z - t‖ ^ a) := by
    have hi : (fun z => (B l r z)⁻¹) =O[𝓝 (t : ℂ)] (fun z => ‖z - t‖ ^ (-1 / 2 : ℝ)) := by
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact isBigO_inv_B_left (hx.1.trans hx.2)
      · exact isBigO_inv_B_right (hx.1.trans hx.2)
    refine ⟨-1 / 2, by norm_num, ?_⟩
    have hn := ((hlim t).sub_const (L x : ℂ)).isBigO_one ℝ
    simpa only [F, div_eq_mul_inv, one_mul] using hn.mul (hi.mono nhdsWithin_le_nhds)
  have hd : F =O[cobounded ℂ ⊓ 𝓟 Slit.upper] (fun z => ‖z‖⁻¹) := by
    obtain ⟨M, hM⟩ := hb
    have hC : C =O[cobounded ℂ ⊓ 𝓟 Slit.upper] (fun _ => (1 : ℝ)) := by
      apply IsBigO.of_bound M
      rw [eventually_inf_principal]
      exact Eventually.of_forall fun z hz => by simpa using hM z hz
    have hn := hC.sub (isBigO_const_one ℝ (L x : ℂ) _)
    simpa only [F, div_eq_mul_inv, one_mul] using
      hn.mul ((isBigO_inv_B l r).mono inf_le_left)
  let q : ℝ := -J x / W l r x
  have hq : datum L J x - (L x : ℂ) = (q : ℂ) * B l r x := by
    rw [B_of_mem_Ioo hx, ← mul_assoc, ← Complex.ofReal_mul,
      show q * W l r x = -J x from div_mul_cancel₀ _ (weight_ne_zero hx)]
    simp [datum]
  have hp : (fun z => F z - (q : ℂ)) =O[𝓝[Slit.upper] (x : ℂ)]
      (fun z => ‖z - x‖ ^ (1 : ℝ)) := by
    have hi := (tendsto_B_ofReal l r x).inv₀ (B_ne_zero_ofReal hx.1.ne' hx.2.ne)
    have hn := hpt.sub ((isBigO_B_sub hx).const_mul_left (q : ℂ))
    apply (hn.mul (hi.isBigO_one ℝ)).congr'
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hnum : C z - datum L J x - (q : ℂ) * (B l r z - B l r x) =
          C z - (L x : ℂ) - (q : ℂ) * B l r z := by
        linear_combination -hq
      rw [hnum, ← div_eq_mul_inv, sub_div, mul_div_cancel_right₀ _ (B_ne_zero l r hz)]
    · exact Eventually.of_forall fun z => by simp only [mul_one, Real.rpow_one]
  exact Slit.boundary_cauchy_point (f := f) hF {l, r} hl he hd zero_lt_one hp

private lemma line_inside (x : ℝ) (L J : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo l r) :
    line l r x L J t = -((L t - L x) / ((t - x) * W l r t)) := by
  rw [line, B_of_mem_Ioo ht, div_mul_eq_div_div, Complex.div_I, Complex.neg_im,
    Complex.mul_I_im, Complex.div_ofReal_re, neg_div, div_mul_eq_div_div_swap]
  simp [datum]

/-- On both exterior rays the sign of the trace agrees with `t - x`. -/
private lemma line_outside (hx : x ∈ Ioo l r) (L J : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ outside l r) :
    W l r x / Real.pi * line l r x L J t =
      -(density l r x t * J t) := by
  have hi : (datum L J t - (L x : ℂ)).im = -J t := by
    simp [datum]
  rw [line, B_ofReal (hx.1.trans hx.2).le, traceB, density]
  rcases ht with ht | ht
  · have htx : t < x := lt_trans ht hx.1
    rw [ite_eq_left (show t < l from ht), ← Complex.ofReal_neg, Complex.div_ofReal_im, hi,
      abs_of_pos (sub_pos.mpr htx), ← neg_sub x t]
    simp only [div_eq_mul_inv, mul_inv, inv_neg]
    ring
  · have hxt : x < t := lt_trans hx.2 ht
    rw [ite_eq_right (hx.1.trans hxt).not_gt, ite_eq_left (show r < t from ht),
      Complex.div_ofReal_im, hi, abs_of_neg (sub_neg.mpr hxt), neg_sub]
    simp only [div_eq_mul_inv, mul_inv]
    ring

private lemma split_line (h : Integrable (line l r x L J))
    (hz : (∫ t, line l r x L J t) = Real.pi * (-J x / W l r x)) :
    IntegrableOn (fun t => (L t - L x) / ((t - x) * W l r t)) (Ioo l r) ∧
    (∫ t in outside l r, line l r x L J t) = Real.pi * (-J x / W l r x) +
      (∫ t in Ioo l r, (L t - L x) / ((t - x) * W l r t)) := by
  have he : EqOn (line l r x L J)
      (fun t => -((L t - L x) / ((t - x) * W l r t))) (Ioo l r) :=
    fun _ ht => line_inside x L J ht
  constructor
  · refine h.integrableOn.neg.congr_fun ?_ measurableSet_Ioo
    intro t ht
    rw [Pi.neg_apply, he ht, neg_neg]
  have ho : (Icc l r)ᶜ = outside l r := by
    ext t
    simp only [outside, mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
  have hs := integral_add_compl (s := Icc l r) measurableSet_Icc h
  rw [ho, integral_Icc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo he,
    integral_neg, hz] at hs
  linarith only [hs]

/-- Formula (C). The only rate of approach required is at the chosen
interior point. No normalization of the exterior density is assumed. -/
theorem primitive (hx : x ∈ Ioo l r) (ha : AnalyticOnNhd ℂ C Slit.upper)
    (hb : ∃ M : ℝ, ∀ z ∈ Slit.upper, ‖C z‖ ≤ M)
    (hlim : ∀ t : ℝ, Tendsto C (𝓝[Slit.upper] (t : ℂ))
      (𝓝 ((L t : ℂ) - (J t : ℂ) * Complex.I)))
    (hpt : (fun z => C z - ((L x : ℂ) - (J x : ℂ) * Complex.I))
      =O[𝓝[Slit.upper] (x : ℂ)] (fun z => ‖z - x‖)) :
    IntegrableOn (fun t => (L t - L x) / ((t - x) * W l r t)) (Ioo l r) ∧
    J x - H l r J x = W l r x / Real.pi *
      (∫ t in Ioo l r, (L t - L x) / ((t - x) * W l r t)) := by
  obtain ⟨hi, hz⟩ := line_integral (L := L) (J := J) hx ha hb hlim hpt
  obtain ⟨hi', he⟩ := split_line hi hz
  have ho : EqOn (fun t => density l r x t * J t)
      (fun t => -(W l r x / Real.pi * line l r x L J t)) (outside l r) := by
    intro t ht
    simp only [line_outside hx L J ht, neg_neg]
  have hm' : MeasurableSet (outside l r) := measurableSet_Iio.union measurableSet_Ioi
  refine ⟨hi', ?_⟩
  rw [H, ite_eq_left hx, setIntegral_congr_fun hm' ho, integral_neg,
    integral_const_mul, he]
  field_simp [weight_ne_zero hx, Real.pi_ne_zero]
  ring

/-- The average is normalized. This is (C) with the constant primitive `-i`. -/
theorem primitive_mass (hx : x ∈ Ioo l r) :
    IntegrableOn (density l r x) (outside l r) ∧
      (∫ t in outside l r, density l r x t) = 1 := by
  have hp := primitive (C := fun _ => -Complex.I) (L := fun _ => 0) (J := fun _ => 1)
    hx (fun _ _ => analyticAt_const) ⟨1, fun _ _ => by simp⟩
    (fun _ => by
      simp only [Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_sub]
      exact tendsto_const_nhds)
    (by
      apply IsBigO.of_bound 0
      exact Eventually.of_forall fun _ => by simp)
  have hm : (∫ t in outside l r, density l r x t) = 1 := by
    have h := hp.2
    simp only [H, ite_eq_left hx, mul_one, sub_self, zero_div, integral_zero,
      mul_zero, sub_eq_zero] at h
    exact h.symm
  refine ⟨?_, hm⟩
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans hm)

end Krzyz.Average
