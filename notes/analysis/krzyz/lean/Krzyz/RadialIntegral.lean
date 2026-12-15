module

public import Krzyz.Radial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating the radial derivative

Along `q - i log t` the exponential coordinate is `t z(q)`. After
subtracting the quadratic term from `t v`, its derivative is exactly
`w`. The inverse equation cancels the apparent pole at the lower
endpoint. The upper endpoint can be on the real boundary.
-/

open Set MeasureTheory Complex Filter Topology

@[expose] public section

noncomputable section
namespace Krzyz.Abel

variable {X : ℂ → ℂ} {q : ℂ} {t : ℝ}

theorem z_radial (q : ℂ) {t : ℝ} (ht : 0 < t) : z (radial q t) = (t : ℂ) * z q := by
  have he : I * radial q t = (Real.log t : ℂ) + I * q := by
    rw [radial]
    linear_combination -(Real.log t : ℂ) * I_sq
  rw [z, he, exp_add, ← ofReal_exp, Real.exp_log ht, z]

theorem radial_mem_upper (hq : 0 ≤ q.im) (ht : t ∈ Ioo 0 1) : radial q t ∈ Slit.upper := by
  change 0 < (radial q t).im
  rw [radial, sub_im, mul_I_im, ofReal_re]
  exact sub_pos.mpr ((Real.log_neg ht.1 ht.2).trans_le hq)

theorem radial_mem_closure_upper (hq : 0 ≤ q.im) (ht : t ∈ Ioc 0 1) :
    radial q t ∈ closure Slit.upper := by
  rw [Slit.upper, closure_setOfPred_lt_im]
  change 0 ≤ (radial q t).im
  rw [radial, sub_im, mul_I_im, ofReal_re]
  exact sub_nonneg.mpr ((Real.log_nonpos ht.1.le ht.2).trans hq)

private lemma continuousOn_radial (q : ℂ) : ContinuousOn (radial q) (Ioc 0 1) := by
  have hl : ContinuousOn Real.log (Ioc 0 1) :=
    continuousOn_id.log fun _ ht => ht.1.ne'
  exact continuousOn_const.sub ((continuous_ofReal.comp_continuousOn hl).mul continuousOn_const)

theorem intervalIntegrable_w_radial (hX : ModelInverse X) (hq : 0 ≤ q.im) :
    IntervalIntegrable (fun t => w X (radial q t)) volume 0 1 := by
  have hx := hX.cont.comp (continuousOn_radial q) (fun _ ht => radial_mem_closure_upper hq ht)
  have hc : ContinuousOn (fun t => w X (radial q t)) (Ioc 0 1) :=
    continuous_exp.comp_continuousOn (continuousOn_const.mul hx)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (hc.aestronglyMeasurable measurableSet_Ioc) 1 ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
  have hp := radial_mem_closure_upper hq ht
  rw [Slit.upper, closure_setOfPred_lt_im] at hp
  rw [w, z, norm_exp, I_mul_re, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (hX.height _ hp)

private lemma hasDerivAt_V (hX : ModelInverse X) {p : ℂ} (hp : p ∈ Slit.upper) :
    HasDerivAt (V X) (w X p + (Real.exp 1 : ℂ) * z p - v X p) p := by
  have hs := Profile.hasDerivAt_sin_primary hX.primary hp
  have hc := (Complex.hasDerivAt_cos p).const_mul (I * (Real.exp 1 : ℂ))
  refine ((hs.sub hc).sub_const I).congr_deriv ?_
  rw [w, z, z, mul_comm I (X p), mul_comm I p, exp_mul_I, exp_mul_I, v, V]
  linear_combination -(1 + (Real.exp 1 : ℂ) * cos p) * I_sq

private def radialPrimitive (X : ℂ → ℂ) (q : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) * v X (radial q t) - (Real.exp 1 : ℂ) / 2 * z q * (t : ℂ) ^ 2

private lemma hasDerivAt_radialPrimitive (hX : ModelInverse X) (hq : 0 ≤ q.im)
    (ht : t ∈ Ioo 0 1) :
    HasDerivAt (radialPrimitive X q) (w X (radial q t)) t := by
  have hr : HasDerivAt (radial q) (-((t : ℂ)⁻¹ * I)) t := by
    rw [← ofReal_inv]
    exact ((Real.hasDerivAt_log ht.1.ne').ofReal_comp.mul_const I).const_sub q
  have hv : HasDerivAt (fun s => v X (radial q s))
      ((w X (radial q t) + (Real.exp 1 : ℂ) * z (radial q t) - v X (radial q t)) / t) t := by
    refine (((hasDerivAt_V hX (radial_mem_upper hq ht)).comp t hr).const_mul I).congr_deriv ?_
    rw [div_eq_mul_inv]
    linear_combination -(w X (radial q t) + (Real.exp 1 : ℂ) * z (radial q t) -
      v X (radial q t)) * (t : ℂ)⁻¹ * I_sq
  have hi : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  refine ((hi.mul hv).sub ((hi.pow 2).const_mul ((Real.exp 1 : ℂ) / 2 * z q))).congr_deriv ?_
  rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr ht.1.ne'), z_radial q ht.1]
  norm_num
  ring

/-- Isolate the only potentially unbounded terms, the reciprocal
exponentials in the two trigonometric functions. -/
private lemma v_expansion (X : ℂ → ℂ) (p : ℂ) :
    v X p = (w X p - (w X p)⁻¹) / 2 + (Real.exp 1 : ℂ) / 2 * (z p + (z p)⁻¹) + 1 := by
  have hc (a : ℂ) : cos a = (z a + (z a)⁻¹) / 2 := by
    rw [Complex.cos, z, neg_mul, exp_neg, mul_comm I]
  have hv : v X p = w X p - cos (X p) + (Real.exp 1 : ℂ) * cos p + 1 := by
    rw [v, V, w, z, mul_comm I (X p), exp_mul_I]
    linear_combination -(1 + (Real.exp 1 : ℂ) * cos p) * I_sq
  rw [hv, hc, hc, w]
  ring

/-- The inverse equation combines the two reciprocal terms into a
difference of exponentials with a finite limit at the origin. -/
private lemma radialPrimitive_eq
    (hw : ∀ p : ℂ, 0 ≤ p.im →
      w X p = z p * exp (-((1 + w X p) / (1 - w X p))))
    (hq : 0 ≤ q.im) (ht : t ∈ Ioo 0 1) :
    radialPrimitive X q t =
      (t : ℂ) * (1 + w X (radial q t) / 2) +
      ((Real.exp 1 : ℂ) - exp ((1 + w X (radial q t)) / (1 - w X (radial q t)))) /
        (2 * z q) := by
  have hp : 0 < (radial q t).im := radial_mem_upper hq ht
  have he := congrArg Inv.inv (hw _ hp.le)
  rw [mul_inv, exp_neg, inv_inv] at he
  have hz : z q ≠ 0 := exp_ne_zero _
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
  rw [radialPrimitive, v_expansion, he, z_radial q ht.1]
  field_simp
  ring

private lemma tendsto_radialPrimitive_zero
    (hw : ∀ p : ℂ, 0 ≤ p.im →
      w X p = z p * exp (-((1 + w X p) / (1 - w X p))))
    (hbound : ∀ p : ℂ, 0 ≤ p.im → ‖w X p‖ ≤ ‖z p‖) (hq : 0 ≤ q.im) :
    Tendsto (radialPrimitive X q) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hwt : Tendsto (fun t => w X (radial q t)) (𝓝[>] 0) (𝓝 0) := by
    have hb : Tendsto (fun t : ℝ => ‖(t : ℂ) * z q‖) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul, norm_zero] using (ht.mul_const (z q)).norm
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht'
    have hp : 0 < (radial q t).im := radial_mem_upper hq ht'
    rw [← z_radial q ht'.1]
    exact hbound _ hp.le
  have h1 := ht.mul ((hwt.div_const 2).const_add 1)
  have he := ((hwt.const_add 1).div (hwt.const_sub 1) (by simp)).cexp
  have h2 := (he.const_sub (Real.exp 1 : ℂ)).div_const (2 * z q)
  have h := h1.add h2
  simp only [zero_div, add_zero, sub_zero, div_one, zero_mul, ofReal_exp,
    ofReal_one, sub_self, Pi.div_apply] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht'
  simpa only [ofReal_exp, ofReal_one] using (radialPrimitive_eq hw hq ht').symm

private lemma tendsto_radialPrimitive_one (hX : ModelInverse X) (hq : 0 ≤ q.im) :
    Tendsto (radialPrimitive X q) (𝓝[<] 1) (𝓝 (radialPrimitive X q 1)) := by
  have hr := continuousOn_radial q
  have hx : ContinuousOn (fun t => X (radial q t)) (Ioc 0 1) :=
    hX.cont.comp hr (fun _ ht => radial_mem_closure_upper hq ht)
  have hc : ContinuousOn (radialPrimitive X q) (Ioc 0 1) := by
    have ht : ContinuousOn (fun t : ℝ => (t : ℂ)) (Ioc 0 1) := continuous_ofReal.continuousOn
    have hs := continuous_sin.comp_continuousOn hx
    have hv : ContinuousOn (fun t => v X (radial q t)) (Ioc 0 1) :=
      continuousOn_const.mul ((hs.sub (continuousOn_const.mul
        (continuous_cos.comp_continuousOn hr))).sub continuousOn_const)
    exact (ht.mul hv).sub (continuousOn_const.mul (ht.pow 2))
  refine (hc 1 ⟨zero_lt_one, le_rfl⟩).tendsto.mono_left ?_
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
    (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Ioc_self))

/-- Radial representation of the model function, valid up to the real
boundary. The identity at `t = 0` uses a right limit, so the convention
for `Real.log 0` has no effect. -/
theorem radial_integral (hX : ModelInverse X)
    (hw : ∀ p : ℂ, 0 ≤ p.im →
      w X p = z p * exp (-((1 + w X p) / (1 - w X p))))
    (hbound : ∀ p : ℂ, 0 ≤ p.im → ‖w X p‖ ≤ ‖z p‖) (hq : 0 ≤ q.im) :
    v X q = (Real.exp 1 : ℂ) / 2 * z q + ∫ t in (0 : ℝ)..1, w X (radial q t) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun _ ht => hasDerivAt_radialPrimitive hX hq ht) (intervalIntegrable_w_radial hX hq)
    (tendsto_radialPrimitive_zero hw hbound hq) (tendsto_radialPrimitive_one hX hq)
  rw [h, sub_zero]
  simp [radialPrimitive, radial]

end Krzyz.Abel
