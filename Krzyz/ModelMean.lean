module

public import Krzyz.Radial
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! The zero Fourier mode of the model remainder. -/

open Set Filter Topology Complex MeasureTheory
open scoped Interval
open Krzyz.Slit (upper)
@[expose] public section
noncomputable section
namespace Krzyz.Abel

private theorem horizontal_mean_eq (F : ℂ → ℂ)
    (hd : DiffContOnCl ℂ F upper) (p : ℝ)
    (hper : ∀ q ∈ closure upper, F (q + p) = F q)
    (Y : ℝ) (hY : 0 ≤ Y) :
    (∫ t : ℝ in (0 : ℝ)..p, F (t : ℂ)) =
      ∫ t : ℝ in (0 : ℝ)..p, F ((t : ℂ) + (Y : ℂ) * I) := by
  have hclosed : (⟨(0 : ℝ), 0⟩ : ℂ) ∈ closure upper := by
    rw [upper, closure_setOfPred_lt_im]
    simp
  have hbox : ([[((0 : ℂ)).re, (((p : ℂ) + (Y : ℂ) * I)).re]] ×ℂ
      [[((0 : ℂ)).im, (((p : ℂ) + (Y : ℂ) * I)).im]]) ⊆ closure upper := by
    intro q hq
    rw [upper, closure_setOfPred_lt_im]
    have hv : q.im ∈ uIcc (0 : ℝ) Y := by simpa using hq.2
    rw [uIcc_of_le hY] at hv
    exact hv.1
  have hrect := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    F (0 : ℂ) ((p : ℂ) + (Y : ℂ) * I)
    (hd.continuousOn.mono hbox) (hd.differentiableOn.mono (by
      intro q hq
      change 0 < q.im
      have hv : q.im ∈ Ioo (min (0 : ℝ) Y) (max (0 : ℝ) Y) := by
        simpa using hq.2
      simpa [min_eq_left hY] using hv.1))
  have hside : (∫ y : ℝ in (0 : ℝ)..Y, F ((p : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ in (0 : ℝ)..Y, F ((0 : ℂ) + (y : ℂ) * I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hy0 : 0 ≤ y := (by simpa [uIcc_of_le hY] using hy : y ∈ Icc (0 : ℝ) Y).1
    have hq : (y : ℂ) * I ∈ closure upper := by
      rw [upper, closure_setOfPred_lt_im]
      simpa using hy0
    simpa [add_comm] using hper ((y : ℂ) * I) hq
  have hrect' :
      (∫ t : ℝ in (0 : ℝ)..p, F (t : ℂ)) -
      (∫ t : ℝ in (0 : ℝ)..p, F ((t : ℂ) + (Y : ℂ) * I)) +
      I * (∫ y : ℝ in (0 : ℝ)..Y, F ((p : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in (0 : ℝ)..Y, F ((0 : ℂ) + (y : ℂ) * I)) = 0 := by
    simpa [smul_eq_mul] using hrect
  rw [hside] at hrect'
  apply sub_eq_zero.mp
  simpa using hrect'

private theorem ModelInverse.diffCont_V {X : ℂ → ℂ} (hm : ModelInverse X) :
    DiffContOnCl ℂ (V X) upper := by
  have hX : DiffContOnCl ℂ X upper :=
    ⟨hm.primary.1.differentiableOn, hm.cont⟩
  have hsin : DiffContOnCl ℂ (fun q => Complex.sin (X q)) upper := by
    have hs : Differentiable ℂ (fun z : ℂ => Complex.sin z) := by fun_prop
    exact hs.comp_diffContOnCl hX
  have hrest : DiffContOnCl ℂ
      (fun q : ℂ => I * (Real.exp 1 : ℂ) * Complex.cos q + I) upper := by
    have hd : Differentiable ℂ
        (fun q : ℂ => I * (Real.exp 1 : ℂ) * Complex.cos q + I) := by fun_prop
    exact hd.diffContOnCl
  convert hsin.sub hrest using 1
  ext q
  simp only [Pi.sub_apply, V]
  ring

private theorem ModelInverse.periodic_X_closed {X : ℂ → ℂ} (hm : ModelInverse X) :
    ∀ q ∈ closure upper,
      X (q + (Phase.period 1 : ℂ)) = X q + (Phase.period 1 : ℂ) := by
  have hsub : ∀ q ∈ closure upper, q + (Phase.period 1 : ℂ) ∈ closure upper := by
    intro q hq
    rw [upper, closure_setOfPred_lt_im] at hq ⊢
    simpa using hq
  have hEq : Set.EqOn (fun q : ℂ => X (q + (Phase.period 1 : ℂ)))
      (fun q => X q + (Phase.period 1 : ℂ)) upper := by
    intro q hq
    exact (hm.primary.2 q hq).2.2.2
  have hc₁ : ContinuousOn (fun q : ℂ => X (q + (Phase.period 1 : ℂ)))
      (closure upper) :=
    hm.cont.comp (continuous_id.add_const _).continuousOn hsub
  have hc₂ : ContinuousOn (fun q : ℂ => X q + (Phase.period 1 : ℂ))
      (closure upper) := hm.cont.add continuousOn_const
  exact hEq.of_subset_closure hc₁ hc₂ subset_closure subset_rfl

private theorem ModelInverse.periodic_V_closed {X : ℂ → ℂ} (hm : ModelInverse X) :
    ∀ q ∈ closure upper,
      V X (q + (Phase.period 1 : ℂ)) = V X q := by
  intro q hq
  have hX := hm.periodic_X_closed q hq
  unfold V
  rw [hX]
  simp [Phase.period, Complex.sin_add_two_pi, Complex.cos_add_two_pi]

private theorem majorant_tendsto_zero : Tendsto majorant atTop (𝓝 0) := by
  have h₁ : Tendsto (fun y : ℝ => Real.exp (-y)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h₂ : Tendsto (fun y : ℝ => Real.exp (-(2 * y))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_id)
  have h := (h₁.const_mul C).add (h₂.const_mul (Real.exp 1 - 1 - C))
  have h' : Tendsto (fun y : ℝ => C * Real.exp (-y) +
      (Real.exp 1 - 1 - C) * Real.exp (-(2*y))) atTop (𝓝 0) := by
    simpa using h
  change Tendsto (fun y : ℝ => C * Real.exp (-y) +
    (Real.exp 1 - 1 - C) * Real.exp (-2*y)) atTop (𝓝 0)
  convert h' using 1
  funext y
  congr 2
  ring_nf

/-- The holomorphic model remainder has zero average on a boundary period. -/
theorem ModelInverse.mean_V_zero {X : ℂ → ℂ} (hm : ModelInverse X)
    (hb : Bounds (V X)) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi, V X (t : ℂ)) = 0 := by
  let p : ℝ := Phase.period 1
  have hEq (Y : ℝ) (hY : 0 ≤ Y) :
      (∫ t : ℝ in (0 : ℝ)..p, V X (t : ℂ)) =
        ∫ t : ℝ in (0 : ℝ)..p, V X ((t : ℂ) + (Y : ℂ) * I) :=
    horizontal_mean_eq (V X) hm.diffCont_V p hm.periodic_V_closed Y hY
  have hBound (Y : ℝ) (hY : 0 ≤ Y) :
      ‖∫ t : ℝ in (0 : ℝ)..p, V X (t : ℂ)‖ ≤ majorant Y * |p| := by
    rw [hEq Y hY]
    simpa only [sub_zero] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := p) (fun t _ => hb.norm t Y hY))
  have hlim : Tendsto (fun Y : ℝ => majorant Y * |p|) atTop (𝓝 0) := by
    simpa using majorant_tendsto_zero.mul_const |p|
  have hle : ‖∫ t : ℝ in (0 : ℝ)..p, V X (t : ℂ)‖ ≤ 0 :=
    ge_of_tendsto hlim ((eventually_ge_atTop (0 : ℝ)).mono fun Y hY => hBound Y hY)
  have hz : (∫ t : ℝ in (0 : ℝ)..p, V X (t : ℂ)) = 0 :=
    norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  simpa only [p, Phase.period, Nat.cast_one, mul_one] using hz

/-- The explicit mean of the model boundary height. -/
theorem ModelInverse.sine_mean {X : ℂ → ℂ} (hm : ModelInverse X)
    (hb : Bounds (V X)) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      (Complex.sin (X t)).im / Real.exp 1 - Real.cos t) =
      2 * Real.pi / Real.exp 1 := by
  let p : ℝ := 2 * Real.pi
  have hclose (t : ℝ) : (t : ℂ) ∈ closure upper := by
    rw [upper, closure_setOfPred_lt_im]
    simp
  have hc : Continuous (fun t : ℝ => V X (t : ℂ)) := by
    exact hm.diffCont_V.continuousOn.comp_continuous continuous_ofReal hclose
  have hInt : IntervalIntegrable (fun t : ℝ => V X (t : ℂ)) volume 0 p :=
    hc.intervalIntegrable 0 p
  have hIm : IntervalIntegrable (fun t : ℝ => (V X (t : ℂ)).im) volume 0 p :=
    (Complex.continuous_im.comp hc).intervalIntegrable 0 p
  have hIm0 : (∫ t : ℝ in (0 : ℝ)..p, (V X (t : ℂ)).im) = 0 := by
    have he := intervalIntegral.intervalIntegral_im hInt
    simp only [RCLike.im_eq_complex_im] at he
    rw [he, hm.mean_V_zero hb]
    rfl
  have hpoint (t : ℝ) :
      (Complex.sin (X t)).im / Real.exp 1 - Real.cos t =
        (V X (t : ℂ)).im * (Real.exp 1)⁻¹ + (Real.exp 1)⁻¹ := by
    have he : (V X (t : ℂ)).im =
        (Complex.sin (X t)).im - Real.exp 1 * Real.cos t - 1 := by
      simp only [V, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re,
        Complex.cos_ofReal_im, zero_mul, one_mul, zero_add]
      ring
    rw [he]
    field_simp [Real.exp_ne_zero]
    ring
  calc
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      (Complex.sin (X t)).im / Real.exp 1 - Real.cos t) =
      ∫ t : ℝ in (0 : ℝ)..p,
        (V X (t : ℂ)).im * (Real.exp 1)⁻¹ + (Real.exp 1)⁻¹ := by
        congr 1
        funext t
        exact hpoint t
    _ = (∫ t : ℝ in (0 : ℝ)..p, (V X (t : ℂ)).im) *
        (Real.exp 1)⁻¹ + (∫ _t : ℝ in (0 : ℝ)..p, (Real.exp 1)⁻¹) := by
        rw [intervalIntegral.integral_add (hIm.mul_const _) intervalIntegrable_const,
          intervalIntegral.integral_mul_const]
    _ = 2 * Real.pi / Real.exp 1 := by
      rw [hIm0, intervalIntegral.integral_const]
      simp [p, div_eq_mul_inv]

end Krzyz.Abel
