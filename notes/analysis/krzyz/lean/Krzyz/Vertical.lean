module

public import Krzyz.Phase
public import Krzyz.Height
public import Krzyz.Positive
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open Filter Topology Complex
open scoped ComplexConjugate
@[expose] public section
noncomputable section

namespace Krzyz.Phase

private lemma cayley_re_vertical (w : ℂ) :
    ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, div_re]
  simp only [one_re, one_im, sub_re, add_re, sub_im, add_im, normSq_apply]
  ring

lemma lift_vertical (n : ℕ) (x y : ℝ) :
    lift n ((x : ℂ) + (y : ℂ) * I) =
      lift n (x : ℂ) * (Real.exp (-y / n) : ℂ) := by
  have harg : I * ((x : ℂ) + (y : ℂ) * I) / (n : ℂ) =
      I * (x : ℂ) / (n : ℂ) + ((-y / n : ℝ) : ℂ) := by
    push_cast
    rw [mul_add, add_div]
    have hiy : I * ((y : ℂ) * I) = -(y : ℂ) := by
      calc
        I * ((y : ℂ) * I) = I * (I * (y : ℂ)) := by rw [mul_comm (y : ℂ) I]
        _ = (I * I) * (y : ℂ) := by rw [← mul_assoc]
        _ = -(y : ℂ) := by rw [I_mul_I]; simp
    rw [hiy]
  simp only [lift, harg, Complex.exp_add, Complex.ofReal_exp]

private lemma normSq_one_sub_eq {r : ℂ} (hr : Complex.normSq r = 1) (b : ℝ) :
    Complex.normSq (1 - (Real.exp (-b) : ℂ) * r) =
      2 * Real.exp (-b) * (Real.cosh b - r.re) := by
  rw [Complex.normSq_sub]
  rw [Complex.normSq_one, Complex.normSq_mul, Complex.normSq_ofReal, hr]
  simp only [one_mul]
  have hc : (conj ((Real.exp (-b) : ℂ) * r)).re = Real.exp (-b) * r.re := by
    rw [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp
  rw [hc]
  rw [Real.cosh_eq, Real.exp_neg]
  field_simp

private lemma sinh_factor_vertical (b : ℝ) :
    Real.sinh b * (2 * Real.exp (-b)) = 1 - Real.exp (-b) ^ 2 := by
  rw [Real.sinh_eq, Real.exp_neg]
  field_simp

lemma term_vertical_ratio {v r : ℂ} {n : ℕ} {x y : ℝ}
    (hr : ‖r‖ = 1)
    (hrx : r = v * lift n (x : ℂ)) (hy : 0 < y) (hn : 1 ≤ n) :
    (term n v ((x : ℂ) + (y : ℂ) * I)).re / y =
      Krzyz.Height.scaledKernel n y r.re := by
  let b : ℝ := y / n
  have hnpos : 0 < n := by omega
  have hb : 0 < b := div_pos hy (by positivity)
  have hw : v * lift n ((x : ℂ) + (y : ℂ) * I) =
      (Real.exp (-b) : ℂ) * r := by
    rw [lift_vertical]
    calc
      v * (lift n (x : ℂ) * (Real.exp (-y / n) : ℂ)) =
          (v * lift n (x : ℂ)) * (Real.exp (-y / n) : ℂ) := by rw [mul_assoc]
      _ = r * (Real.exp (-y / n) : ℂ) := by rw [hrx]
      _ = (Real.exp (-b) : ℂ) * r := by
        have harg : -y / (n : ℝ) = -(y / n) := by ring
        rw [harg]
        exact mul_comm _ _
  have hnormw : ‖v * lift n ((x : ℂ) + (y : ℂ) * I)‖ = Real.exp (-b) := by
    rw [hw, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hr]
    ring
  have hnormwSq : ‖v * lift n ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 = Real.exp (-b) ^ 2 := by
    rw [hnormw]
  have hden : ‖1 - v * lift n ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 =
      2 * Real.exp (-b) * (Real.cosh b - r.re) := by
    have hrs : Complex.normSq r = 1 := by rw [Complex.normSq_eq_norm_sq, hr]; norm_num
    rw [← Complex.normSq_eq_norm_sq, hw, normSq_one_sub_eq hrs b]
  have hnum : 1 - ‖v * lift n ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 =
      2 * Real.exp (-b) * Real.sinh b := by
    rw [hnormwSq]
    calc
      1 - Real.exp (-b) ^ 2 = Real.sinh b * (2 * Real.exp (-b)) := (sinh_factor_vertical b).symm
      _ = 2 * Real.exp (-b) * Real.sinh b := by ring
  have hposden : 0 < Real.cosh b - r.re := by
    have hrre : r.re ≤ 1 := by
      have := Complex.re_le_norm r
      simpa [hr] using this
    have hc : 1 < Real.cosh b := (Real.one_lt_cosh).2 hb.ne'
    linarith
  rw [term, Krzyz.herglotz, cayley_re_vertical, hnum, hden]
  have he : Real.exp (-b) ≠ 0 := (Real.exp_pos _).ne'
  have hy0 : y ≠ 0 := hy.ne'
  rw [Krzyz.Height.scaledKernel_eq (by positivity)]
  simp only [b]
  field_simp [he, hy0, hposden.ne']

/-! The atomic sum and its strict vertical monotonicity. -/

/-- The vertical quotient of the phase is exactly the finite sum of the
hyperbolic kernels from `Krzyz.Height`. -/
theorem vertical_ratio_eq_weighted {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n)
    (a : Atoms N f) (x y : ℝ) (hy : 0 < y) :
    (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y =
      Krzyz.Height.weightedRatio Finset.univ a.mass
        (fun j => (a.node j * lift n (x : ℂ)).re) (n : ℝ) y := by
  rw [Y, I_mul_im, re_sum, Finset.sum_div]
  unfold Krzyz.Height.weightedRatio
  apply Finset.sum_congr rfl
  intro j hj
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  let r : ℂ := a.node j * lift n (x : ℂ)
  have hr : ‖r‖ = 1 := by
    dsimp [r]
    rw [norm_mul, a.unit, lift_norm]
    simp
  have h := term_vertical_ratio hr rfl hy hn
  calc
    a.mass j * (term n (a.node j) ((x : ℂ) + (y : ℂ) * I)).re / y =
        a.mass j * ((term n (a.node j) ((x : ℂ) + (y : ℂ) * I)).re / y) := by rw [mul_div_assoc]
    _ = a.mass j * Krzyz.Height.scaledKernel (n : ℝ) y r.re := by rw [h]
    _ = a.mass j * Krzyz.Height.scaledKernel (n : ℝ) y
          (a.node j * lift n (x : ℂ)).re := by rfl

/-- The actual atomic vertical ratio is strictly decreasing at positive heights. -/
theorem vertical_ratio_strictAntiOn {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    StrictAntiOn (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) (Set.Ioi 0) := by
  let c : Fin N → ℝ := fun j => (a.node j * lift n (x : ℂ)).re
  have hnonempty : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hs : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  have hmass : ∀ j ∈ (Finset.univ : Finset (Fin N)), 0 < a.mass j := fun j _ => a.positive j
  have hc : ∀ j ∈ (Finset.univ : Finset (Fin N)), -1 ≤ c j ∧ c j ≤ 1 := by
    intro j hj
    have hr : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
      rw [norm_mul, a.unit, lift_norm]
      simp
    have habs := Complex.abs_re_le_norm (a.node j * lift n (x : ℂ))
    rw [hr] at habs
    exact abs_le.mp habs
  have hStrict : StrictAntiOn
      (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c (n : ℝ) y)
      (Set.Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
    · intro y hy
      have hder := Krzyz.Height.weightedRatio_hasDerivAt
        (s := Finset.univ) (weight := a.mass) (c := c) (n := (n : ℝ))
        (y := y) (by positivity) hy (fun j hj => (hc j hj).2)
      exact hder.continuousAt.continuousWithinAt
    · intro y hy
      have hy' : 0 < y := by simpa [Set.mem_Ioi] using hy
      exact Krzyz.Height.weightedRatio_deriv_neg
        (s := Finset.univ) (weight := a.mass) (c := c) (n := (n : ℝ))
        (y := y) hs (by positivity) hy' hmass (fun j hj => (hc j hj).1) (fun j hj => (hc j hj).2)
  intro y hy z hz hyz
  change (Y a n ((x : ℂ) + (z : ℂ) * I)).im / z <
    (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y
  rw [vertical_ratio_eq_weighted hn a x z (by simpa [Set.mem_Ioi] using hz),
    vertical_ratio_eq_weighted hn a x y (by simpa [Set.mem_Ioi] using hy)]
  exact hStrict hy hz hyz

private lemma cosh_div_tendsto_atTop {n : ℝ} (hn : 0 < n) :
    Tendsto (fun y : ℝ => Real.cosh (y / n)) atTop atTop := by
  apply tendsto_atTop_mono' atTop
    (Filter.Eventually.of_forall fun y => ?_)
    ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hn)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  change Real.exp (y / n) / 2 ≤ Real.cosh (y / n)
  rw [Real.cosh_eq]
  have he : 0 < Real.exp (-(y / n)) := Real.exp_pos _
  linarith

private lemma scaledKernel_tendsto_zero {n c : ℝ} (hn : 0 < n) (hc : c ≤ 1) :
    Tendsto (fun y : ℝ => Krzyz.Height.scaledKernel n y c) atTop (𝓝 0) := by
  have hcosh := cosh_div_tendsto_atTop hn
  have hbound : ∀ᶠ y : ℝ in atTop,
      0 ≤ Krzyz.Height.scaledKernel n y c ∧
        Krzyz.Height.scaledKernel n y c ≤ 2 / y := by
    filter_upwards [hcosh.eventually_ge_atTop 2, Filter.eventually_gt_atTop 0] with y hy2 hy0
    have hb : 0 < y / n := div_pos hy0 hn
    have hcosh2 : 2 ≤ Real.cosh (y / n) := hy2
    have hsinh0 : 0 ≤ Real.sinh (y / n) := Real.sinh_nonneg_iff.mpr hb.le
    have hsinh : Real.sinh (y / n) ≤ Real.cosh (y / n) := by
      rw [Real.sinh_eq, Real.cosh_eq]
      nlinarith [Real.exp_pos (y / n), Real.exp_pos (-(y / n))]
    have hden : 0 < y * (Real.cosh (y / n) - c) :=
      mul_pos hy0 (by linarith [Real.one_lt_cosh.mpr hb.ne'])
    rw [Krzyz.Height.scaledKernel_eq hn]
    constructor
    · exact div_nonneg hsinh0 hden.le
    · apply (div_le_div_iff₀ hden hy0).2
      have hfactor : Real.cosh (y / n) ≤ 2 * (Real.cosh (y / n) - c) := by linarith
      calc
        Real.sinh (y / n) * y ≤ Real.cosh (y / n) * y := by nlinarith
        _ ≤ 2 * (Real.cosh (y / n) - c) * y := by gcongr
        _ = 2 * (y * (Real.cosh (y / n) - c)) := by ring
  have hinv : Tendsto (fun y : ℝ => 2 / y) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul (2 : ℝ))
  apply squeeze_zero'
  · exact hbound.mono fun _ h => h.1
  · exact hbound.mono fun _ h => h.2
  · exact hinv

private lemma sinh_div_scaled_tendsto_one {n : ℝ} (hn : 0 < n) :
    Tendsto (fun y : ℝ => Real.sinh (y / n) / (y / n))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hleft : (𝓝[>] (0 : ℝ)) ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
  have ht : Tendsto (fun y : ℝ => y / n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [id_eq] using (tendsto_id.div_const n).mono_left hleft
  have heq := Real.isEquivalent_sinh.comp_tendsto ht
  have hne : ∀ᶠ y in 𝓝[>] (0 : ℝ), y / n ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (div_pos (Set.mem_Ioi.mp hy) hn).ne'
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one
    (u := Real.sinh ∘ fun y : ℝ => y / n) (v := id ∘ fun y => y / n) hne).mp heq
  convert hratio using 1
  funext y
  rfl

/-- At a regular angular parameter, the scalar vertical kernel has its
boundary value `1 / (n * (1-c))`. -/
theorem scaledKernel_tendsto_nhdsGT_zero {n c : ℝ} (hn : 0 < n) (hc : c < 1) :
    Tendsto (fun y : ℝ => Krzyz.Height.scaledKernel n y c)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (n * (1 - c)))) := by
  have ht : Tendsto (fun y : ℝ => y / n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [id_eq] using (tendsto_id.div_const n).mono_left
      (nhdsWithin_le_nhds : (𝓝[>] (0 : ℝ)) ≤ 𝓝 (0 : ℝ))
  have hcosh : Tendsto (fun y : ℝ => Real.cosh (y / n)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [Function.comp_def, Real.cosh_zero] using
      (Real.continuous_cosh.continuousAt.tendsto.comp ht)
  have hden : Tendsto (fun y : ℝ => n * (Real.cosh (y / n) - c))
      (𝓝[>] (0 : ℝ)) (𝓝 (n * (1 - c))) := by
    simpa using tendsto_const_nhds.mul (hcosh.sub tendsto_const_nhds)
  have hquot := (sinh_div_scaled_tendsto_one hn).div hden
      (mul_ne_zero hn.ne' (sub_ne_zero.mpr (Ne.symm hc.ne)))
  have hEq : (fun y : ℝ => Krzyz.Height.scaledKernel n y c) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun y => (Real.sinh (y / n) / (y / n)) / (n * (Real.cosh (y / n) - c))) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hypos : 0 < y := Set.mem_Ioi.mp hy
    have hcd : Real.cosh (y / n) - c ≠ 0 := by
      have : 1 < Real.cosh (y / n) := (Real.one_lt_cosh).2 (div_pos hypos hn).ne'
      linarith
    rw [Krzyz.Height.scaledKernel_eq hn]
    field_simp [ne_of_gt hypos, hn.ne', hcd]
  exact hquot.congr' hEq.symm

/-- At the angular pole the scalar kernel diverges at the boundary. -/
theorem scaledKernel_tendsto_atTop_nhdsGT_zero {n : ℝ} (hn : 0 < n) :
    Tendsto (fun y : ℝ => Krzyz.Height.scaledKernel n y 1)
      (𝓝[>] (0 : ℝ)) atTop := by
  apply tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) ?_ tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hypos : 0 < y := Set.mem_Ioi.mp hy
  have hb : 0 < y / n := div_pos hypos hn
  have hexp : Real.exp (-(y / n)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb.le)
  have hfactor : Real.cosh (y / n) - 1 ≤ Real.sinh (y / n) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    linarith
  have hden : 0 < y * (Real.cosh (y / n) - 1) :=
    mul_pos hypos (by linarith [Real.one_lt_cosh.mpr hb.ne'])
  rw [Krzyz.Height.scaledKernel_eq hn]
  rw [← one_div]
  apply (div_le_div_iff₀ hypos hden).2
  nlinarith

theorem vertical_ratio_tendsto_zero_atTop {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n)
    (a : Atoms N f) (x : ℝ) :
    Tendsto (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y)
      atTop (𝓝 0) := by
  have hwt : Tendsto (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass
      (fun j => (a.node j * lift n (x : ℂ)).re) (n : ℝ) y) atTop (𝓝 0) := by
    unfold Krzyz.Height.weightedRatio
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun j hj => by
      have hc : (a.node j * lift n (x : ℂ)).re ≤ 1 := by
        have hnorm : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
          rw [norm_mul, a.unit, lift_norm]
          simp
        exact (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hnorm)).2
      simpa using (scaledKernel_tendsto_zero (n := (n : ℝ))
        (c := (a.node j * lift n (x : ℂ)).re) (by positivity) hc).const_mul (a.mass j)
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Finset.sum_const_zero] using hsum
  have heq : (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass
      (fun j => (a.node j * lift n (x : ℂ)).re) (n : ℝ) y) =ᶠ[atTop]
      (fun y => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with y hy
    exact (vertical_ratio_eq_weighted hn a x y hy).symm
  exact hwt.congr' heq

/-- At a regular boundary parameter, the vertical quotient tends to the sum of
the atomic boundary slopes. -/
theorem vertical_ratio_tendsto_boundary {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n)
    (a : Atoms N f) (x : ℝ)
    (hreg : ∀ j : Fin N, (a.node j * lift n (x : ℂ)).re < 1) :
    Tendsto (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ j : Fin N, a.mass j *
        (1 / ((n : ℝ) * (1 - (a.node j * lift n (x : ℂ)).re))))) := by
  let c : Fin N → ℝ := fun j => (a.node j * lift n (x : ℂ)).re
  have hwt : Tendsto (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c
      (n : ℝ) y) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ j : Fin N, a.mass j * (1 / ((n : ℝ) * (1 - c j))))) := by
    unfold Krzyz.Height.weightedRatio
    simpa using (tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun j hj => by
      simpa [c] using (scaledKernel_tendsto_nhdsGT_zero (n := (n : ℝ))
        (c := c j) (by positivity) (hreg j)).const_mul (a.mass j))
  have heq : (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c
      (n : ℝ) y) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun y => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (vertical_ratio_eq_weighted hn a x y (Set.mem_Ioi.mp hy)).symm
  have h := hwt.congr' heq
  convert h using 1

end Krzyz.Phase
