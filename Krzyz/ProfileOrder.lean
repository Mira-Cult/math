module

public import Krzyz.Graph
public import Krzyz.Profile
public import Krzyz.ProfileShape
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

@[expose] public section
noncomputable section

open Set Complex
open scoped Real ComplexConjugate

namespace Krzyz.Profile

open Krzyz.Phase

/-- The normalized sine height on the real boundary parameter. -/
def ψ (g : Graph atoms 1) (t : ℝ) : ℝ :=
  (Complex.sin (g.X₀ t)).im / Real.exp 1

private lemma graphPoint_im (w : ℝ → ℝ) (x : ℝ) :
    (graphPoint w x).im = w x := by simp [graphPoint]

private lemma graphPoint_re (w : ℝ → ℝ) (x : ℝ) :
    (graphPoint w x).re = x := by simp [graphPoint]

private lemma graph_w_pos_iff_cos_pos (g : Graph atoms 1) (x : ℝ) :
    0 < g.w x ↔ 0 < Real.cos x := by
  exact (g.active x).trans (active_iff x)

private lemma graph_w_zero_of_cos_nonpos (g : Graph atoms 1) (x : ℝ)
    (hcos : ¬ 0 < Real.cos x) : g.w x = 0 := by
  apply le_antisymm
  · exact not_lt.mp (by rwa [graph_w_pos_iff_cos_pos])
  · exact g.nonneg x

private lemma graph_boundary_shape (g : Graph atoms 1) (x : ℝ)
    (hw : 0 < g.w x) : Real.cos x = Profile.shape (g.w x) := by
  have hq : (Q atoms 1 (graphPoint g.w x)).im = 0 := g.real x
  have hy : 0 < (graphPoint g.w x).im := by rw [graphPoint_im]; exact hw
  simpa [Profile.shape, graphPoint_re, graphPoint_im] using
    (Profile.boundary_coords hy hq).1

/-- The model height graph is even. -/
theorem graph_w_even (g : Graph atoms 1) (x : ℝ) : g.w (-x) = g.w x := by
  by_cases hcos : 0 < Real.cos x
  · have hwx : 0 < g.w x := (graph_w_pos_iff_cos_pos g x).mpr hcos
    have hwn : 0 < g.w (-x) := by
      rw [graph_w_pos_iff_cos_pos, Real.cos_neg]
      exact hcos
    have hxshape := graph_boundary_shape g x hwx
    have hnshape := graph_boundary_shape g (-x) hwn
    have heq : Profile.shape (g.w (-x)) = Profile.shape (g.w x) := by
      calc
        Profile.shape (g.w (-x)) = Real.cos (-x) := hnshape.symm
        _ = Real.cos x := by simp
        _ = Profile.shape (g.w x) := hxshape
    rcases lt_trichotomy (g.w (-x)) (g.w x) with hlt | he | hgt
    · have hs := Profile.shape_strictMonoOn (by simpa using hwn) (by simpa using hwx) hlt
      linarith [heq]
    · exact he
    · have hs := Profile.shape_strictMonoOn (by simpa using hwx) (by simpa using hwn) hgt
      linarith [heq]
  · have hcos' : ¬ 0 < Real.cos (-x) := by simpa [Real.cos_neg] using hcos
    rw [graph_w_zero_of_cos_nonpos g x hcos, graph_w_zero_of_cos_nonpos g (-x) hcos']

private lemma Q_conj (z : ℂ) : Q atoms 1 (conj z) = conj (Q atoms 1 z) := by
  rw [Q_eq, Q_eq]
  rw [← Complex.star_def]
  have hcot : cot (star z / 2) = star (cot (z / 2)) := by
    have harg : star (z / 2) = star z / 2 := by
      change (starRingEnd ℂ) (z / 2) = (starRingEnd ℂ) z / 2
      rw [map_div₀]
      simp only [starRingEnd_apply, star_ofNat]
    calc
      cot (star z / 2) = cot (star (z / 2)) := congrArg cot harg.symm
      _ = star (cot (z / 2)) := cot_conj _
  rw [star_add, hcot]

private lemma graphPoint_reflect (g : Graph atoms 1) (x : ℝ) :
    graphPoint g.w (-x) = -conj (graphPoint g.w x) := by
  apply Complex.ext <;> simp [graphPoint, graph_w_even]

/-- The graph coordinate is odd. -/
theorem chi_odd (g : Graph atoms 1) (x : ℝ) : g.χ (-x) = -g.χ x := by
  have htrace := g.trace x
  have htrace' := g.trace (-x)
  have hQ : Q atoms 1 (graphPoint g.w (-x)) =
      -conj (Q atoms 1 (graphPoint g.w x)) := by
    rw [graphPoint_reflect, Q_neg, Q_conj]
  have hre := congrArg Complex.re htrace'
  rw [hQ] at hre
  simp only [neg_re, conj_re] at hre
  have hxre := congrArg Complex.re htrace
  have hre' : -(Q atoms 1 (graphPoint g.w x)).re = g.χ (-x) := by simpa using hre
  have hxre' : (Q atoms 1 (graphPoint g.w x)).re = g.χ x := by simpa using hxre
  linarith

theorem chi_pos_endpoint (g : Graph atoms 1) : g.χ (π / 2) = R := by
  have hw : g.w (π / 2) = 0 :=
    graph_w_zero_of_cos_nonpos g _ (by simp)
  have hp : graphPoint g.w (π / 2) = ((π / 2 : ℝ) : ℂ) := by
    simp [graphPoint, hw]
  have hq : Q atoms 1 (graphPoint g.w (π / 2)) = R := by
    rw [hp]
    exact Q_pi_div_two
  have ht := congrArg Complex.re (g.trace (π / 2))
  rw [hq] at ht
  exact ht.symm

theorem chi_neg_endpoint (g : Graph atoms 1) : g.χ (-(π / 2)) = -R := by
  calc
    g.χ (-(π / 2)) = -g.χ (π / 2) := chi_odd g _
    _ = -R := by rw [chi_pos_endpoint]

theorem chi_pi (g : Graph atoms 1) : g.χ π = π := by
  have hw : g.w π = 0 := graph_w_zero_of_cos_nonpos g π (by simp)
  have hp : graphPoint g.w π = (π : ℂ) := by simp [graphPoint, hw]
  have hcot : cot ((π : ℂ) / 2) = 0 := by
    have hcos : cos ((π : ℂ) / 2) = 0 := by
      rw [show (π : ℂ) / 2 = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cos, Real.cos_pi_div_two]
      simp
    have hsin : sin ((π : ℂ) / 2) = 1 := by
      rw [show (π : ℂ) / 2 = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_sin, Real.sin_pi_div_two]
      norm_num
    rw [cot, hcos, hsin]
    simp
  have hq : Q atoms 1 (graphPoint g.w π) = (π : ℂ) := by
    rw [hp, Q_eq, hcot]
    simp
  have ht := congrArg Complex.re (g.trace π)
  rw [hq] at ht
  exact ht.symm

private lemma chi_central_mem_iff (g : Graph atoms 1) (x : ℝ) :
    x ∈ Ioo (-(π / 2)) (π / 2) ↔ g.χ x ∈ Ioo (-R) R := by
  constructor
  · intro hx
    constructor
    · have h := g.χ.strictMono hx.1
      rw [chi_neg_endpoint] at h
      exact h
    · have h := g.χ.strictMono hx.2
      rw [chi_pos_endpoint] at h
      exact h
  · intro hx
    rcases hx with ⟨hlo, hhi⟩
    constructor
    · by_contra h
      have hle : x ≤ -(π / 2) := le_of_not_gt h
      have hm := g.χ.monotone hle
      rw [chi_neg_endpoint] at hm
      linarith
    · by_contra h
      have hle : π / 2 ≤ x := le_of_not_gt h
      have hm := g.χ.monotone hle
      rw [chi_pos_endpoint] at hm
      linarith

private lemma chi_sub_period (g : Graph atoms 1) (x : ℝ) (k : ℤ) :
    g.χ (x - k * (2 * π)) = g.χ x - k * (2 * π) := by
  have hper : Function.Periodic (fun t : ℝ => g.χ t - t) (2 * π) := by
    intro t
    have h := g.translate t
    simpa [period] using congrArg (fun y : ℝ => y - (t + 2 * π)) h
  have h := hper.int_mul (-k) x
  have heq : x + (-k : ℤ) * (2 * π) = x - k * (2 * π) := by
    push_cast
    ring
  rw [heq] at h
  linarith

theorem w_positive_iff_translated_interval (g : Graph atoms 1) (x : ℝ) :
    0 < g.w x ↔ ∃ k : ℤ, g.χ x - k * (2 * π) ∈ Ioo (-R) R := by
  have hactive : 0 < g.w x ↔
      ∃ k : ℤ, x - k * (2 * π) ∈ Ioo (-(π / 2)) (π / 2) :=
    (g.active x).trans (active_iff_translate x)
  constructor
  · intro hw
    obtain ⟨k, hk⟩ := hactive.mp hw
    refine ⟨k, ?_⟩
    have hm := (chi_central_mem_iff g (x - k * (2 * π))).mp hk
    rw [chi_sub_period] at hm
    exact hm
  · rintro ⟨k, hk⟩
    apply hactive.mpr
    refine ⟨k, ?_⟩
    apply (chi_central_mem_iff g (x - k * (2 * π))).mpr
    simpa [chi_sub_period] using hk

private lemma chi_symm_odd (g : Graph atoms 1) (t : ℝ) :
    g.χ.symm (-t) = -g.χ.symm t := by
  apply g.χ.injective
  calc
    g.χ (g.χ.symm (-t)) = -t := g.χ.apply_symm_apply _
    _ = g.χ (-g.χ.symm t) := by rw [chi_odd, g.χ.apply_symm_apply]

theorem X₀_odd (g : Graph atoms 1) (t : ℝ) :
    g.X₀ (-t) = -conj (g.X₀ t) := by
  simp only [Graph.X₀, chi_symm_odd]
  exact graphPoint_reflect g _

private lemma chi_symm_translate (g : Graph atoms 1) (t : ℝ) :
    g.χ.symm (t + 2 * π) = g.χ.symm t + 2 * π := by
  apply g.χ.injective
  have htr := g.translate (g.χ.symm t)
  have htr' : g.χ (g.χ.symm t + 2 * π) =
      g.χ (g.χ.symm t) + 2 * π := by simpa [period] using htr
  rw [g.χ.apply_symm_apply, htr']
  simp

theorem X₀_translate (g : Graph atoms 1) (t : ℝ) :
    g.X₀ (t + 2 * π) = g.X₀ t + (2 * π : ℂ) := by
  calc
    g.X₀ (t + 2 * π) = graphPoint g.w (g.χ.symm t + period 1) := by
      simp [Graph.X₀, chi_symm_translate, period]
    _ = graphPoint g.w (g.χ.symm t) + (period 1 : ℂ) :=
      graphPoint_periodic g.w 1 g.per _
    _ = g.X₀ t + (2 * π : ℂ) := by simp [Graph.X₀, period]

theorem X₀_im_pos_iff (g : Graph atoms 1) (t : ℝ) :
    0 < (g.X₀ t).im ↔ ∃ k : ℤ, t - k * (2 * π) ∈ Ioo (-R) R := by
  have him : (g.X₀ t).im = g.w (g.χ.symm t) := by simp [Graph.X₀, graphPoint]
  rw [him, w_positive_iff_translated_interval]
  simp only [g.χ.apply_symm_apply]

private lemma ψ_formula (g : Graph atoms 1) (t : ℝ) :
    ψ g t = Real.cos (g.χ.symm t) * Real.sinh (g.w (g.χ.symm t)) / Real.exp 1 := by
  simp [ψ, Graph.X₀, graphPoint, Profile.sin_im]

private lemma ψ_pos_iff_X₀_im_pos (g : Graph atoms 1) (t : ℝ) :
    0 < ψ g t ↔ 0 < (g.X₀ t).im := by
  have him : (g.X₀ t).im = g.w (g.χ.symm t) := by simp [Graph.X₀, graphPoint]
  rw [him]
  constructor
  · intro hψ
    by_contra hnot
    have hz : g.w (g.χ.symm t) = 0 := by
      apply le_antisymm (not_lt.mp hnot) (g.nonneg _)
    rw [ψ_formula, hz] at hψ
    norm_num at hψ
  · intro hw
    rw [ψ_formula]
    have hc := (graph_w_pos_iff_cos_pos g (g.χ.symm t)).mp hw
    exact div_pos (mul_pos hc (Real.sinh_pos_iff.mpr hw)) (Real.exp_pos _)

theorem ψ_pos_iff_translated_interval (g : Graph atoms 1) (t : ℝ) :
    0 < ψ g t ↔ ∃ k : ℤ, t - k * (2 * π) ∈ Ioo (-R) R :=
  (ψ_pos_iff_X₀_im_pos g t).trans (X₀_im_pos_iff g t)

theorem ψ_nonneg (g : Graph atoms 1) (t : ℝ) : 0 ≤ ψ g t := by
  by_cases hw : 0 < (g.X₀ t).im
  · exact (ψ_pos_iff_X₀_im_pos g t).mpr hw |>.le
  · have hz : g.w (g.χ.symm t) = 0 := by
      have him : (g.X₀ t).im = g.w (g.χ.symm t) := by simp [Graph.X₀, graphPoint]
      rw [him] at hw
      exact le_antisymm (not_lt.mp hw) (g.nonneg _)
    rw [ψ_formula, hz]
    simp

theorem ψ_even (g : Graph atoms 1) (t : ℝ) : ψ g (-t) = ψ g t := by
  unfold ψ
  rw [X₀_odd]
  simp [Complex.sin_neg, Complex.sin_conj]

theorem ψ_continuous (g : Graph atoms 1) : Continuous (ψ g) := by
  unfold ψ
  exact (Complex.continuous_im.comp
    (Complex.continuous_sin.comp g.X₀_continuous)).div_const (Real.exp 1)

theorem ψ_periodic (g : Graph atoms 1) (t : ℝ) : ψ g (t + 2 * π) = ψ g t := by
  unfold ψ
  rw [X₀_translate, Complex.sin_add_two_pi]

theorem central_arc (g : Graph atoms 1) :
    Arc atoms 1 g.w (-(π / 2)) 0 (π / 2) := by
  refine ⟨by have := Real.pi_pos; linarith, by have := Real.pi_pos; linarith,
    pole_zero, ?_, ?_, ?_, ?_⟩
  · exact graph_w_zero_of_cos_nonpos g _ (by simp)
  · exact graph_w_zero_of_cos_nonpos g _ (by simp)
  · intro x hx
    exact (g.active x).mpr (active_central hx)
  · intro x hx hnot
    by_contra hne
    exact hnot ((regular_central_iff hx).mpr hne)

end Krzyz.Profile
end
