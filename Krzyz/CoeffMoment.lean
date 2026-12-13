module

public import Krzyz.Horizontal
public import Krzyz.LineLimit
public import Krzyz.Critical

/-! Boundary cosine moment of the primary inverse. -/

open Set Filter Topology Complex Asymptotics MeasureTheory
open scoped Interval
open Krzyz.Slit (upper)
@[expose] public section
noncomputable section
namespace Krzyz.Phase

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f}

private theorem weighted_limit (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (σ : ℂ) (c : ℝ) :
    IntervalIntegrable (fun t : ℝ => g.D t * exp (σ * (t : ℂ))) volume
        c (c + period n) ∧
    Tendsto (fun y : ℝ => ∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (σ * ((t : ℂ) + (y : ℂ) * I))) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ in c..c + period n,
        g.D t * exp (σ * (t : ℂ)))) := by
  have hc : ContinuousOn (fun z : ℂ => deriv X z * exp (σ * z)) upper := by
    apply ContinuousOn.mul
    · exact fun _ hz => (hX.1 _ hz).deriv.continuousAt.continuousWithinAt
    · exact (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  classical
  let S := (g.finite_critical c (c + period n)).toFinset
  apply Krzyz.Slit.line_limit_interval hc S c (c + period n)
  · intro t ht hn
    have hd : Tendsto (deriv X) (𝓝[upper] (t : ℂ)) (𝓝 (g.D t)) :=
      g.derivative_limit hX fun he =>
        hn ((g.finite_critical c (c + period n)).mem_toFinset.mpr ⟨ht, he⟩)
    have he : Tendsto (fun z : ℂ => exp (σ * z))
        (𝓝[upper] (t : ℂ)) (𝓝 (exp (σ * (t : ℂ)))) := by
      have hcont : Continuous (fun z : ℂ => exp (σ * z)) := by fun_prop
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hd.mul he
  · intro t _ ht
    have hb := g.critical_bound hX
      (((g.finite_critical c (c + period n)).mem_toFinset.mp ht).2)
    have he : Tendsto (fun z : ℂ => exp (σ * z))
        (𝓝[upper] (t : ℂ)) (𝓝 (exp (σ * (t : ℂ)))) := by
      have hcont : Continuous (fun z : ℂ => exp (σ * z)) := by fun_prop
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨-2/3, by norm_num, ?_⟩
    simpa only [mul_one] using hb.mul (he.isBigO_one ℝ)

private theorem boundary_minus (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      g.D t * exp (-(I * (t : ℂ)))) =
      (period n : ℂ) * coeff n f := by
  have ht := (weighted_limit g hX (-I) c).2
  have ht' : Tendsto (fun y : ℝ => ∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (-I * ((t : ℂ) + (y : ℂ) * I))) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ in c..c + period n,
        g.D t * exp (-(I * (t : ℂ))))) := by
    simpa only [neg_mul] using ht
  refine tendsto_nhds_unique_of_eventuallyEq ht' tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  simpa only [neg_mul] using horizontal_minus a g.hn hX y hy c

private theorem boundary_plus (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      g.D t * exp (I * (t : ℂ))) = 0 := by
  have ht := (weighted_limit g hX I c).2
  refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact horizontal_plus a g.hn hX y hy c

private theorem exp_sum_cos (t : ℝ) :
    exp (-(I * (t : ℂ))) + exp (I * (t : ℂ)) =
      2 * (Real.cos t : ℂ) := by
  calc
    _ = 2 * Complex.cos (t : ℂ) := by rw [Complex.cos]; ring_nf
    _ = 2 * (Real.cos t : ℂ) := by rw [Complex.ofReal_cos]

private theorem boundary_cos_complex (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      g.D t * (Real.cos t : ℂ)) =
      ((period n : ℂ) * coeff n f) / 2 := by
  have hiMinus := (weighted_limit g hX (-I) c).1
  have hiPlus := (weighted_limit g hX I c).1
  have hiMinus' : IntervalIntegrable
      (fun t : ℝ => g.D t * exp (-(I * (t : ℂ)))) volume
      c (c + period n) := by simpa only [neg_mul] using hiMinus
  have he :
      (∫ t : ℝ in c..c + period n,
        g.D t * exp (-(I * (t : ℂ)))) +
      (∫ t : ℝ in c..c + period n,
        g.D t * exp (I * (t : ℂ))) =
      (2 : ℂ) * (∫ t : ℝ in c..c + period n,
        g.D t * (Real.cos t : ℂ)) := by
    rw [← intervalIntegral.integral_add hiMinus' hiPlus]
    conv_lhs =>
      congr
      intro t
      rw [← mul_add, exp_sum_cos]
      ring_nf
    rw [intervalIntegral.integral_mul_const]
    ring
  rw [boundary_minus g hX c, boundary_plus g hX c, add_zero] at he
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  simpa only [mul_comm (2 : ℂ) (∫ t : ℝ in c..c + period n,
    g.D t * (Real.cos t : ℂ))] using he.symm

/-- The first Fourier moment of the real boundary derivative. -/
theorem Graph.cosine_moment (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (h₀ : Normalized n f) (c : ℝ) :
    (∫ t : ℝ in c..c + period n, g.ρ t * Real.cos t) =
      -(Real.pi * n * ‖coeff n f‖) := by
  have hc : Continuous (fun t : ℝ => (Real.cos t : ℂ)) := by fun_prop
  have hi : IntervalIntegrable (fun t : ℝ => g.D t * (Real.cos t : ℂ))
      volume c (c + period n) :=
    (g.integrable_D c (c + period n)).mul_continuousOn hc.continuousOn
  have he := congrArg Complex.re (boundary_cos_complex g hX c)
  have he' : (∫ t : ℝ in c..c + period n,
      (g.D t * (Real.cos t : ℂ)).re) =
      (((period n : ℂ) * coeff n f) / 2).re := by
    have hre := intervalIntegral.intervalIntegral_re hi
    simp only [RCLike.re_eq_complex_re] at hre
    rw [hre]
    exact he
  have hp (t : ℝ) : (g.D t * (Real.cos t : ℂ)).re =
      g.ρ t * Real.cos t := by
    simp only [Graph.ρ, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  simp_rw [hp] at he'
  rw [h₀.2] at he'
  have hs : (∫ t : ℝ in c..c + period n, g.ρ t * Real.cos t) =
      -(2 * Real.pi * n * ‖coeff n f‖) / 2 := by simpa [period] using he'
  calc
    _ = -(2 * Real.pi * n * ‖coeff n f‖) / 2 := hs
    _ = -(Real.pi * n * ‖coeff n f‖) := by ring

end Krzyz.Phase
