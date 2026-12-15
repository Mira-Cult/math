module

public import Krzyz.Jets
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! Circle Fourier moments of holomorphic disk data. -/

open Set Filter Topology Complex ComplexConjugate MeasureTheory Metric
open scoped Interval
@[expose] public section
noncomputable section
namespace Krzyz.Jet

private theorem circle_eq (r t : ℝ) :
    circleMap 0 r t = (r : ℂ) * exp (I * (t : ℂ)) := by
  simp [circleMap, mul_comm]

private theorem circle_dir (r t : ℝ) :
    circleMap 0 r t * direction t = (r : ℂ) := by
  simp only [circleMap, zero_add, direction]
  rw [mul_comm (t : ℂ) I]
  rw [mul_assoc, ← Complex.exp_add]
  simp

private theorem circle_ne_zero {r : ℝ} (hr : 0 < r) (t : ℝ) :
    circleMap 0 r t ≠ 0 := by
  simp [circleMap, hr.ne']

private theorem circle_integrand_negative {r : ℝ} (hr : 0 < r)
    (p : ℂ → ℂ) (k : ℕ) (t : ℝ) :
    deriv (circleMap 0 r) t *
      ((1 / (circleMap 0 r t - 0) ^ (k + 1)) * p (circleMap 0 r t)) =
      I * (r : ℂ)⁻¹ ^ k * (p (circleMap 0 r t) * direction t ^ k) := by
  have hz := circle_ne_zero hr t
  have hc := circle_dir r t
  rw [deriv_circleMap]
  simp only [sub_zero]
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hpow : (circleMap 0 r t)^k * direction t ^ k = (r : ℂ)^k := by
    simpa only [mul_pow] using congrArg (fun z : ℂ => z ^ k) hc
  field_simp [hz, hrC]
  calc
    circleMap 0 r t * p (circleMap 0 r t) =
      circleMap 0 r t * p (circleMap 0 r t) *
        (((circleMap 0 r t)^k * direction t ^ k) * (1 / (r : ℂ))^k) := by
          rw [hpow]
          simp [hrC]
    _ = circleMap 0 r t ^ (k + 1) * p (circleMap 0 r t) *
        (1 / (r : ℂ))^k * direction t ^ k := by rw [pow_succ]; ring

private theorem circle_moment_p (p : ℂ → ℂ)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      p (circleMap 0 r t) * direction t ^ k) =
      (2 * Real.pi : ℂ) * (r : ℂ)^k * coeff k p := by
  have hd : DiffContOnCl ℂ p (Metric.ball (0 : ℂ) r) :=
    hp.diffContOnCl_ball (Metric.closedBall_subset_ball hr.2)
  have hc := hd.circleIntegral_one_div_sub_center_pow_smul hr.1 k
  have hcircle : (∮ z in C((0 : ℂ), r),
      (1 / (z - 0) ^ (k + 1)) • p z) =
      (I * (r : ℂ)⁻¹ ^ k) *
        (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          p (circleMap 0 r t) * direction t ^ k) := by
    rw [circleIntegral]
    simp only [smul_eq_mul]
    simp_rw [circle_integrand_negative hr.1 p k]
    rw [← intervalIntegral.integral_const_mul]
  rw [hcircle] at hc
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
  have hfactor : I * (r : ℂ)⁻¹ ^ k ≠ 0 :=
    mul_ne_zero I_ne_zero (pow_ne_zero _ (inv_ne_zero hrC))
  apply mul_left_cancel₀ hfactor
  calc
    (I * (r : ℂ)⁻¹ ^ k) *
        (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          p (circleMap 0 r t) * direction t ^ k) =
        (2 * Real.pi * I / k.factorial) * iteratedDeriv k p 0 := by
          simpa only [smul_eq_mul] using hc
    _ = (I * (r : ℂ)⁻¹ ^ k) *
        ((2 * Real.pi : ℂ) * (r : ℂ)^k * coeff k p) := by
          unfold coeff
          field_simp [hrC]
          have hu : (r : ℂ)^k * (r : ℂ)⁻¹ ^ k = 1 := by
            rw [← mul_pow]
            simp [hrC]
          calc
            iteratedDeriv k p 0 / ↑k.factorial =
                ((r : ℂ)^k * (r : ℂ)⁻¹ ^ k) *
                  (iteratedDeriv k p 0 / ↑k.factorial) := by rw [hu]; ring
            _ = (r : ℂ)^k * ((r : ℂ)⁻¹ ^ k * iteratedDeriv k p 0) /
                  ↑k.factorial := by ring
            _ = iteratedDeriv k p 0 * (1 / (r : ℂ))^k * (r : ℂ)^k /
                  ↑k.factorial := by simp only [one_div]; ring

private theorem circle_integrand_positive {r : ℝ} (p : ℂ → ℂ)
    {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    deriv (circleMap 0 r) t *
      (p (circleMap 0 r t) * (circleMap 0 r t) ^ (k - 1)) =
      I * (r : ℂ)^k *
        (p (circleMap 0 r t) * exp (I * (t : ℂ)) ^ k) := by
  rw [deriv_circleMap]
  calc
    circleMap 0 r t * I *
        (p (circleMap 0 r t) * (circleMap 0 r t) ^ (k - 1)) =
      I * p (circleMap 0 r t) *
        ((circleMap 0 r t) ^ (k - 1) * circleMap 0 r t) := by ring
    _ = I * p (circleMap 0 r t) * (circleMap 0 r t)^k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    _ = I * (r : ℂ)^k *
        (p (circleMap 0 r t) * exp (I * (t : ℂ)) ^ k) := by
      rw [circle_eq, mul_pow]
      ring

private theorem circle_positive_zero (p : ℂ → ℂ)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      p (circleMap 0 r t) * exp (I * (t : ℂ)) ^ k) = 0 := by
  have hp' : DifferentiableOn ℂ
      (fun z : ℂ => p z * z^(k - 1)) (Metric.ball 0 1) :=
    hp.mul (by fun_prop)
  have hd : DiffContOnCl ℂ
      (fun z : ℂ => p z * z^(k - 1)) (Metric.ball 0 r) :=
    hp'.diffContOnCl_ball (Metric.closedBall_subset_ball hr.2)
  have hc := hd.circleIntegral_eq_zero hr.1.le
  have hcircle : (∮ z in C((0 : ℂ), r), p z * z^(k - 1)) =
      (I * (r : ℂ)^k) *
        (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          p (circleMap 0 r t) * exp (I * (t : ℂ)) ^ k) := by
    rw [circleIntegral]
    simp only [smul_eq_mul]
    simp_rw [circle_integrand_positive p hk]
    rw [← intervalIntegral.integral_const_mul]
  rw [hcircle] at hc
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
  exact (mul_eq_zero.mp hc).resolve_left (mul_ne_zero I_ne_zero (pow_ne_zero _ hrC))

private theorem conj_exp_direction (t : ℝ) :
    conj (exp (I * (t : ℂ))) = direction t := by
  rw [← Complex.exp_conj]
  simp [direction]

private theorem circle_conj_zero (p : ℂ → ℂ)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      conj (p (circleMap 0 r t)) * direction t ^ k) = 0 := by
  calc
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      conj (p (circleMap 0 r t)) * direction t ^ k) =
      ∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
        conj (p (circleMap 0 r t) * exp (I * (t : ℂ)) ^ k) := by
        congr 1
        funext t
        rw [map_mul, map_pow, conj_exp_direction]
    _ = conj (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
        p (circleMap 0 r t) * exp (I * (t : ℂ)) ^ k) := by
          rw [intervalIntegral.intervalIntegral_conj]
    _ = 0 := by rw [circle_positive_zero p hp hr hk]; simp

private theorem circle_continuous (p : ℂ → ℂ)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Continuous (fun t : ℝ => p (circleMap 0 r t)) := by
  have hmem (t : ℝ) : circleMap 0 r t ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_circleMap_zero,
      abs_of_pos hr.1] using hr.2
  have hc : Continuous (fun t : ℝ => circleMap 0 r t) := by fun_prop
  exact hp.continuousOn.comp_continuous hc hmem

/-- The zeroth circle moment of the real part of a holomorphic function. -/
theorem weight_mean (p : ℂ → ℂ)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi, weight p r t) =
      2 * Real.pi * (p 0).re := by
  have hmean : (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      p (circleMap 0 r t)) = (2 * Real.pi : ℂ) * p 0 := by
    simpa using circle_moment_p p hp hr 0
  have hc := circle_continuous p hp hr
  have hi : IntervalIntegrable (fun t : ℝ => p (circleMap 0 r t)) volume
      0 (2 * Real.pi) := hc.intervalIntegrable _ _
  have hre := intervalIntegral.intervalIntegral_re hi
  simp only [RCLike.re_eq_complex_re] at hre
  calc
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi, weight p r t) =
      (∫ t : ℝ in (0 : ℝ)..2 * Real.pi, p (circleMap 0 r t)).re := by
        simpa only [weight] using hre
    _ = 2 * Real.pi * (p 0).re := by
      rw [hmean]
      simp [Complex.mul_re]

private theorem two_re (z : ℂ) : (2 : ℂ) * (z.re : ℂ) = z + conj z := by
  apply Complex.ext
  · simp
    ring
  · simp

/-- Every positive Fourier moment of the circle weight is its Taylor coefficient. -/
theorem weight_moment (p : ℂ → ℂ)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (k : ℕ) (hk : 1 ≤ k) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      (weight p r t : ℂ) * direction t ^ k) =
      (Real.pi : ℂ) * (r : ℂ)^k * coeff k p := by
  have hcP := circle_continuous p hp hr
  have hcDir : Continuous (fun t : ℝ => direction t ^ k) := by
    unfold direction
    fun_prop
  have hiP : IntervalIntegrable
      (fun t : ℝ => p (circleMap 0 r t) * direction t ^ k) volume
      0 (2 * Real.pi) := (hcP.mul hcDir).intervalIntegrable _ _
  have hiConj : IntervalIntegrable
      (fun t : ℝ => conj (p (circleMap 0 r t)) * direction t ^ k) volume
      0 (2 * Real.pi) :=
    ((Complex.continuous_conj.comp hcP).mul hcDir).intervalIntegrable _ _
  have hpoint (t : ℝ) :
      (2 : ℂ) * ((weight p r t : ℂ) * direction t ^ k) =
      p (circleMap 0 r t) * direction t ^ k +
        conj (p (circleMap 0 r t)) * direction t ^ k := by
    rw [← add_mul, ← two_re]
    simp only [weight]
    ring
  have he : (2 : ℂ) * (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      (weight p r t : ℂ) * direction t ^ k) =
      (2 * Real.pi : ℂ) * (r : ℂ)^k * coeff k p := by
    calc
      _ = ∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          (2 : ℂ) * ((weight p r t : ℂ) * direction t ^ k) := by
            rw [intervalIntegral.integral_const_mul]
      _ = ∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          p (circleMap 0 r t) * direction t ^ k +
          conj (p (circleMap 0 r t)) * direction t ^ k := by
            congr 1
            funext t
            exact hpoint t
      _ = (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          p (circleMap 0 r t) * direction t ^ k) +
          (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          conj (p (circleMap 0 r t)) * direction t ^ k) :=
            intervalIntegral.integral_add hiP hiConj
      _ = (2 * Real.pi : ℂ) * (r : ℂ)^k * coeff k p := by
        rw [circle_moment_p p hp hr k, circle_conj_zero p hp hr hk]
        ring
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  calc
    (2 : ℂ) * (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      (weight p r t : ℂ) * direction t ^ k) =
      (2 * Real.pi : ℂ) * (r : ℂ)^k * coeff k p := he
    _ = (2 : ℂ) * ((Real.pi : ℂ) * (r : ℂ)^k * coeff k p) := by ring

end Krzyz.Jet
