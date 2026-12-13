module

public import Krzyz.AbelData
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Closed form and monotonicity of the positive Abel contribution

For the integral F giving the positive contribution in the contour estimate,
we integrate both partial fractions using continuous primitives with
nonnegative derivative in the open interval. To prove strict increase we
differentiate the resulting expression in b and compare the two integrals.
-/

open Set MeasureTheory Real

@[expose] public section

noncomputable section
namespace Krzyz.Abel

/-- Real inverse hyperbolic tangent, used on the open unit interval. -/
def atanh (x : ℝ) : ℝ := Real.log ((1 + x) / (1 - x)) / 2

variable {b c t : ℝ}

private def part (b c t : ℝ) := 1 / (2 * (t + c) * √(b - t))

private def A (b c t : ℝ) :=
  (log (√(b + c) + √(b - t)) - log (√(t + c))) / √(b + c)

private theorem hasDerivAt_neg_A (hc : 0 ≤ c) (ht : t ∈ Ioo π b) :
    HasDerivAt (fun x => -A b c x) (part b c t) t := by
  have ht' := lt_trans pi_pos ht.1
  have hbc : 0 < b + c := by linarith [ht.2]
  have htc : 0 < t + c := by linarith
  have hbt := sub_pos.mpr ht.2
  have hd : 0 < √(b + c) := sqrt_pos.mpr hbc
  have hu : 0 < √(t + c) := sqrt_pos.mpr htc
  have hs : 0 < √(b - t) := sqrt_pos.mpr hbt
  have hf := (((hasDerivAt_id' t).const_sub b).sqrt hbt.ne').const_add (√(b + c))
  have hg := ((hasDerivAt_id' t).add_const c).sqrt htc.ne'
  have hlog := (hf.log (add_pos hd hs).ne').sub (hg.log hu.ne')
  convert (hlog.div_const (√(b + c))).neg using 1
  · rfl
  unfold part
  field_simp
  rw [sq_sqrt htc.le]
  nlinarith [sq_sqrt hbc.le, sq_sqrt hbt.le]

private theorem part_integral (hb : π ≤ b) (hc : 0 ≤ c) :
    IntervalIntegrable (part b c) volume π b ∧
    (∫ t in π..b, part b c t) = A b c π := by
  have hbc : 0 < b + c := by linarith [pi_pos]
  have hf : ContinuousOn (fun t => -A b c t) (Icc π b) := by
    have h₁ : ContinuousOn (fun t => √(b + c) + √(b - t)) (Icc π b) :=
      continuousOn_const.add (continuousOn_const.sub continuousOn_id).sqrt
    have h₂ : ContinuousOn (fun t => √(t + c)) (Icc π b) :=
      (continuousOn_id.add continuousOn_const).sqrt
    refine (((h₁.log ?_).sub (h₂.log ?_)).div_const _).neg
    · intro t _
      exact (add_pos_of_pos_of_nonneg (sqrt_pos.mpr hbc) (sqrt_nonneg _)).ne'
    · intro t ht
      exact (sqrt_pos.mpr (show 0 < t + c by linarith [ht.1, pi_pos])).ne'
  have hd := fun t (ht : t ∈ Ioo π b) => hasDerivAt_neg_A hc ht
  have hi : IntervalIntegrable (part b c) volume π b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    apply intervalIntegral.integrableOn_deriv_of_nonneg hf hd
    intro t ht
    have ht' := lt_trans pi_pos ht.1
    unfold part
    positivity
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hf hd hi]
  simp [A]

private theorem parts (hb : π ≤ b) :
    EqOn (fun t => 2 / t * k b t)
      (fun t => (b + 4) * (part b 0 t - part b 4 t)) (uIcc π b) := by
  rw [uIcc_of_le hb]
  intro t ht
  have ht' := lt_of_lt_of_le pi_pos ht.1
  rcases ht.2.eq_or_lt with rfl | htb
  · simp [part, k]
  · have hs := sqrt_pos.mpr (sub_pos.mpr htb)
    simp only [part, k, add_zero]
    field_simp
    ring

/-- The square root singularity at the right endpoint is integrable. -/
theorem intervalIntegrable_F (hb : π ≤ b) :
    IntervalIntegrable (fun t => 2 / t * k b t) volume π b := by
  have h := ((part_integral hb (c := 0) le_rfl).1.sub
    (part_integral hb (c := 4) (by norm_num)).1).const_mul (b + 4)
  exact h.congr ((parts hb).symm.mono uIoc_subset_uIcc)

private theorem F_A (hb : π ≤ b) : F b = (b + 4) * (A b 0 π - A b 4 π) := by
  obtain ⟨hi, hi'⟩ := part_integral hb (c := 0) le_rfl
  obtain ⟨hj, hj'⟩ := part_integral hb (c := 4) (by norm_num)
  rw [F, intervalIntegral.integral_congr (parts hb), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hi hj, hi', hj']

private theorem A_atanh (hb : π ≤ b) (hc : 0 ≤ c) :
    A b c π = atanh (√((b - π) / (b + c))) / √(b + c) := by
  have hbc : 0 < b + c := by linarith [pi_pos]
  have hpc : 0 < π + c := by linarith [pi_pos]
  have hbp := sub_nonneg.mpr hb
  have hd := sqrt_pos.mpr hbc
  have hu := sqrt_pos.mpr hpc
  have hpos := add_pos_of_pos_of_nonneg hd (sqrt_nonneg (b - π))
  have hlt : √(b - π) < √(b + c) := sqrt_lt_sqrt hbp (by linarith)
  have hlt' : √(b - π) / √(b + c) < 1 := (div_lt_one hd).mpr hlt
  have hsq : (1 + √(b - π) / √(b + c)) / (1 - √(b - π) / √(b + c)) =
      ((√(b + c) + √(b - π)) / √(π + c)) ^ 2 := by
    have hn := sub_pos.mpr hlt'
    field_simp
    nlinarith [sq_sqrt hpc.le, sq_sqrt hbc.le, sq_sqrt hbp]
  unfold A atanh
  rw [sqrt_div hbp, hsq, log_pow, log_div hpos.ne' hu.ne']
  push_cast
  ring

/-- Closed form of the Abel contribution, used for the two numerical bounds. -/
theorem F_eq (hb : 2 * π ≤ b) :
    F b = (b + 4) * (atanh (√(1 - π / b)) / √b -
      atanh (√((b - π) / (b + 4))) / √(b + 4)) := by
  have hp : π ≤ b := by linarith [pi_pos]
  have hb' : 0 < b := lt_of_lt_of_le pi_pos hp
  rw [F_A hp, A_atanh hp (c := 0) le_rfl, A_atanh hp (c := 4) (by norm_num),
    add_zero, sub_div, div_self hb'.ne']

private theorem hasDerivAt_A (hb : π < b) (hc : 0 ≤ c) :
    HasDerivAt (fun y => A y c π) ((1 / √(b - π) - A b c π) / (2 * (b + c))) b := by
  have hbc : 0 < b + c := by linarith [pi_pos]
  have hbp := sub_pos.mpr hb
  have hd := sqrt_pos.mpr hbc
  have hs := sqrt_pos.mpr hbp
  have h₁ := ((hasDerivAt_id' b).add_const c).sqrt hbc.ne'
  have h₂ := ((hasDerivAt_id' b).sub_const π).sqrt hbp.ne'
  have hlog := ((h₁.add h₂).log (add_pos hd hs).ne').sub_const (log (√(π + c)))
  convert hlog.div h₁ hd.ne' using 1
  · rfl
  simp only [Pi.add_apply, A]
  field_simp
  rw [sq_sqrt hbc.le]
  ring

private theorem compare (hb : π < b) : (b + 4) * A b 4 π ≤ b * A b 0 π := by
  obtain ⟨hi, hi'⟩ := part_integral hb.le (c := 0) le_rfl
  obtain ⟨hj, hj'⟩ := part_integral hb.le (c := 4) (by norm_num)
  rw [← hi', ← hj', ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hb.le (hj.const_mul _) (hi.const_mul _)
  intro t ht
  have ht' := lt_of_lt_of_le pi_pos ht.1
  rcases ht.2.eq_or_lt with rfl | htb
  · simp [part]
  · have hs := sqrt_pos.mpr (sub_pos.mpr htb)
    simp only [part, add_zero]
    field_simp
    linarith

/-- A coarse logarithmic estimate suffices for the sign of the derivative. -/
private theorem A_bound (hb : π < b) : 4 * √(b - π) * A b 0 π < b + 4 := by
  have hb' := lt_trans pi_pos hb
  have hd := sqrt_pos.mpr hb'
  have hs := sqrt_pos.mpr (sub_pos.mpr hb)
  have hp := sqrt_pos.mpr pi_pos
  have hd' : √(b - π) < √b := sqrt_lt_sqrt (sub_nonneg.mpr hb.le) (by linarith [pi_pos])
  have hlog := log_le_sub_one_of_pos (div_pos (add_pos hd hs) hp)
  have hlog' : log ((√b + √(b - π)) / √π) < (b + 4) / 4 := by
    apply hlog.trans_lt
    have hp' : 3 / 2 < √π := (lt_sqrt (by norm_num)).mpr (by linarith [pi_gt_three])
    have h : 8 * √b < (b + 8) * √π := by
      have H := mul_lt_mul_of_pos_left hp' (show 0 < b + 8 by linarith)
      nlinarith [sq_nonneg (√b - 8 / 3), sq_sqrt hb'.le]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]
    linarith
  simp only [A, add_zero]
  rw [← log_div (add_pos hd hs).ne' hp.ne', ← mul_div_assoc, div_lt_iff₀ hd]
  calc
    _ < 4 * √(b - π) * ((b + 4) / 4) :=
      mul_lt_mul_of_pos_left hlog' (by positivity)
    _ = (b + 4) * √(b - π) := by ring
    _ < _ := mul_lt_mul_of_pos_left hd' (by positivity)

theorem deriv_F_pos (hb : π < b) : 0 < deriv F b := by
  have hb' := lt_trans pi_pos hb
  have hs := sqrt_pos.mpr (sub_pos.mpr hb)
  have h₀ := hasDerivAt_A hb (c := 0) le_rfl
  have h₄ := hasDerivAt_A hb (c := 4) (by norm_num)
  have hd := ((hasDerivAt_id' b).add_const 4).mul (h₀.sub h₄)
  have hd' := hd.congr_of_eventuallyEq (f₁ := F) (by
    filter_upwards [lt_mem_nhds hb] with y hy
    exact F_A hy.le)
  rw [hd'.deriv]
  calc
    0 < 2 * (b + 4 - 4 * √(b - π) * A b 0 π) / (b * (b + 4) * √(b - π)) +
        (b * A b 0 π - (b + 4) * A b 4 π) / (2 * (b + 4)) :=
      add_pos_of_pos_of_nonneg
        (div_pos (mul_pos (by norm_num) (sub_pos.mpr (A_bound hb))) (by positivity))
        (div_nonneg (sub_nonneg.mpr (compare hb)) (by positivity))
    _ = _ := by
      simp only [Pi.sub_apply, add_zero]
      field_simp
      ring

/-- Strict increase on the full range needed for the two endpoint bounds. -/
theorem strictMonoOn_F : StrictMonoOn F (Ici (2 * π)) := by
  have hpos : ∀ b ∈ Ici (2 * π), 0 < deriv F b := by
    intro b hb
    exact deriv_F_pos (lt_of_lt_of_le (show π < 2 * π by linarith [pi_pos]) hb)
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
  · intro b hb
    exact (differentiableAt_of_deriv_ne_zero (hpos b hb).ne').continuousAt.continuousWithinAt
  · exact fun b hb => hpos b (interior_subset hb)

end Krzyz.Abel
