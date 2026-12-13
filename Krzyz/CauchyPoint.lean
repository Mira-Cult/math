module

public import Krzyz.UpperBoundary

/-!
# A real boundary point with an ordinary Cauchy integral

Subtract the real value q before dividing by z − t. A positive local
Hölder exponent makes the apparent pole integrable. The subtracted
constant is exactly the coefficient needed in the term at infinity.
-/

open Set MeasureTheory Filter Topology Bornology Asymptotics Complex

@[expose] public section
noncomputable section
namespace Krzyz.Slit

variable {F : ℂ → ℂ} {f : ℝ → ℂ} {t q : ℝ}

private lemma ne_real {z : ℂ} (hz : z ∈ upper) (x : ℝ) : z ≠ (x : ℂ) := by
  change 0 < z.im at hz
  exact fun e => hz.ne' (congrArg im e)

private lemma shifted_reciprocal (t : ℝ) :
    (fun z : ℂ => (z - t)⁻¹) =O[cobounded ℂ ⊓ 𝓟 upper] (fun z => ‖z‖⁻¹) := by
  apply IsBigO.of_bound 2
  rw [eventually_inf_principal]
  filter_upwards [eventually_cobounded_le_norm (2 * ‖(t : ℂ)‖)] with z hz
  intro hu
  have hn : z ≠ 0 := by simpa using ne_real hu 0
  have hs := sub_ne_zero.mpr (ne_real hu t)
  rw [norm_inv, Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖⁻¹),
    ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [norm_sub_norm_le z (t : ℂ)]

private lemma point_decay (t q : ℝ)
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z => ‖z‖⁻¹)) :
    (fun z => (F z - q) / (z - t) - ((-q : ℝ) : ℂ) / z)
      =O[cobounded ℂ ⊓ 𝓟 upper] (fun z => (‖z‖ ^ 2)⁻¹) := by
  have h := (hdecay.sub ((shifted_reciprocal 0).const_mul_left ((q : ℂ) * t))).mul
    (shifted_reciprocal t)
  apply h.congr'
  · rw [EventuallyEq, eventually_inf_principal]
    refine .of_forall fun z hz => ?_
    have hn : z ≠ 0 := by simpa using ne_real hz 0
    have hs := sub_ne_zero.mpr (ne_real hz t)
    rw [ofReal_zero, sub_zero, ofReal_neg]
    field_simp
    ring
  · exact .of_forall fun _ => by simp [sq, mul_inv_rev]

private lemma point_bound {a : ℝ}
    (hb : (fun z => F z - q) =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖ ^ a)) :
    (fun z => (F z - q) / (z - t)) =O[𝓝[upper] (t : ℂ)]
      (fun z => ‖z - t‖ ^ (a - 1)) := by
  have hinv : (fun z : ℂ => (z - t)⁻¹) =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖⁻¹) :=
    (isBigO_refl (fun z : ℂ => (z - t)⁻¹) _).norm_right.congr
      (fun _ => rfl) (fun _ => norm_inv _)
  apply (hb.mul hinv).congr'
  · exact .of_forall fun _ => (div_eq_mul_inv _ _).symm
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne_real hz t))
    rw [Real.rpow_sub_one hn, div_eq_mul_inv]

private lemma exception_bound {x a : ℝ} (q : ℝ) (hx : x ≠ t)
    (hb : F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a)) :
    (fun z => (F z - q) / (z - t)) =O[𝓝[upper] (x : ℂ)]
      (fun z => ‖z - x‖ ^ min a 0) := by
  have he : (fun z => F z - q) =O[𝓝[upper] (x : ℂ)]
      (fun z => ‖z - x‖ ^ min a 0) := by
    obtain ⟨C, hC, hc⟩ := hb.exists_nonneg
    apply IsBigO.of_bound (C + ‖(q : ℂ)‖)
    filter_upwards [hc.bound, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (x : ℂ) zero_lt_one)] with z he hz hr
    rw [Metric.mem_ball, dist_eq_norm] at hr
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_real hz x))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at he
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), add_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (he.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hp hr.le (min_le_left _ _)) hC))
      (le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hr.le (min_le_right _ _))))
  have hi : Tendsto (fun z : ℂ => (z - t)⁻¹) (𝓝[upper] (x : ℂ)) (𝓝 ((x : ℂ) - t)⁻¹) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const (t : ℂ)).inv₀
      (sub_ne_zero.mpr (ofReal_injective.ne hx))
  simpa only [div_eq_mul_inv, mul_one] using he.mul (hi.isBigO_one ℝ)

/-- If F tends to the real value q at t at a positive power rate, the
imaginary trace divided by x − t is absolutely integrable. The finite
exceptional set may include t, and values assigned there are irrelevant. -/
theorem boundary_cauchy_point (ha : AnalyticOnNhd ℂ F upper) (S : Finset ℝ)
    (hlim : ∀ x : ℝ, x ∉ S → x ≠ t → Tendsto F (𝓝[upper] (x : ℂ)) (𝓝 (f x)))
    (hex : ∀ x ∈ S, x ≠ t → ∃ a : ℝ, -1 < a ∧
      F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a))
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z => ‖z‖⁻¹))
    {α : ℝ} (hα : 0 < α)
    (hpt : (fun z => F z - q) =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖ ^ α)) :
    Integrable (fun x => (f x).im / (x - t)) ∧
      (∫ x, (f x).im / (x - t)) = Real.pi * q := by
  let H (z : ℂ) := (F z - q) / (z - t)
  let g (x : ℝ) := (f x - q) / ((x : ℂ) - t)
  have hH : AnalyticOnNhd ℂ H upper := by
    intro z hz
    exact ((ha z hz).sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr (ne_real hz t))
  have hl (x : ℝ) (hx : x ∉ insert t S) :
      Tendsto H (𝓝[upper] (x : ℂ)) (𝓝 (g x)) := by
    rw [Finset.mem_insert, not_or] at hx
    exact ((hlim x hx.2 hx.1).sub_const _).div
      ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const _)
      (sub_ne_zero.mpr (ofReal_injective.ne hx.1))
  have hs (x : ℝ) (hx : x ∈ insert t S) :
      ∃ a : ℝ, -1 < a ∧ H =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a) := by
    by_cases he : x = t
    · rw [he]
      exact ⟨α - 1, by linarith, point_bound hpt⟩
    obtain ⟨a, ha', hb⟩ := hex x ((Finset.mem_insert.mp hx).resolve_left he) he
    exact ⟨min a 0, lt_min ha' (by norm_num), exception_bound q he hb⟩
  have hv := boundary_integral_im (A := -q) hH (insert t S) hl hs (point_decay t q hdecay)
  simpa only [g, ← ofReal_sub, div_ofReal_im, sub_im, ofReal_im, sub_zero,
    neg_mul_neg] using hv

end Krzyz.Slit
