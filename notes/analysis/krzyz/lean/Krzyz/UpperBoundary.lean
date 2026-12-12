module

public import Krzyz.UpperLine
public import Krzyz.LineLimit

/-!
# Boundary integrals with a real simple-pole term at infinity

A real leading coefficient A allows subtraction of A / (z + I).
This regularizes the integrand at infinity without introducing a pole
in the closed upper half-plane. Its imaginary trace has integral -πA.
-/

open Set MeasureTheory Filter Topology Bornology Asymptotics Complex

@[expose] public section
noncomputable section
namespace Krzyz.Slit

variable {F : ℂ → ℂ} {f : ℝ → ℂ} {A : ℝ}

private lemma add_I_ne_zero {z : ℂ} (hz : 0 ≤ z.im) : z + I ≠ 0 := by
  intro he
  have hi := congrArg im he
  simp only [add_im, I_im, zero_im] at hi
  linarith

private lemma shift_decay
    (hdecay : (fun z => F z - A / z) =O[cobounded ℂ ⊓ 𝓟 upper]
      (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    (fun z => F z - A / (z + I)) =O[cobounded ℂ ⊓ 𝓟 upper]
      (fun z : ℂ => (‖z‖ ^ 2)⁻¹) := by
  have hterm : (fun z : ℂ => A / z - A / (z + I)) =O[cobounded ℂ ⊓ 𝓟 upper]
      (fun z : ℂ => (‖z‖ ^ 2)⁻¹) := by
    apply IsBigO.of_bound ‖(A : ℂ)‖
    rw [eventually_inf_principal]
    refine .of_forall fun z hz => ?_
    change 0 < z.im at hz
    have hn : z ≠ 0 := fun he => hz.ne' (congrArg im he)
    have hn' := add_I_ne_zero hz.le
    have hmon : ‖z‖ ≤ ‖z + I‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [Complex.sq_norm, normSq_apply, add_re, add_im, I_re, I_im, add_zero]
      linarith
    have he : (A : ℂ) / z - A / (z + I) = A * I / (z * (z + I)) := by
      field_simp
      ring
    rw [he, norm_div, norm_mul, norm_I, mul_one, norm_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (‖z‖ ^ 2)⁻¹), ← div_eq_mul_inv, sq]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hmon (norm_nonneg _))
  exact (hdecay.add hterm).congr_left fun z => by abel

/-- A bounded correction preserves a locally integrable power bound.
If the exponent is positive, weaken it to zero. -/
private lemma shift_bound {x a : ℝ} (A : ℝ)
    (ha : F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a)) :
    (fun z => F z - A / (z + I)) =O[𝓝[upper] (x : ℂ)]
      (fun z => ‖z - x‖ ^ min a 0) := by
  have hdist : ∀ᶠ z : ℂ in 𝓝[upper] (x : ℂ), 0 < ‖z - x‖ ∧ ‖z - x‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (x : ℂ) zero_lt_one)] with z hz hm
    rw [Metric.mem_ball, dist_eq_norm] at hm
    refine ⟨norm_pos_iff.mpr (sub_ne_zero.mpr ?_), hm.le⟩
    intro he
    change 0 < z.im at hz
    exact hz.ne' (congrArg im he)
  apply IsBigO.sub (ha.trans ?_)
  · apply IsBigO.of_bound ‖(A : ℂ)‖
    filter_upwards [hdist, self_mem_nhdsWithin] with z hd hz
    change 0 < z.im at hz
    have h1 : 1 ≤ ‖z + I‖ := by
      refine le_trans ?_ (abs_im_le_norm _)
      rw [add_im, I_im]
      exact (le_add_of_nonneg_left hz.le).trans (le_abs_self _)
    rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (div_le_self (norm_nonneg _) h1).trans
      (le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd.1 hd.2 (min_le_right _ _)))
  · apply IsBigO.of_bound 1
    filter_upwards [hdist] with z hd
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 (min_le_left _ _)

private lemma integral_shift
    (hi : Integrable (fun x : ℝ => f x - A / ((x : ℂ) + I)))
    (hz : (∫ x : ℝ, f x - A / ((x : ℂ) + I)) = 0) :
    Integrable (fun x => (f x).im) ∧ (∫ x, (f x).im) = -Real.pi * A := by
  let g (x : ℝ) := f x - A / ((x : ℂ) + I)
  have him : Integrable (fun x => (g x).im) := hi.im
  have he : (∫ x, (g x).im) = 0 := by
    have hv : (∫ x, (g x).im) = (∫ x, g x).im := integral_im hi
    exact hv.trans (congrArg im hz)
  have hadd : (fun x => (f x).im) = fun x => (g x).im + (-A) * (1 + x ^ 2)⁻¹ := by
    funext x
    simp [g, Complex.div_im, normSq_apply]
    ring
  rw [hadd]
  have hc := integrable_inv_one_add_sq.const_mul (-A)
  refine ⟨him.add hc, ?_⟩
  rw [integral_add him hc, he, integral_const_mul, integral_univ_inv_one_add_sq]
  ring


/-- Integrable singularities on a finite exceptional set are allowed.
Quadratic decay gives zero integral of the full complex boundary trace. -/
theorem boundary_integral_zero (ha : AnalyticOnNhd ℂ F upper) (S : Finset ℝ)
    (hlim : ∀ x : ℝ, x ∉ S → Tendsto F (𝓝[upper] (x : ℂ)) (𝓝 (f x)))
    (hex : ∀ x ∈ S, ∃ a : ℝ, -1 < a ∧ F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a))
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    Integrable f ∧ (∫ x, f x) = 0 := by
  obtain ⟨hi, ht⟩ := line_limit ha.continuousOn S hlim hex hdecay
  refine ⟨hi, tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact integral_upper_line ha hdecay hy

/-- A real A/z leading term at infinity contributes -πA to the imaginary
boundary integral. The real part need not be integrable. -/
theorem boundary_integral_im (ha : AnalyticOnNhd ℂ F upper) (S : Finset ℝ)
    (hlim : ∀ x : ℝ, x ∉ S → Tendsto F (𝓝[upper] (x : ℂ)) (𝓝 (f x)))
    (hex : ∀ x ∈ S, ∃ a : ℝ, -1 < a ∧ F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a))
    (hdecay : (fun z => F z - A / z) =O[cobounded ℂ ⊓ 𝓟 upper]
      (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    Integrable (fun x => (f x).im) ∧ (∫ x, (f x).im) = -Real.pi * A := by
  let H (z : ℂ) := F z - A / (z + I)
  have hH : AnalyticOnNhd ℂ H upper := by
    intro z hz
    change 0 < z.im at hz
    exact (ha z hz).sub (analyticAt_const.div (analyticAt_id.add analyticAt_const)
      (add_I_ne_zero hz.le))
  have hl (x : ℝ) (hx : x ∉ S) : Tendsto H (𝓝[upper] (x : ℂ))
      (𝓝 (f x - A / ((x : ℂ) + I))) :=
    (hlim x hx).sub (tendsto_const_nhds.div
      ((tendsto_id.mono_left nhdsWithin_le_nhds).add_const I) (add_I_ne_zero le_rfl))
  have hs (x : ℝ) (hx : x ∈ S) :
      ∃ a : ℝ, -1 < a ∧ H =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a) := by
    obtain ⟨a, ha', hb⟩ := hex x hx
    exact ⟨min a 0, lt_min ha' (by norm_num), shift_bound A hb⟩
  obtain ⟨hi, hz⟩ := boundary_integral_zero hH S hl hs (shift_decay hdecay)
  exact integral_shift hi hz

end Krzyz.Slit
