module

public import Krzyz.Statement
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Changes of argument on the open disk
-/

@[expose] public section
noncomputable section
namespace Krzyz

lemma mul_mem_disk {c z : ℂ} (hc : ‖c‖ ≤ 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    c * z ∈ Metric.ball (0 : ℂ) 1 := by
  simp only [Metric.mem_ball, dist_zero_right, norm_mul] at hz ⊢
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hc) hz

/-- No regularity of f outside the open disk is needed. -/
lemma coeff_scale {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {c : ℂ} (hc : ‖c‖ ≤ 1) (n : ℕ) :
    coeff n (fun z => f (c * z)) = c ^ n * coeff n f := by
  have hmap : Set.MapsTo (c * ·) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1) :=
    fun _ hz => mul_mem_disk hc hz
  have hzero : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hu : UniqueDiffOn ℂ (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball.uniqueDiffOn
  have he := iteratedDerivWithin_comp_const_smul (n := n) hzero hu
    (hf.contDiffOn Metric.isOpen_ball) c hmap
  have hd : DifferentiableOn ℂ (fun z => f (c * z)) (Metric.ball 0 1) :=
    hf.comp (by fun_prop) hmap
  rw [mul_zero, iteratedDerivWithin_eq_iteratedDeriv hu
    (hd.analyticOnNhd Metric.isOpen_ball 0 hzero).contDiffAt hzero,
    iteratedDerivWithin_eq_iteratedDeriv hu
    (hf.analyticOnNhd Metric.isOpen_ball 0 hzero).contDiffAt hzero, smul_eq_mul] at he
  unfold coeff
  rw [he, mul_div_assoc]

lemma coeff_rotate {f : ℂ → ℂ} (hf : Admissible f) (ζ : ℂ)
    {c : ℂ} (hc : ‖c‖ = 1) (n : ℕ) :
    coeff n (fun z => ζ * f (c * z)) = ζ * (c ^ n * coeff n f) := by
  rw [← coeff_scale hf.1 hc.le]
  unfold coeff
  rw [iteratedDeriv_const_mul_field, mul_div_assoc]

lemma admissible_rotate {f : ℂ → ℂ} (hf : Admissible f)
    {ζ c : ℂ} (hζ : ‖ζ‖ = 1) (hc : ‖c‖ = 1) :
    Admissible (fun z => ζ * f (c * z)) := by
  have hm : Set.MapsTo (c * ·) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1) :=
    fun _ hz => mul_mem_disk hc.le hz
  refine ⟨(differentiableOn_const ζ).mul (hf.1.comp (by fun_prop) hm), fun z hz => ?_⟩
  rw [norm_mul, hζ, one_mul]
  exact hf.2 _ (hm hz)

end Krzyz
