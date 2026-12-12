module

public import Krzyz.Statement
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A normalized logarithm on the disk

Integrate −f'/f with a prescribed real value at zero. The constant
f exp(p) is the output phase.
-/

@[expose] public section
noncomputable section
namespace Krzyz

theorem exists_log {f : ℂ → ℂ} (hf : Admissible f) :
    ∃ (ζ : ℂ) (p : ℂ → ℂ), ‖ζ‖ = 1 ∧
      DifferentiableOn ℂ p (Metric.ball 0 1) ∧ (p 0).im = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = ζ * Complex.exp (-p z) := by
  have hnz : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 :=
    fun z hz => norm_pos_iff.mp (hf.2 z hz).1
  have hd : DifferentiableOn ℂ (fun z => -deriv f z / f z) (Metric.ball 0 1) :=
    (hf.1.deriv Metric.isOpen_ball).neg.div hf.1 hnz
  obtain ⟨p, hp0, hp⟩ := hd.isExactOn_ball.with_val_at 0 (-(Real.log ‖f 0‖ : ℂ))
  let F (z : ℂ) := f z * Complex.exp (p z)
  have hF : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F 0 z := by
    intro z hz
    have h := (hf.1.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    convert h.fun_mul (hp z hz).cexp using 1
    field_simp [hnz z hz]
    ring
  have h0 : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
  have hu : ‖F 0‖ = 1 := by
    unfold F
    rw [norm_mul, Complex.norm_exp, hp0, Complex.neg_re, Complex.ofReal_re, Real.exp_neg,
      Real.exp_log (hf.2 _ h0).1, mul_inv_cancel₀ (hf.2 _ h0).1.ne']
  have he (z) (hz : z ∈ Metric.ball (0 : ℂ) 1) : f z = F 0 * Complex.exp (-p z) := by
    have hconst : F z = F 0 := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball _ _).isPreconnected
      (fun w hw => (hF w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hF w hw).deriv) hz h0
    rw [← hconst]
    simp [F, mul_assoc, ← Complex.exp_add]
  refine ⟨F 0, p, hu, fun z hz => (hp z hz).differentiableAt.differentiableWithinAt,
    by simp [hp0], ?_, he⟩
  intro z hz
  have lt := (hf.2 z hz).2
  rw [he z hz, norm_mul, hu, one_mul, Complex.norm_exp, Complex.neg_re,
    Real.exp_lt_one_iff] at lt
  exact neg_neg_iff_pos.mp lt

end Krzyz
