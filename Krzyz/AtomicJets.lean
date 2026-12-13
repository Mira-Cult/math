module

public import Krzyz.AnalyticJet
public import Krzyz.HullClosed
public import Krzyz.MomentFourier

/-!
# Exact finite representations

If the value at zero is positive real, the logarithm has no constant
phase. Take a finite representation of its moment vector and exponentiate.
No assumption of existence or atomicity of extremizers is involved.
-/

open Set Filter Topology Complex
open Krzyz.Trace
@[expose] public section
noncomputable section
namespace Krzyz.Jet

lemma normalized_log {f : ℂ → ℂ} (hf : Admissible f) (h0 : f 0 = (‖f 0‖ : ℂ)) :
    ∃ p : ℂ → ℂ, DifferentiableOn ℂ p (Metric.ball 0 1) ∧ (p 0).im = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re) ∧
      EqOn f (fun z => exp (-p z)) (Metric.ball 0 1) := by
  obtain ⟨ζ, p, hζ, hp, him, hpos, he⟩ := exists_log hf
  have hzero : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hreal : ((p 0).re : ℂ) = p 0 := by apply Complex.ext <;> simp [him]
  have hphase : ζ = 1 := by
    apply mul_right_cancel₀ (Complex.exp_ne_zero (-p 0))
    rw [one_mul, ← he _ hzero, h0, he _ hzero, norm_mul, hζ, one_mul, Complex.norm_exp,
      Complex.neg_re, Complex.ofReal_exp, Complex.ofReal_neg, hreal]
  refine ⟨p, hp, him, hpos, ?_⟩
  intro z hz
  simp only [he z hz, hphase, one_mul]

theorem atomic_jets : AtomicJets := by
  intro d f hf h0
  obtain ⟨p, hp, him, hpos, he⟩ := normalized_log hf h0
  have hzero : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have h := moments_mem_hull hp hpos (fun _ hr => weight_mean p hp hr)
    (fun _ hr => weight_moment p hp hr) d
  obtain ⟨k, hk, v, m, hv, hm, hs, hc⟩ := exists_atoms_of_mem_hull h him (hpos 0 hzero)
  refine ⟨k, hk, v, m, hv, hm, ?_⟩
  have ha := hp.analyticOnNhd Metric.isOpen_ball 0 hzero
  have hlocal : f =ᶠ[𝓝 (0 : ℂ)] fun z => exp (-p z) :=
    he.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hzero)
  intro j hj
  refine Eq.trans ?_ (match_exp_neg_atom ha him hs hc j hj)
  unfold Krzyz.coeff
  rw [hlocal.iteratedDeriv_eq j]

end Krzyz.Jet
