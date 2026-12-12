module

public import Krzyz.Statement
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Krzyz.Trace

open Filter
open scoped Topology

/-- Restriction to the real axis followed by real part. -/
def realTrace (F : ℂ → ℂ) : ℝ → ℝ := fun t => (F (t : ℂ)).re

/-- Near a real point, the real derivative of the real trace is the real part
of the complex derivative. Analyticity supplies the neighborhood needed to
apply the pointwise complex-to-real derivative formula. -/
lemma trace_deriv_eventually (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 0) :
    deriv (realTrace F) =ᶠ[𝓝 (0 : ℝ)] realTrace (deriv F) := by
  have hcast : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 (0 : ℂ)) :=
    by
      have hc : Continuous (fun t : ℝ => (t : ℂ)) := by fun_prop
      exact hc.continuousAt.tendsto
  have hdiff := hcast.eventually hF.hasFPowerSeriesAt.eventually_differentiableAt
  filter_upwards [hdiff] with t ht
  have hd := ht.hasDerivAt.real_of_complex
  change deriv (fun x : ℝ => (F (x : ℂ)).re) t = (deriv F (t : ℂ)).re
  exact hd.deriv

/-- The second derivative of the real trace is the real part of the complex
second derivative. -/
lemma iteratedDeriv_two_realTrace (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 0) :
    iteratedDeriv 2 (realTrace F) 0 = (iteratedDeriv 2 F 0).re := by
  have hiter : iteratedDeriv 2 F 0 = deriv (deriv F) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hlhs : iteratedDeriv 2 (realTrace F) 0 =
      deriv (deriv (realTrace F)) 0 := by
    simp [iteratedDeriv_succ]
  calc
    iteratedDeriv 2 (realTrace F) 0 = deriv (deriv (realTrace F)) 0 := hlhs
    _ = deriv (realTrace (deriv F)) 0 :=
      (trace_deriv_eventually F hF).deriv_eq
    _ = (deriv (deriv F) 0).re := by
      have h := (trace_deriv_eventually (deriv F) hF.deriv).self_of_nhds
      simpa [realTrace] using h
    _ = (iteratedDeriv 2 F 0).re := (congrArg Complex.re hiter).symm

/-- Second derivative of the square of an affine function. -/
lemma iteratedDeriv_two_affine_sq (a b : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => (a + b * t) ^ 2) 0 = 2 * b ^ 2 := by
  let q : ℝ → ℝ := fun y => y ^ 2
  let p : ℝ → ℝ := fun t => a + b * t
  have hp1 : deriv p = fun _ => b := by
    funext t
    simp [p]
  have hp2 : iteratedDeriv 2 p 0 = 0 := by
    simp [iteratedDeriv_succ, hp1]
  have hq2 : iteratedDeriv 2 q (p 0) = 2 := by
    simp [q, iteratedDeriv_pow]
  have hq1 : deriv q (p 0) = 2 * p 0 := by
    simp [q]
  have hcomp := iteratedDeriv_scomp_two
    (hg := (by fun_prop : ContDiffAt ℝ 2 q (p 0)))
    (hf := (by fun_prop : ContDiffAt ℝ 2 p 0))
  simpa [q, p, Function.comp_def, hp1, hp2, hq1, hq2,
    mul_comm, mul_left_comm, mul_assoc] using hcomp

/-- The second derivative of the quadratic mass penalty. -/
lemma iteratedDeriv_two_penalty {N : ℕ} (n : ℕ) (δ : ℝ)
    (m u : Fin N → ℝ) :
    iteratedDeriv 2 (fun t : ℝ => δ * ∑ j : Fin N,
      (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0 =
      2 * δ * ∑ j : Fin N, (u j) ^ 2 := by
  let c : ℝ := 1 / (n : ℝ)
  have hsum : iteratedDeriv 2 (fun t : ℝ => ∑ j : Fin N,
      (m j + t * u j - c) ^ 2) 0 =
      ∑ j : Fin N, 2 * (u j) ^ 2 := by
    rw [iteratedDeriv_fun_sum]
    · apply Finset.sum_congr rfl
      intro j hj
      have hrewrite : (fun t : ℝ => (m j + t * u j - c) ^ 2) =
          (fun t : ℝ => ((m j - c) + u j * t) ^ 2) := by
        funext t
        congr 1
        ring
      rw [hrewrite]
      simpa using iteratedDeriv_two_affine_sq (m j - c) (u j)
    · intro j hj
      fun_prop
  have hsumC2 : ContDiffAt ℝ 2
      (fun t : ℝ => ∑ j : Fin N, (m j + t * u j - c) ^ 2) 0 := by
    fun_prop
  rw [show (fun t : ℝ => δ * ∑ j : Fin N,
      (m j + t * u j - 1 / (n : ℝ)) ^ 2) =
        (fun t : ℝ => δ * ∑ j : Fin N, (m j + t * u j - c) ^ 2) by
          funext t; simp [c]]
  rw [iteratedDeriv_const_mul δ hsumC2, hsum, ← Finset.mul_sum]
  ring

/-- The objective whose primary part is `-Re F` and whose secondary part is
the quadratic deviation of the masses. -/
def objective {N : ℕ} (F : ℂ → ℂ) (n : ℕ) (δ : ℝ)
    (m u : Fin N → ℝ) : ℝ → ℝ :=
  fun t => -(realTrace F t) + δ * ∑ j : Fin N,
    (m j + t * u j - 1 / (n : ℝ)) ^ 2

lemma objective_contDiffAt {N : ℕ} (F : ℂ → ℂ) (n : ℕ) (δ : ℝ)
    (m u : Fin N → ℝ) (hF : AnalyticAt ℂ F 0) :
    ContDiffAt ℝ 2 (objective F n δ m u) 0 := by
  have htrace : ContDiffAt ℝ 2 (realTrace F) 0 :=
    hF.contDiffAt.real_of_complex
  change ContDiffAt ℝ 2 (fun t : ℝ => -(realTrace F t) +
    δ * ∑ j : Fin N, (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0
  have hpen : ContDiffAt ℝ 2 (fun t : ℝ => δ * ∑ j : Fin N,
      (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0 := by fun_prop
  exact htrace.neg.add hpen

lemma objective_iteratedDeriv_two {N : ℕ} (F : ℂ → ℂ) (n : ℕ) (δ : ℝ)
    (m u : Fin N → ℝ) (hF : AnalyticAt ℂ F 0) :
    iteratedDeriv 2 (objective F n δ m u) 0 =
      -(iteratedDeriv 2 F 0).re + 2 * δ * ∑ j : Fin N, (u j) ^ 2 := by
  have htrace : ContDiffAt ℝ 2 (realTrace F) 0 :=
    hF.contDiffAt.real_of_complex
  have hpen : ContDiffAt ℝ 2 (fun t : ℝ => δ * ∑ j : Fin N,
      (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0 := by fun_prop
  have h := iteratedDeriv_add htrace.neg hpen
  calc
    iteratedDeriv 2 (objective F n δ m u) 0 =
        iteratedDeriv 2 ((fun t : ℝ => -(realTrace F t)) +
          (fun t : ℝ => δ * ∑ j : Fin N,
            (m j + t * u j - 1 / (n : ℝ)) ^ 2)) 0 := by
          rfl
    _ = iteratedDeriv 2 (fun t : ℝ => -(realTrace F t)) 0 +
          iteratedDeriv 2 (fun t : ℝ => δ * ∑ j : Fin N,
            (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0 := h
    _ = -(iteratedDeriv 2 F 0).re + 2 * δ * ∑ j : Fin N, (u j) ^ 2 := by
          rw [iteratedDeriv_fun_neg, iteratedDeriv_two_realTrace F hF,
            iteratedDeriv_two_penalty]

/-- At a local maximum of a twice continuously differentiable real function,
the second derivative is nonpositive. -/
lemma localMax_iteratedDeriv_two_nonpos {f : ℝ → ℝ}
    (hcont : ContDiffAt ℝ 2 f 0) (hmax : IsLocalMax f 0) :
    iteratedDeriv 2 f 0 ≤ 0 := by
  by_contra hnot
  have hpos : 0 < deriv (deriv f) 0 := by
    have hnot' : ¬ deriv (deriv f) 0 ≤ 0 := by
      simpa [iteratedDeriv_succ] using hnot
    exact lt_of_not_ge hnot'
  have hmin : IsLocalMin f 0 :=
    isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hcont.continuousAt
  have heq : f =ᶠ[𝓝 (0 : ℝ)] fun _ : ℝ => f 0 := by
    filter_upwards [hmax, hmin] with t htmax htmin
    exact le_antisymm htmax htmin
  have hzero : iteratedDeriv 2 f 0 = 0 := by
    simpa [iteratedDeriv_const] using heq.iteratedDeriv_eq 2
  have hiter : iteratedDeriv 2 f 0 = deriv (deriv f) 0 := by
    simp [iteratedDeriv_succ]
  rw [hiter] at hzero
  linarith

/-- Two trace objectives whose analytic second derivatives cancel cannot both
have local maxima when their perturbation directions have positive squared
mass. This is the generic real optimization obstruction used by the trace
argument. -/
theorem no_simultaneous_local_maxima {N : ℕ} {F G : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (hFG : iteratedDeriv 2 F 0 + iteratedDeriv 2 G 0 = 0)
    (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (m u v : Fin N → ℝ)
    (hmass : 0 < ∑ j : Fin N, ((u j) ^ 2 + (v j) ^ 2))
    (hmaxF : IsLocalMax (objective F n δ m u) 0)
    (hmaxG : IsLocalMax (objective G n δ m v) 0) : False := by
  have hcontF := objective_contDiffAt F n δ m u hF
  have hcontG := objective_contDiffAt G n δ m v hG
  have hsecondF := localMax_iteratedDeriv_two_nonpos hcontF hmaxF
  have hsecondG := localMax_iteratedDeriv_two_nonpos hcontG hmaxG
  have hFGre : (iteratedDeriv 2 F 0).re + (iteratedDeriv 2 G 0).re = 0 := by
    have h := congrArg Complex.re hFG
    simpa using h
  have hcancel : -(iteratedDeriv 2 F 0).re - (iteratedDeriv 2 G 0).re = 0 := by
    linarith
  have hmass' : 0 < (∑ j : Fin N, (u j) ^ 2) +
      ∑ j : Fin N, (v j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact hmass
  have hsum : iteratedDeriv 2 (objective F n δ m u) 0 +
      iteratedDeriv 2 (objective G n δ m v) 0 =
      2 * δ * ((∑ j : Fin N, (u j) ^ 2) +
        ∑ j : Fin N, (v j) ^ 2) := by
    rw [objective_iteratedDeriv_two F n δ m u hF,
      objective_iteratedDeriv_two G n δ m v hG]
    linarith
  have hpositive : 0 < iteratedDeriv 2 (objective F n δ m u) 0 +
      iteratedDeriv 2 (objective G n δ m v) 0 := by
    rw [hsum]
    positivity
  have hnonpos : iteratedDeriv 2 (objective F n δ m u) 0 +
      iteratedDeriv 2 (objective G n δ m v) 0 ≤ 0 :=
    add_nonpos hsecondF hsecondG
  exact (not_lt_of_ge hnonpos) hpositive

end Krzyz.Trace
end
