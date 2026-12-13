module

public import Krzyz.Second
public import Krzyz.Mixed
public import Krzyz.SumVariations
public import Krzyz.Feasible

/-!
# The trace identity for Taylor coefficients

We differentiate at the origin in the two complex variables. The
supporting phase for the objective is then fixed for both variations.
-/

open Set Filter Topology Complex
@[expose] public section
noncomputable section
namespace Krzyz.Trace

variable {n N : ℕ} {v : Fin N → ℂ} {m : Fin N → ℝ} {d e : Direction N}

/-- The second derivative in the parameter is analytic in the disk variable
near zero. It is twice the coefficient of the second power of the parameter. -/
lemma analytic_secondFn (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) :
    AnalyticAt ℂ (secondFn ξ v m d) 0 := by
  have hswap : AnalyticAt ℂ (fun q : ℂ × ℂ => (q.2, q.1)) (0, 0) :=
    analyticAt_snd.prod analyticAt_fst
  have h : AnalyticAt ℂ (Function.uncurry (fun z t => family ξ v m d t z))
      ((0, 0) : ℂ × ℂ) :=
    AnalyticAt.comp (g := Function.uncurry (family ξ v m d)) (f := fun q : ℂ × ℂ => (q.2, q.1)) (x := (0,0)) (analytic_family ξ v m d) hswap
  have hc := coeff_analyticAt_uncurry (n := 2) h
  have he : secondFn ξ v m d = fun z => (2 : ℂ) *
      coeff 2 (fun t => family ξ v m d t z) := by
    funext z
    unfold secondFn coeff
    norm_num
    ring
  rw [he]
  exact analyticAt_const.mul hc

theorem Pair.coeff_trace (h : Pair n v m d e) (ξ : ℂ) :
    iteratedDeriv 2 (fun t => coeff n (family ξ v m d t)) 0 +
    iteratedDeriv 2 (fun t => coeff n (family ξ v m e t)) 0 = 0 := by
  have hspin : (fun t => coeff n (family ξ v m (spin n N) t)) =
      fun _ => coeff n (atomFn ξ v m) := funext (spin_coeff ξ v m n)
  have hsum : coeff n (fun z => secondFn ξ v m d z + secondFn ξ v m e z) =
      coeff n (secondFn ξ v m (spin n N)) :=
    congrArg (fun a : ℂ => a / (n.factorial : ℂ)) ((h.sum_second ξ).iteratedDeriv_eq n)
  rw [iteratedDeriv_two_coeff_eq_coeff_iteratedDeriv_two (analytic_family ξ v m d),
    iteratedDeriv_two_coeff_eq_coeff_iteratedDeriv_two (analytic_family ξ v m e)]
  change coeff n (secondFn ξ v m d) + coeff n (secondFn ξ v m e) = 0
  rw [← coeff_add (analytic_secondFn ξ v m d) (analytic_secondFn ξ v m e), hsum]
  unfold secondFn
  rw [← iteratedDeriv_two_coeff_eq_coeff_iteratedDeriv_two (analytic_family ξ v m (spin n N)),
    hspin]
  simp [iteratedDeriv_const]

/-- With both paths available, one of the two second derivatives of
the perturbed functional must be positive. -/
theorem no_pair_at_max {L δ : ℝ} {p : Params N} (hδ : 0 < δ)
    (hp : IsMaxOn (perturbed n δ) (domain N L) p) (hv : ∀ j, ‖p.1 j‖ = 1)
    (hm : ∀ j, 0 < p.2 j) (hL : ∑ j, p.2 j < L)
    (h : Pair n p.1 p.2 d e) : False := by
  obtain ⟨ξ, -, hmax⟩ := path_max hp hv hm hL
  exact no_simultaneous_local_maxima
    (coeff_analyticAt_uncurry (n := n) (analytic_family ξ p.1 p.2 d))
    (coeff_analyticAt_uncurry (n := n) (analytic_family ξ p.1 p.2 e))
    (h.coeff_trace ξ) n δ hδ p.2 d.u e.u h.positive (hmax d) (hmax e)

end Krzyz.Trace
