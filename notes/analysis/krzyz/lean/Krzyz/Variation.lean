module

public import Krzyz.Statement
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# First variation of a Taylor coefficient

For analytic germs K, f at zero, differentiate a coefficient of exp(−tK) f
with respect to t. The induction differentiates first in z. It does not
interchange the derivative with an infinite sum or an improper integral.
-/

open Filter Topology
@[expose] public section
noncomputable section
namespace Krzyz

def vary (K f : ℂ → ℂ) (t z : ℂ) : ℂ := Complex.exp (-t * K z) * f z

variable {K f : ℂ → ℂ}

@[simp] lemma vary_zero (K f : ℂ → ℂ) : vary K f 0 = f := by
  ext z
  simp [vary]

lemma analytic_vary (hK : AnalyticAt ℂ K 0) (hf : AnalyticAt ℂ f 0) (t : ℂ) :
    AnalyticAt ℂ (vary K f t) 0 :=
  ((analyticAt_const.mul hK).cexp').mul hf

lemma derive_vary (n : ℕ) (hK : AnalyticAt ℂ K 0) (hf : AnalyticAt ℂ f 0) (t : ℂ) :
    iteratedDeriv (n+1) (vary K f t) 0 =
      iteratedDeriv n (vary K (deriv f) t) 0 -
        t * iteratedDeriv n (vary K (fun z => deriv K z * f z) t) 0 := by
  have hd : deriv (vary K f t) =ᶠ[𝓝 0] fun z =>
      vary K (deriv f) t z - t * vary K (fun w => deriv K w * f w) t z := by
    filter_upwards [hK.eventually_analyticAt, hf.eventually_analyticAt] with z hz hfz
    have h := ((hz.differentiableAt.hasDerivAt.const_mul (-t)).cexp).fun_mul
      hfz.differentiableAt.hasDerivAt
    unfold vary
    rw [h.deriv]
    ring
  have h1 := analytic_vary hK hf.deriv t
  have h2 := analytic_vary hK (hK.deriv.fun_mul hf) t
  rw [iteratedDeriv_succ', hd.iteratedDeriv_eq n, iteratedDeriv_fun_sub h1.contDiffAt
    ((analyticAt_const (v := t)).fun_mul h2).contDiffAt, iteratedDeriv_const_mul_field]

lemma vary_derivative (n : ℕ) (hK : AnalyticAt ℂ K 0) (hf : AnalyticAt ℂ f 0) :
    HasDerivAt (fun t => iteratedDeriv n (vary K f t) 0)
      (-iteratedDeriv n (fun z => K z * f z) 0) (0 : ℂ) := by
  induction n generalizing f with
  | zero =>
    simp only [iteratedDeriv_zero]
    have h := (((hasDerivAt_id' (0 : ℂ)).neg.mul_const (K 0)).cexp).mul_const (f 0)
    simpa [vary] using h
  | succ n ih =>
    have hd : deriv (fun z => K z * f z) =ᶠ[𝓝 0] fun z =>
        deriv K z * f z + K z * deriv f z := by
      filter_upwards [hK.eventually_analyticAt, hf.eventually_analyticAt] with z hz hfz
      exact (hz.differentiableAt.hasDerivAt.fun_mul hfz.differentiableAt.hasDerivAt).deriv
    have h := (ih hf.deriv).fun_sub
      ((hasDerivAt_id' (0 : ℂ)).fun_mul (ih (hK.deriv.fun_mul hf)))
    simp only [one_mul, zero_mul, add_zero, vary_zero] at h
    simp_rw [derive_vary n hK hf]
    rw [iteratedDeriv_succ', hd.iteratedDeriv_eq n,
      iteratedDeriv_fun_add (hK.deriv.fun_mul hf).contDiffAt (hK.fun_mul hf.deriv).contDiffAt]
    convert h using 1
    ring

theorem coeff_vary_derivative (n : ℕ) (hK : AnalyticAt ℂ K 0) (hf : AnalyticAt ℂ f 0) :
    HasDerivAt (fun t => coeff n (vary K f t))
      (-coeff n (fun z => K z * f z)) (0 : ℂ) := by
  simpa only [coeff, neg_div] using (vary_derivative n hK hf).div_const (n.factorial : ℂ)

end Krzyz
