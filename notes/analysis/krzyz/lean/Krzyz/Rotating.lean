module

public import Krzyz.TraceData

/-!
# The rotation used to compare second derivatives

The coefficient identity holds even for complex parameters, as a
statement about analytic germs in z.
-/

open Complex Filter Topology
@[expose] public section
noncomputable section
namespace Krzyz.Trace

variable {N : ℕ} {v : Fin N → ℂ} {m : Fin N → ℝ} {ξ : ℂ}

lemma analytic_atom (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) :
    AnalyticAt ℂ (atomFn ξ v m) 0 := by
  have h : AnalyticAt ℂ (fun z => ∑ j, (m j : ℂ) * herglotz (v j) z) 0 :=
    Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (herglotz_analyticAt _)
  exact analyticAt_const.mul h.neg.cexp'

lemma analytic_family (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) :
    AnalyticAt ℂ (Function.uncurry (family ξ v m d)) ((0,0) : ℂ × ℂ) := by
  let p : ℂ × ℂ := (0,0)
  have ht : AnalyticAt ℂ (fun w : ℂ × ℂ => w.1) p := analyticAt_fst
  have hb (b : ℝ) : AnalyticAt ℂ (fun w : ℂ × ℂ => exp (I * w.1 * b)) p :=
    ((analyticAt_const.mul ht).mul analyticAt_const).cexp'
  have hk (j : Fin N) : AnalyticAt ℂ
      (fun w : ℂ × ℂ => herglotz (v j * exp (I * w.1 * d.b j)) w.2) p := by
    have hprod : AnalyticAt ℂ (fun w : ℂ × ℂ => v j * exp (I * w.1 * d.b j) * w.2) p :=
      (analyticAt_const.mul (hb (d.b j))).mul analyticAt_snd
    exact (analyticAt_const.add hprod).div (analyticAt_const.sub hprod) (by simp [p])
  have hs : AnalyticAt ℂ (fun w : ℂ × ℂ => ∑ j, ((m j : ℂ) + w.1 * d.u j) *
      herglotz (v j * exp (I * w.1 * d.b j)) w.2) p :=
    Finset.analyticAt_fun_sum _ fun j _ =>
      (analyticAt_const.add (ht.mul analyticAt_const)).mul (hk j)
  exact (analyticAt_const.mul (hb d.c)).mul hs.neg.cexp'

private lemma scale_germ (n : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) :
    iteratedDeriv n (fun z => f (c * z)) 0 = c ^ n * iteratedDeriv n f 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h : deriv (fun z => f (c * z)) =ᶠ[𝓝 0] fun z => c * deriv f (c * z) := by
      have hc : Tendsto (fun z : ℂ => c * z) (𝓝 0) (𝓝 0) := by
        exact Continuous.tendsto' (by fun_prop) _ _ (mul_zero c)
      filter_upwards [hc.eventually hf.eventually_analyticAt] with z hz
      have hd := hz.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id' z).const_mul c)
      simpa only [Function.comp_def, mul_one, one_mul, mul_comm c] using hd.deriv
    rw [iteratedDeriv_succ', h.iteratedDeriv_eq n, iteratedDeriv_const_mul_field,
      ih hf.deriv, iteratedDeriv_succ', pow_succ]
    ring

theorem spin_coeff (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (n : ℕ) (t : ℂ) :
    coeff n (family ξ v m (spin n N) t) = coeff n (atomFn ξ v m) := by
  have he : family ξ v m (spin n N) t =
      fun z => exp (-((n : ℂ) * (I * t))) * atomFn ξ v m (exp (I * t) * z) := by
    funext z
    simp only [family, atomFn, spin, ofReal_zero, ofReal_one, ofReal_neg,
      ofReal_natCast, mul_zero, add_zero, mul_one, herglotz, mul_assoc]
    rw [show I * (t * -(n : ℂ)) = -((n : ℂ) * (I * t)) from by ring]
    ring
  rw [he, coeff_const_mul]
  unfold coeff
  rw [scale_germ n (analytic_atom ξ v m), ← Complex.exp_nat_mul, Complex.exp_neg]
  field_simp

end Krzyz.Trace
