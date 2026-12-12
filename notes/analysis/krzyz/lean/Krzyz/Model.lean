module

public import Krzyz.Statement
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Admissibility and sharpness of the entire rotation family

Factoring out the first-order divided difference of the analytic core
reduces the coefficient calculation to the derivatives of a monomial.
-/

@[expose] public section
noncomputable section
namespace Krzyz

private def core (w : ℂ) : ℂ := Complex.exp (-((1 - w) / (1 + w)))

private lemma core_analytic : AnalyticAt ℂ core 0 := by
  unfold core
  apply AnalyticAt.cexp'
  apply AnalyticAt.neg
  apply AnalyticAt.div
  · exact analyticAt_const.sub analyticAt_id
  · exact analyticAt_const.add analyticAt_id
  · norm_num

private lemma core_deriv : deriv core 0 = Complex.exp (-1) * 2 := by
  have hnum : HasDerivAt (fun w : ℂ => 1 - w) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ)
  have hden : HasDerivAt (fun w : ℂ => 1 + w) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_add (1 : ℂ)
  have hq : HasDerivAt (fun w : ℂ => (1 - w) / (1 + w)) (-2) 0 := by
    convert hnum.div hden (by norm_num) using 1
    norm_num
  have hexp : HasDerivAt (fun w : ℂ => -((1 - w) / (1 + w))) 2 0 := by
    convert hq.neg using 1
    norm_num
  have h := HasDerivAt.comp (x := (0 : ℂ))
    (hh₂ := by simpa using (Complex.hasDerivAt_exp (-1 : ℂ))) hexp
  unfold core
  exact h.deriv

lemma cayley_re_pos {w : ℂ} (hw : ‖w‖ < 1) :
    0 < ((1 - w) / (1 + w)).re := by
  have hden : 1 + w ≠ 0 := by
    intro hz
    have hw' : w = -1 := (add_eq_zero_iff_eq_neg.mp (by simpa [add_comm] using hz))
    rw [hw'] at hw
    simp at hw
  have hdenSq : Complex.normSq (1 + w) ≠ 0 :=
    (Complex.normSq_pos.mpr hden).ne'
  have hformula : ((1 - w) / (1 + w)).re =
      (1 - Complex.normSq w) / Complex.normSq (1 + w) := by
    rw [Complex.div_re]
    simp only [Complex.one_re, Complex.one_im, Complex.sub_re, Complex.add_re,
      Complex.sub_im, Complex.add_im, Complex.normSq_apply]
    field_simp
    ring
  rw [hformula]
  apply div_pos
  · have hsquare : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
    rw [hsquare]
    nlinarith [norm_nonneg w]
  · exact Complex.normSq_pos.mpr hden

private lemma pow_norm_lt_one {n : ℕ} (hn : 1 ≤ n) {ε z : ℂ}
    (hε : ‖ε‖ = 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖(ε * z) ^ n‖ < 1 := by
  rw [norm_pow]
  apply pow_lt_one₀
  · positivity
  · rw [norm_mul, hε]
    have hz' : dist z 0 < 1 := Metric.mem_ball.mp hz
    simpa [dist_zero_right] using hz'
  · omega

private lemma model_diff_at {n : ℕ} (hn : 1 ≤ n) {ζ ε z : ℂ}
    (hε : ‖ε‖ = 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (model n ζ ε) z := by
  have hp : DifferentiableAt ℂ (fun z : ℂ => (ε * z) ^ n) z := by fun_prop
  have hden : 1 + (ε * z) ^ n ≠ 0 := by
    intro h
    have hw : (ε * z) ^ n = -1 :=
      add_eq_zero_iff_eq_neg.mp (by simpa [add_comm] using h)
    have hnrm : ‖(ε * z) ^ n‖ = 1 := by rw [hw]; simp
    have hlt := pow_norm_lt_one hn hε hz
    linarith
  have he : DifferentiableAt ℂ (fun z : ℂ =>
      Complex.exp (-((1 - (ε * z) ^ n) / (1 + (ε * z) ^ n)))) z := by
    fun_prop
  change DifferentiableAt ℂ (fun z => ζ *
      Complex.exp (-((1 - (ε * z) ^ n) / (1 + (ε * z) ^ n)))) z
  exact (differentiableAt_const ζ).mul he

/-- Every rotation model is admissible on the unit disk. -/
theorem model_admissible {n : ℕ} (hn : 1 ≤ n) {ζ ε : ℂ}
    (hζ : ‖ζ‖ = 1) (hε : ‖ε‖ = 1) : Admissible (model n ζ ε) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    exact (model_diff_at hn hε hz).differentiableWithinAt
  · intro z hz
    let w : ℂ := (ε * z) ^ n
    have hw : ‖w‖ < 1 := pow_norm_lt_one hn hε hz
    have hq : 0 < ((1 - w) / (1 + w)).re := cayley_re_pos hw
    have hnorm : ‖model n ζ ε z‖ = Real.exp (-((1 - w) / (1 + w)).re) := by
      simp [model, w, Complex.norm_exp, hζ]
    rw [hnorm]
    exact ⟨Real.exp_pos _, (Real.exp_lt_one_iff).2 (by linarith)⟩

private lemma core_slope_formula {n : ℕ} (hn : 1 ≤ n) {ζ ε : ℂ} :
    coeff n (model n ζ ε) = ζ * ε ^ n * (Complex.exp (-1) * 2) := by
  let G : ℂ → ℂ := fun z => dslope core 0 ((ε * z) ^ n)
  have hcore : AnalyticAt ℂ core 0 := core_analytic
  rcases hcore with ⟨p, hp⟩
  have hGanalytic : AnalyticAt ℂ (dslope core 0) 0 :=
    hp.has_fpower_series_dslope_fslope.analyticAt
  have hG : ContDiffAt ℂ n G 0 := by
    have hpoly : ContDiffAt ℂ n (fun z : ℂ => (ε * z) ^ n) 0 := by fun_prop
    change ContDiffAt ℂ n ((dslope core 0) ∘ (fun z : ℂ => (ε * z) ^ n)) 0
    have hzero : (ε * (0 : ℂ)) ^ n = 0 := by
      simp [Nat.ne_of_gt (by omega : 0 < n)]
    have hg0 : ContDiffAt ℂ n (dslope core 0) ((ε * (0 : ℂ)) ^ n) := by
      rw [hzero]
      exact hGanalytic.contDiffAt
    exact ContDiffAt.comp 0 hg0 hpoly
  have hpow : ContDiffAt ℂ n (fun z : ℂ => (ε * z) ^ n) 0 := by fun_prop

  have hds : G 0 = Complex.exp (-1) * 2 := by
    change dslope core 0 ((ε * (0 : ℂ)) ^ n) = _
    rw [show (ε * (0 : ℂ)) ^ n = 0 by simp [Nat.ne_of_gt (by omega : 0 < n)],
      dslope_same, core_deriv]
  have hformula : iteratedDeriv n (fun z : ℂ =>
      core ((ε * z) ^ n)) 0 = ε ^ n * (n.factorial : ℂ) *
        (Complex.exp (-1) * 2) := by
    have hfac : ∀ z : ℂ, core ((ε * z) ^ n) = core 0 +
        (ε * z) ^ n * G z := by
      intro z
      change core ((ε * z) ^ n) = core 0 +
        (ε * z) ^ n * dslope core 0 ((ε * z) ^ n)
      calc
        core ((ε * z) ^ n) = core 0 +
            (core ((ε * z) ^ n) - core 0) := by ring
        _ = core 0 + (ε * z) ^ n * dslope core 0 ((ε * z) ^ n) := by
          congr 1
          simpa [smul_eq_mul] using
            (sub_smul_dslope core 0 ((ε * z) ^ n)).symm
    have hconst : 0 < n := by omega
    rw [show (fun z : ℂ => core ((ε * z) ^ n)) =
        (fun z => core 0 + (ε * z) ^ n * G z) by funext z; exact hfac z]
    rw [iteratedDeriv_const_add hconst]
    change iteratedDeriv n ((fun z : ℂ => (ε * z) ^ n) * G) 0 = _
    rw [iteratedDeriv_mul hpow hG]
    have hpolyDeriv : ∀ i : ℕ,
        iteratedDeriv i (fun z : ℂ => (ε * z) ^ n) 0 =
          ε ^ n * iteratedDeriv i (fun z : ℂ => z ^ n) 0 := by
      intro i
      rw [show (fun z : ℂ => (ε * z) ^ n) =
          (fun z => ε ^ n * z ^ n) by funext z; rw [mul_pow]]
      exact iteratedDeriv_const_mul_field (ε ^ n) (fun z : ℂ => z ^ n)
    simp only [hpolyDeriv, iteratedDeriv_fun_pow_zero]
    simp [hds]
  unfold coeff
  rw [show (model n ζ ε) = (fun z => ζ * core ((ε * z) ^ n)) by
    funext z; rfl]
  rw [iteratedDeriv_const_mul_field ζ (fun z => core ((ε * z) ^ n)), hformula]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]

/-- Exact coefficient of the degree-`n` rotation model. -/
theorem model_coeff_formula {n : ℕ} (hn : 1 ≤ n) {ζ ε : ℂ} :
    coeff n (model n ζ ε) = ζ * ε ^ n * (Complex.exp (-1) * 2) :=
  core_slope_formula hn

/-- The equality family has the conjectured coefficient magnitude in every positive degree. -/
theorem norm_coeff_of_rotation {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ}
    (hf : IsRotation n f) : ‖coeff n f‖ = 2 / Real.exp 1 := by
  rcases hf with ⟨ζ, ε, hζ, hε, hEq⟩
  have hderiv : iteratedDeriv n f 0 = iteratedDeriv n (model n ζ ε) 0 := by
    have hlocal := hEq.iteratedDeriv_of_isOpen Metric.isOpen_ball n
    exact hlocal (by simp : (0 : ℂ) ∈ Metric.ball 0 1)
  have hcoeff : coeff n f = coeff n (model n ζ ε) := by
    unfold coeff
    rw [hderiv]
  have hunit : ‖ε ^ n‖ = 1 := by rw [norm_pow, hε, one_pow]
  rw [hcoeff, model_coeff_formula hn]
  calc
    ‖ζ * ε ^ n * (Complex.exp (-1) * 2)‖ = Real.exp (-1) * 2 := by
      simp [hζ, hunit, Complex.norm_exp]
    _ = 2 / Real.exp 1 := by rw [Real.exp_neg]; ring

end Krzyz
