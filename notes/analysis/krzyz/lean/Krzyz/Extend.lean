module

public import Krzyz.Boundary
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Topology.ExtendFrom

/-!
# Extension to the real boundary of the upper half-plane

Pointwise upper limits of the function give a continuous trace. At any
one boundary point with a finite limit of the complex derivative, the
real Fréchet derivative extends within the closed half-plane by the
mean value inequality on a convex set. Its restriction differentiates
the trace, and it gives a linear bound on the error of the value limit.
-/

open Set Filter Topology Complex Asymptotics

@[expose] public section
noncomputable section
namespace Krzyz.Slit

/-- Use the given function on the upper half-plane and the prescribed
boundary trace on the real axis. Values below the axis are unused. -/
def extend (F : ℂ → ℂ) (F₀ : ℝ → ℂ) (z : ℂ) : ℂ :=
  if 0 < z.im then F z else F₀ z.re

lemma extend_of_mem (F : ℂ → ℂ) (F₀ : ℝ → ℂ) {z : ℂ} (hz : z ∈ upper) :
    extend F F₀ z = F z := ite_eq_left hz

@[simp] lemma extend_ofReal (F : ℂ → ℂ) (F₀ : ℝ → ℂ) (t : ℝ) :
    extend F F₀ t = F₀ t := by simp [extend]

variable {F : ℂ → ℂ} {F₀ : ℝ → ℂ}

private lemma mem_closure_upper (t : ℝ) : (t : ℂ) ∈ closure upper := by
  rw [upper, closure_setOfPred_lt_im]
  exact le_of_eq (Complex.ofReal_im t).symm

/-- The limits alone force continuity up to the real axis. -/
theorem continuousOn_extend (hc : ContinuousOn F upper)
    (hlim : ∀ t : ℝ, Tendsto F (𝓝[upper] (t : ℂ)) (𝓝 (F₀ t))) :
    ContinuousOn (extend F F₀) (closure upper) := by
  have ht (z : ℂ) (hz : z ∈ closure upper) :
      Tendsto F (𝓝[upper] z) (𝓝 (extend F F₀ z)) := by
    by_cases hu : z ∈ upper
    · rw [extend_of_mem F F₀ hu]
      exact hc z hu
    rw [upper, closure_setOfPred_lt_im] at hz
    have hi : z.im = 0 := le_antisymm (le_of_not_gt hu) hz
    have he : z = (z.re : ℂ) := Complex.ext rfl hi
    rw [he, extend_ofReal]
    exact hlim z.re
  apply (continuousOn_extendFrom (Subset.refl (closure upper))
    (fun z hz => ⟨_, ht z hz⟩)).congr
  exact fun z hz => (extendFrom_eq hz (ht z hz)).symm

theorem diffContOnCl_extend (ha : AnalyticOnNhd ℂ F upper)
    (hlim : ∀ t : ℝ, Tendsto F (𝓝[upper] (t : ℂ)) (𝓝 (F₀ t))) :
    DiffContOnCl ℂ (extend F F₀) upper :=
  ⟨ha.differentiableOn.congr (fun _ hz => extend_of_mem F F₀ hz),
    continuousOn_extend ha.continuousOn hlim⟩

theorem continuous_trace (ha : AnalyticOnNhd ℂ F upper)
    (hlim : ∀ t : ℝ, Tendsto F (𝓝[upper] (t : ℂ)) (𝓝 (F₀ t))) :
    Continuous F₀ := by
  have h := (continuousOn_extend ha.continuousOn hlim).comp_continuous
    continuous_ofReal mem_closure_upper
  simpa [Function.comp_def] using h

/-- A derivative limit is needed only at t, without an a priori
continuity hypothesis on either trace. -/
theorem hasFDerivWithinAt_extend (ha : AnalyticOnNhd ℂ F upper)
    (hlim : ∀ t : ℝ, Tendsto F (𝓝[upper] (t : ℂ)) (𝓝 (F₀ t)))
    (t : ℝ) {g : ℂ} (hd : Tendsto (deriv F) (𝓝[upper] (t : ℂ)) (𝓝 g)) :
    HasFDerivWithinAt (extend F F₀) (g • (1 : ℂ →L[ℝ] ℂ)) (closure upper) (t : ℂ) := by
  have he := diffContOnCl_extend ha hlim
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv he.differentiableOn.real_of_complex
    (convex_halfSpace_im_gt 0) upper_open (fun z hz => (he.continuousOn z hz).mono subset_closure)
  apply (hd.smul_const (1 : ℂ →L[ℝ] ℂ)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hg : extend F F₀ =ᶠ[𝓝 z] F :=
    eventuallyEq_of_mem (upper_open.mem_nhds hz) (fun _ hw => extend_of_mem F F₀ hw)
  have hh := (ha z hz).differentiableAt.hasDerivAt.congr_of_eventuallyEq hg
  exact hh.complexToReal_fderiv.fderiv.symm

/-- The derivative of the trace along the real line. -/
theorem hasDerivAt_trace (ha : AnalyticOnNhd ℂ F upper)
    (hlim : ∀ t : ℝ, Tendsto F (𝓝[upper] (t : ℂ)) (𝓝 (F₀ t)))
    (t : ℝ) {g : ℂ} (hd : Tendsto (deriv F) (𝓝[upper] (t : ℂ)) (𝓝 g)) :
    HasDerivAt F₀ g t := by
  have he := hasFDerivWithinAt_extend ha hlim t hd
  have ht := he.comp_hasDerivAt t (f := (ofRealCLM : ℝ → ℂ)) ofRealCLM.hasDerivAt
    (Eventually.of_forall mem_closure_upper)
  simpa [Function.comp_def] using ht

/-- A pointwise bound for approaches from the whole upper half-plane. -/
theorem isBigO_sub_trace (ha : AnalyticOnNhd ℂ F upper)
    (hlim : ∀ t : ℝ, Tendsto F (𝓝[upper] (t : ℂ)) (𝓝 (F₀ t)))
    (t : ℝ) {g : ℂ} (hd : Tendsto (deriv F) (𝓝[upper] (t : ℂ)) (𝓝 g)) :
    (fun z => F z - F₀ t) =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖) := by
  have he := (hasFDerivWithinAt_extend ha hlim t hd).mono subset_closure
  apply he.isBigO_sub.norm_right.congr' _ (EventuallyEq.refl _ _)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [extend_of_mem F F₀ hz, extend_ofReal]

end Krzyz.Slit
