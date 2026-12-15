module

public import Krzyz.Log
public import Krzyz.Model
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section

open Set Metric
open ComplexConjugate
open Filter
open scoped Topology

namespace Krzyz

/-- The first coefficient bound and its rigidity for a positive-real logarithm. -/
theorem first_of_log {f : ℂ → ℂ} {ζ : ℂ} {p : ℂ → ℂ}
    (hζ : ‖ζ‖ = 1)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (him : (p 0).im = 0)
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re)
    (he : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = ζ * Complex.exp (-p z)) :
    ‖coeff 1 f‖ ≤ 2 / Real.exp 1 ∧
      (‖coeff 1 f‖ = 2 / Real.exp 1 → IsRotation 1 f) := by
  let t : ℝ := (p 0).re
  have h0 : (0 : ℂ) ∈ Metric.ball 0 1 := by simp
  have ht : 0 < t := hpos 0 h0
  have hp0 : p 0 = (t : ℂ) := by
    apply Complex.ext
    · simp [t]
    · simp [him]
  let g : ℂ → ℂ := fun z => ((t : ℂ) - p z) / ((t : ℂ) + p z)
  have hden : ∀ z ∈ Metric.ball (0 : ℂ) 1, (t : ℂ) + p z ≠ 0 := by
    intro z hz hz0
    have hr := congrArg Complex.re hz0
    rw [Complex.add_re, Complex.ofReal_re] at hr
    simp only [Complex.zero_re] at hr
    have := hpos z hz
    linarith
  have hmaps : MapsTo g (Metric.ball 0 1) (Metric.closedBall 0 1) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : Complex.normSq ((t : ℂ) - p z) < Complex.normSq ((t : ℂ) + p z) := by
      rw [Complex.normSq_sub, Complex.normSq_add]
      have hre : (((t : ℂ) * conj (p z)).re) = t * (p z).re := by simp
      simp only [Complex.normSq_ofReal]
      rw [hre]
      nlinarith [ht, hpos z hz]
    have hnorm : ‖(t : ℂ) - p z‖ < ‖(t : ℂ) + p z‖ := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
      nlinarith [norm_nonneg ((t : ℂ) - p z), norm_nonneg ((t : ℂ) + p z)]
    have hnormden : 0 < ‖(t : ℂ) + p z‖ := norm_pos_iff.mpr (hden z hz)
    dsimp [g]
    rw [norm_div]
    exact le_of_lt ((div_lt_one hnormden).2 hnorm)
  have hdiff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    apply DifferentiableOn.div
    · exact (differentiableOn_const _).sub hp
    · exact (differentiableOn_const _).add hp
    · exact hden
  have hg0 : g 0 = 0 := by simp [g, hp0]
  have hschwarz := Complex.norm_deriv_le_one_of_mapsTo_ball hdiff (by simpa [hg0] using hmaps) (by norm_num)
  have hgp : ‖deriv g 0‖ ≤ 1 := by simpa [hg0] using hschwarz
  have hpAt : HasDerivAt p (deriv p 0) 0 :=
    (hp.differentiableAt (Metric.ball_mem_nhds 0 (by norm_num))).hasDerivAt
  have hnumAt : HasDerivAt (fun z : ℂ => (t : ℂ) - p z) (-deriv p 0) 0 :=
    hpAt.const_sub (t : ℂ)
  have hdenAt : HasDerivAt (fun z : ℂ => (t : ℂ) + p z) (deriv p 0) 0 :=
    hpAt.const_add (t : ℂ)
  have hden0 : (t : ℂ) + p 0 ≠ 0 := by
    rw [hp0]
    rw [← Complex.ofReal_add]
    exact_mod_cast (ne_of_gt (show 0 < t + t by linarith))
  have hga := hnumAt.div hdenAt hden0
  have hgder : deriv g 0 = -deriv p 0 / ((2 * t : ℝ) : ℂ) := by
    have hh := hga.deriv
    rw [hp0] at hh
    change deriv ((fun z : ℂ => (t : ℂ) - p z) / (fun z => (t : ℂ) + p z)) 0 = _
    rw [hh]
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp [htC]
    push_cast
    ring
  have hExpAt : HasDerivAt (fun z : ℂ => ζ * Complex.exp (-p z))
      (ζ * (Complex.exp (-p 0) * (-deriv p 0))) 0 := by
    have hneg := hpAt.neg
    exact (Complex.hasDerivAt_exp (-p 0)).comp 0 hneg |>.const_mul ζ
  have hevent : f =ᶠ[𝓝 0] (fun z : ℂ => ζ * Complex.exp (-p z)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 by norm_num)] with z hz
    exact he z hz
  have hfAt : HasDerivAt f (ζ * (Complex.exp (-p 0) * (-deriv p 0))) 0 :=
    hExpAt.congr_of_eventuallyEq hevent
  have hcoeff : coeff 1 f = ζ * (Complex.exp (-p 0) * (-deriv p 0)) := by
    simp [Krzyz.coeff, iteratedDeriv_one, hfAt.deriv]
  have hcoeffNorm : ‖coeff 1 f‖ = Real.exp (-t) * ‖deriv p 0‖ := by
    rw [hcoeff, hp0]
    simp [Complex.norm_exp, hζ]
  have hnormden : ‖((2 * t : ℝ) : ℂ)‖ = 2 * t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hpder : ‖deriv p 0‖ ≤ 2 * t := by
    rw [hgder, norm_div, norm_neg, hnormden] at hgp
    exact (div_le_one (by positivity)).1 hgp
  have htexp : t ≤ Real.exp (t - 1) := by
    have h := Real.add_one_le_exp (t - 1)
    linarith
  have hte : t * Real.exp (-t) ≤ Real.exp (-1) := by
    calc
      t * Real.exp (-t) ≤ Real.exp (t - 1) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right htexp (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
  have hstage : Real.exp (-t) * (2 * t) ≤ 2 / Real.exp 1 := by
    calc
      Real.exp (-t) * (2 * t) = 2 * (t * Real.exp (-t)) := by ring
      _ ≤ 2 * Real.exp (-1) := mul_le_mul_of_nonneg_left hte (by norm_num)
      _ = 2 / Real.exp 1 := by rw [Real.exp_neg]; ring
  have hbound : ‖coeff 1 f‖ ≤ 2 / Real.exp 1 := by
    rw [hcoeffNorm]
    calc
      Real.exp (-t) * ‖deriv p 0‖ ≤ Real.exp (-t) * (2 * t) :=
        mul_le_mul_of_nonneg_left hpder (le_of_lt (Real.exp_pos _))
      _ = 2 * (t * Real.exp (-t)) := by ring
      _ ≤ 2 * Real.exp (-1) := mul_le_mul_of_nonneg_left hte (by norm_num)
      _ = 2 / Real.exp 1 := by rw [Real.exp_neg]; ring
  refine ⟨hbound, ?_⟩
  intro heq
  have hpder_eq : ‖deriv p 0‖ = 2 * t := by
    by_contra hne
    have hlt : ‖deriv p 0‖ < 2 * t := lt_of_le_of_ne hpder hne
    have hstrict : ‖coeff 1 f‖ < 2 / Real.exp 1 := by
      calc
        ‖coeff 1 f‖ = Real.exp (-t) * ‖deriv p 0‖ := hcoeffNorm
        _ < Real.exp (-t) * (2 * t) := mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
        _ ≤ 2 / Real.exp 1 := hstage
    linarith
  have heq' : Real.exp (-t) * (2 * t) = 2 / Real.exp 1 := by
    rw [hcoeffNorm, hpder_eq] at heq
    exact heq
  have hte_eq : t * Real.exp (-t) = Real.exp (-1) := by
    have hmul : Real.exp (-t) * (2 * t) = 2 * Real.exp (-1) := by
      calc
        Real.exp (-t) * (2 * t) = 2 / Real.exp 1 := heq'
        _ = 2 * Real.exp (-1) := by rw [Real.exp_neg]; ring
    nlinarith [hmul]
  have ht_eq : t = 1 := by
    by_contra hne
    have hne' : t - 1 ≠ 0 := by intro h; apply hne; linarith
    have hstrict := Real.add_one_lt_exp hne'
    have hbase : t < Real.exp (t - 1) := by linarith
    have hstrict' : t * Real.exp (-t) < Real.exp (-1) := by
      calc
        t * Real.exp (-t) < Real.exp (t - 1) * Real.exp (-t) :=
          mul_lt_mul_of_pos_right hbase (Real.exp_pos _)
        _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
    have hge : Real.exp (-1) ≤ t * Real.exp (-t) := by rw [hte_eq]
    exact (not_lt_of_ge hge hstrict')
  have hpder_eq1 : ‖deriv p 0‖ = 2 := by simpa [ht_eq] using hpder_eq
  have hgder_eq : ‖deriv g 0‖ = 1 := by
    rw [hgder, norm_div, norm_neg]
    simp [ht_eq, hpder_eq1]
  let ε : ℂ := deriv g 0
  have hε : ‖ε‖ = 1 := by simpa [ε] using hgder_eq
  have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hdiff
    (by simpa [hg0] using hmaps) h0 (by simpa [dslope_same] using hgder_eq)
  have hgline : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = ε * z := by
    intro z hz
    have h := haff hz
    simpa [hg0, ε, dslope_same, mul_comm] using h
  have hdenε : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + ε * z ≠ 0 := by
    intro z hz hzero
    have hzN : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hprod : ‖ε * z‖ < 1 := by simpa [norm_mul, hε] using hzN
    have hzEq : ε * z = -1 := by linear_combination hzero
    have : ‖ε * z‖ = 1 := by rw [hzEq, norm_neg, norm_one]
    linarith
  have hform : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = (1 - ε * z) / (1 + ε * z) := by
    intro z hz
    have h := hgline z hz
    dsimp [g] at h
    rw [ht_eq] at h
    have hden1 : (1 : ℂ) + p z ≠ 0 := by simpa [ht_eq] using hden z hz
    have hcross : 1 - p z = ε * z * (1 + p z) := (div_eq_iff hden1).mp h
    have hcross' : 1 - ε * z = p z * (1 + ε * z) := by linear_combination hcross
    have hq : (1 - ε * z) / (1 + ε * z) = p z :=
      (div_eq_iff (hdenε z hz)).2 hcross'
    exact hq.symm
  refine ⟨ζ, ε, hζ, hε, ?_⟩
  intro z hz
  rw [he z hz, hform z hz]
  simp [Krzyz.model]

/-- The complete degree-one theorem. Neither a logarithm nor any external
Krzyż result is a hypothesis. -/
theorem first {f : ℂ → ℂ} (hf : Admissible f) :
    ‖coeff 1 f‖ ≤ 2 / Real.exp 1 ∧ (‖coeff 1 f‖ = 2 / Real.exp 1 ↔ IsRotation 1 f) := by
  obtain ⟨ζ, p, hζ, hp, him, hpos, he⟩ := exists_log hf
  obtain ⟨hub, hc⟩ := first_of_log hζ hp him hpos he
  exact ⟨hub, hc, norm_coeff_of_rotation le_rfl⟩

end Krzyz
