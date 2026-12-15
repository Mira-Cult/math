module

public import Krzyz.TraceData
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.Poisson

open Complex Metric Set Topology
@[expose] public section
noncomputable section
namespace Krzyz.Trace

variable {N : ℕ}

lemma herglotz_re_ge_third {v z : ℂ} (hv : ‖v‖ = 1) (hz : ‖z‖ = 1 / 2) :
    (1 / 3 : ℝ) ≤ (herglotz v z).re := by
  have hw : v * z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right, norm_mul, hv, hz] using
      (show (1 / 2 : ℝ) < 1 by norm_num)
  have h := le_re_herglotzRieszKernel
    (c := (0 : ℂ)) (R := (1 : ℝ)) (z := (1 : ℂ)) (w := v * z)
    (by simp) hw
  have h' : (1 - (1 / 2 : ℝ)) / (1 + 1 / 2) ≤ (herglotz v z).re := by
    simpa [herglotz, norm_mul, hv, hz] using h
  norm_num at h' ⊢
  exact h'

lemma atomFn_analyticOn (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hv : ∀ j, ‖v j‖ = 1) :
    AnalyticOnNhd ℂ (atomFn ξ v m) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hsum : AnalyticAt ℂ (fun w : ℂ => ∑ j, (m j : ℂ) * herglotz (v j) w) z := by
    apply Finset.analyticAt_fun_sum
    intro j _
    have hw : ‖v j * z‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right, norm_mul, hv j] using hz
    have hne : 1 - v j * z ≠ 0 := by
      intro he
      have he' : v j * z = 1 := (sub_eq_zero.mp he).symm
      have hnorm := congrArg norm he'
      rw [norm_one] at hnorm
      exact (ne_of_lt hw) hnorm
    exact analyticAt_const.mul
      ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hne)
  exact analyticAt_const.mul (hsum.neg.cexp')

lemma atomFn_norm_le (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hξ : ‖ξ‖ = 1) (hv : ∀ j, ‖v j‖ = 1) (hm : ∀ j, 0 ≤ m j)
    {z : ℂ} (hz : ‖z‖ = 1 / 2) :
    ‖atomFn ξ v m z‖ ≤ Real.exp (-(∑ j, m j) / 3) := by
  have hsum : (∑ j, m j) / 3 ≤ (∑ j, (m j : ℂ) * herglotz (v j) z).re := by
    rw [Complex.re_sum]
    calc
      (∑ j, m j) / 3 = ∑ j, m j / 3 := by rw [Finset.sum_div]
      _ ≤ ∑ j, ((m j : ℂ) * herglotz (v j) z).re := by
        apply Finset.sum_le_sum
        intro j _
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        simpa [div_eq_mul_inv] using
          (mul_le_mul_of_nonneg_left (herglotz_re_ge_third (hv j) hz) (hm j))
  rw [atomFn, norm_mul, hξ, one_mul, Complex.norm_exp, Complex.neg_re]
  simpa only [neg_div] using (Real.exp_le_exp.mpr (neg_le_neg hsum))

lemma atomFn_diffContOnCl (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hv : ∀ j, ‖v j‖ = 1) :
    DiffContOnCl ℂ (atomFn ξ v m) (Metric.ball (0 : ℂ) (1 / 2 : ℝ)) := by
  have hd : DifferentiableOn ℂ (atomFn ξ v m) (Metric.ball (0 : ℂ) 1) :=
    (atomFn_analyticOn v m hv).differentiableOn
  exact hd.diffContOnCl_ball (Metric.closedBall_subset_ball (by norm_num))

lemma atomFn_coeff_bound (n : ℕ) (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hξ : ‖ξ‖ = 1) (hv : ∀ j, ‖v j‖ = 1) (hm : ∀ j, 0 ≤ m j) :
    ‖coeff n (atomFn ξ v m)‖ ≤
      Real.exp (-(∑ j, m j) / 3) / (1 / 2 : ℝ) ^ n := by
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (show (0 : ℝ) < 1 / 2 by norm_num) (atomFn_diffContOnCl ξ v m hv)
    (fun z hz => atomFn_norm_le ξ v m hξ hv hm
      (by simpa [Metric.mem_sphere, dist_zero_right] using hz))
  unfold coeff
  rw [norm_div, Complex.norm_natCast]
  have hn : (0 : ℝ) < (n.factorial : ℕ) := by exact_mod_cast Nat.factorial_pos n
  apply (div_le_iff₀ hn).mpr
  calc
    ‖iteratedDeriv n (atomFn ξ v m) 0‖ ≤
      (n.factorial : ℕ) * Real.exp (-(∑ j, m j) / 3) / (1 / 2 : ℝ) ^ n := hbound
    _ = (Real.exp (-(∑ j, m j) / 3) / (1 / 2 : ℝ) ^ n) * n.factorial := by ring

theorem atomFn_mass_cutoff (n : ℕ) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (N : ℕ) (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ),
        ‖ξ‖ = 1 → (∀ j, ‖v j‖ = 1) → (∀ j, 0 ≤ m j) →
        L ≤ ∑ j, m j → ‖coeff n (atomFn ξ v m)‖ < 2 / Real.exp 1 := by
  have hden : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos _
  have htarget : 0 < (2 / Real.exp 1) * (1 / 2 : ℝ) ^ n := by positivity
  have ht : Filter.Tendsto (fun L : ℝ => Real.exp (-L / 3)) Filter.atTop (nhds 0) := by
    exact Real.tendsto_exp_atBot.comp
      (by simpa only [neg_mul, one_mul, id_eq] using
        (Filter.Tendsto.atBot_div_const (by norm_num : (0 : ℝ) < 3)
          (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0))))
  have hsmall : ∀ᶠ L : ℝ in Filter.atTop,
      Real.exp (-L / 3) < (2 / Real.exp 1) * (1 / 2 : ℝ) ^ n :=
    ht.eventually (gt_mem_nhds htarget)
  obtain ⟨L, hpos, hbound⟩ := (Filter.eventually_gt_atTop (0 : ℝ) |>.and hsmall).exists
  refine ⟨L, hpos, ?_⟩
  intro N ξ v m hξ hv hm hmass
  have hmono : Real.exp (-(∑ j, m j) / 3) ≤ Real.exp (-L / 3) :=
    Real.exp_le_exp.mpr (by linarith)
  have hquot : Real.exp (-L / 3) / (1 / 2 : ℝ) ^ n < 2 / Real.exp 1 := by
    exact (div_lt_iff₀ hden).mpr (by simpa [mul_comm] using hbound)
  exact lt_of_le_of_lt (atomFn_coeff_bound n ξ v m hξ hv hm)
    (lt_of_le_of_lt (div_le_div_of_nonneg_right hmono (le_of_lt hden)) hquot)

private abbrev AtomParams (N : ℕ) := ℂ × (Fin N → ℂ) × (Fin N → ℝ)

private def atomRadius (p : AtomParams N) : ℝ :=
  1 / (2 + 2 * ∑ j, ‖p.2.1 j‖)

private lemma atomRadius_pos (p : AtomParams N) : 0 < atomRadius p := by
  unfold atomRadius
  have hs : 0 ≤ ∑ j, ‖p.2.1 j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  positivity

private lemma atomRadius_node (p : AtomParams N) (j : Fin N) :
    ‖p.2.1 j‖ * (2 * atomRadius p) < 1 := by
  have hs : ‖p.2.1 j‖ ≤ ∑ k, ‖p.2.1 k‖ :=
    Finset.single_le_sum (fun k _ => norm_nonneg (p.2.1 k)) (Finset.mem_univ j)
  have hsum : 0 ≤ ∑ k, ‖p.2.1 k‖ := Finset.sum_nonneg (fun k _ => norm_nonneg _)
  unfold atomRadius
  have hd : 0 < 2 + 2 * ∑ k, ‖p.2.1 k‖ := by positivity
  rw [show ‖p.2.1 j‖ * (2 * (1 / (2 + 2 * ∑ k, ‖p.2.1 k‖))) =
    (2 * ‖p.2.1 j‖) / (2 + 2 * ∑ k, ‖p.2.1 k‖) by ring]
  apply (div_lt_iff₀ hd).2
  nlinarith

private lemma atomFn_analyticOn_ball (v : Fin N → ℂ) (m : Fin N → ℝ) (R : ℝ)
    (hv : ∀ j, ‖v j‖ * R < 1) :
    AnalyticOnNhd ℂ (atomFn ξ v m) (Metric.ball (0 : ℂ) R) := by
  intro z hz
  have hsum : AnalyticAt ℂ (fun w : ℂ => ∑ j, (m j : ℂ) * herglotz (v j) w) z := by
    apply Finset.analyticAt_fun_sum
    intro j _
    have hzr : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hw : ‖v j * z‖ < 1 := by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hzr) (norm_nonneg _)) (hv j)
    have hne : 1 - v j * z ≠ 0 := by
      intro he
      have he' : v j * z = 1 := (sub_eq_zero.mp he).symm
      have hnorm := congrArg norm he'
      rw [norm_one] at hnorm
      exact (ne_of_lt hw) hnorm
    exact analyticAt_const.mul
      ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hne)
  exact analyticAt_const.mul (hsum.neg.cexp')

private lemma atomFn_diffContOnCl_radius (p : AtomParams N) :
    DiffContOnCl ℂ (atomFn p.1 p.2.1 p.2.2)
      (Metric.ball (0 : ℂ) (atomRadius p)) := by
  have hR : 0 < atomRadius p := atomRadius_pos p
  have hd : DifferentiableOn ℂ (atomFn p.1 p.2.1 p.2.2)
      (Metric.ball (0 : ℂ) (2 * atomRadius p)) :=
    (atomFn_analyticOn_ball p.2.1 p.2.2 (2 * atomRadius p)
      (atomRadius_node p)).differentiableOn
  exact hd.diffContOnCl_ball (Metric.closedBall_subset_ball (by linarith))

private lemma continuous_atomRadius : Continuous (atomRadius (N := N)) := by
  unfold atomRadius
  have hs : Continuous (fun p : AtomParams N => ∑ j, ‖p.2.1 j‖) := by fun_prop
  apply continuous_const.div (by fun_prop)
  intro p
  have hsum : 0 ≤ ∑ j, ‖p.2.1 j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  positivity

private def atomCirclePoint (p : AtomParams N) (θ : ℝ) : ℂ :=
  circleMap 0 (atomRadius p) θ

private lemma continuous_atomCirclePoint :
    Continuous (fun x : AtomParams N × ℝ => atomCirclePoint x.1 x.2) := by
  unfold atomCirclePoint circleMap
  have hR : Continuous (fun x : AtomParams N × ℝ => atomRadius x.1) :=
    continuous_atomRadius.comp continuous_fst
  fun_prop

private lemma atomCirclePoint_ne_zero (p : AtomParams N) (θ : ℝ) :
    atomCirclePoint p θ ≠ 0 := by
  have hR := atomRadius_pos p
  unfold atomCirclePoint
  simpa [norm_circleMap_zero, abs_of_pos hR] using
    (show ‖circleMap (0 : ℂ) (atomRadius p) θ‖ ≠ 0 by
      simpa [norm_circleMap_zero, abs_of_pos hR] using ne_of_gt hR)

private lemma atomCirclePoint_node_ne (p : AtomParams N) (θ : ℝ) (j : Fin N) :
    1 - p.2.1 j * atomCirclePoint p θ ≠ 0 := by
  have hR := atomRadius_pos p
  have hw : ‖p.2.1 j * atomCirclePoint p θ‖ < 1 := by
    rw [norm_mul]
    simpa [atomCirclePoint, norm_circleMap_zero, abs_of_pos hR] using
      lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (show atomRadius p ≤ 2 * atomRadius p by linarith)
          (norm_nonneg _)) (atomRadius_node p j)
  intro he
  have he' : p.2.1 j * atomCirclePoint p θ = 1 := (sub_eq_zero.mp he).symm
  have hnorm := congrArg norm he'
  rw [norm_one] at hnorm
  exact (ne_of_lt hw) hnorm

private lemma continuous_atomFn_circle :
    Continuous (fun x : AtomParams N × ℝ =>
      atomFn x.1.1 x.1.2.1 x.1.2.2 (atomCirclePoint x.1 x.2)) := by
  unfold atomFn herglotz
  have hp : Continuous (fun x : AtomParams N × ℝ => atomCirclePoint x.1 x.2) :=
    continuous_atomCirclePoint
  have hs : Continuous (fun x : AtomParams N × ℝ =>
      ∑ j, (x.1.2.2 j : ℂ) *
        ((1 + x.1.2.1 j * atomCirclePoint x.1 x.2) /
          (1 - x.1.2.1 j * atomCirclePoint x.1 x.2))) := by
    apply continuous_finsetSum
    intro j _
    apply Continuous.mul (by fun_prop)
    apply Continuous.div (by fun_prop) (by fun_prop)
    exact fun x => atomCirclePoint_node_ne x.1 x.2 j
  exact (by fun_prop : Continuous (fun x : AtomParams N × ℝ => x.1.1)).mul
    (Complex.continuous_exp.comp hs.neg)

private def atomCauchyIntegrand (n : ℕ) (x : AtomParams N × ℝ) : ℂ :=
  (atomCirclePoint x.1 x.2 * I) *
    ((1 / atomCirclePoint x.1 x.2 ^ (n + 1)) *
      atomFn x.1.1 x.1.2.1 x.1.2.2 (atomCirclePoint x.1 x.2))

private lemma continuous_atomCauchyIntegrand (n : ℕ) :
    Continuous (atomCauchyIntegrand (N := N) n) := by
  unfold atomCauchyIntegrand
  have hp := continuous_atomCirclePoint (N := N)
  have hf := continuous_atomFn_circle (N := N)
  have hdiv : Continuous (fun x : AtomParams N × ℝ =>
      (1 : ℂ) / atomCirclePoint x.1 x.2 ^ (n + 1)) := by
    apply Continuous.div continuous_const (hp.pow _)
    intro x
    exact pow_ne_zero _ (atomCirclePoint_ne_zero x.1 x.2)
  exact (hp.mul continuous_const).mul (hdiv.mul hf)

private def atomCauchyIntegral (n : ℕ) (p : AtomParams N) : ℂ :=
  ∫ θ : ℝ in 0..2 * Real.pi, atomCauchyIntegrand n (p, θ)

private lemma continuous_atomCauchyIntegral (n : ℕ) :
    Continuous (atomCauchyIntegral (N := N) n) := by
  unfold atomCauchyIntegral
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p θ => atomCauchyIntegrand n (p, θ))
    (continuous_atomCauchyIntegrand n) 0 (2 * Real.pi)

private lemma atomCauchyIntegral_eq (n : ℕ) (p : AtomParams N) :
    atomCauchyIntegral n p =
      (2 * Real.pi * I) * coeff n (atomFn p.1 p.2.1 p.2.2) := by
  have hc := (atomFn_diffContOnCl_radius p).circleIntegral_one_div_sub_center_pow_smul
    (atomRadius_pos p) n
  have hi : (∮ z in C((0 : ℂ), atomRadius p),
      (1 / (z - 0) ^ (n + 1)) • atomFn p.1 p.2.1 p.2.2 z) =
      atomCauchyIntegral n p := by
    simp only [circleIntegral, atomCauchyIntegral, atomCauchyIntegrand,
      atomCirclePoint, deriv_circleMap, sub_zero, smul_eq_mul]
  rw [hi] at hc
  calc
    atomCauchyIntegral n p =
        (2 * Real.pi * I / n.factorial) * iteratedDeriv n
          (atomFn p.1 p.2.1 p.2.2) 0 := by simpa [smul_eq_mul] using hc
    _ = (2 * Real.pi * I) * coeff n (atomFn p.1 p.2.1 p.2.2) := by
      unfold coeff
      ring

theorem continuous_atomFn_coeff (N n : ℕ) :
    Continuous (fun p : ℂ × (Fin N → ℂ) × (Fin N → ℝ) =>
      coeff n (atomFn p.1 p.2.1 p.2.2)) := by
  have hc : Continuous (fun p : AtomParams N =>
      atomCauchyIntegral n p / (2 * Real.pi * I)) :=
    (continuous_atomCauchyIntegral n).div_const _
  convert hc using 1
  ext p
  rw [atomCauchyIntegral_eq]
  have hne : (2 * Real.pi * I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  field_simp

lemma herglotz_re_pos {v z : ℂ} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) :
    0 < (herglotz v z).re := by
  have hw : v * z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right, norm_mul, hv] using hz
  have h := le_re_herglotzRieszKernel
    (c := (0 : ℂ)) (R := (1 : ℝ)) (z := (1 : ℂ)) (w := v * z)
    (by simp) hw
  have h' : (1 - ‖z‖) / (1 + ‖z‖) ≤ (herglotz v z).re := by
    simpa [herglotz, norm_mul, hv] using h
  exact lt_of_lt_of_le (div_pos (by linarith) (by positivity)) h'

theorem atomFn_admissible (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hξ : ‖ξ‖ = 1) (hv : ∀ j, ‖v j‖ = 1) (hm : ∀ j, 0 ≤ m j)
    (hpos : ∃ j, 0 < m j) : Admissible (atomFn ξ v m) := by
  constructor
  · exact (atomFn_analyticOn v m hv).differentiableOn
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hs : 0 < (∑ j, (m j : ℂ) * herglotz (v j) z).re := by
    rw [Complex.re_sum]
    apply Finset.sum_pos'
    · intro j _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (hm j) (le_of_lt (herglotz_re_pos (hv j) hz'))
    · obtain ⟨j, hj⟩ := hpos
      refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos hj (herglotz_re_pos (hv j) hz')
  rw [atomFn, norm_mul, hξ, one_mul, Complex.norm_exp, Complex.neg_re]
  exact ⟨Real.exp_pos _, by simpa using (Real.exp_lt_exp.mpr (neg_lt_zero.mpr hs))⟩

end Krzyz.Trace
