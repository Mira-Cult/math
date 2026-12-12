module

public import Krzyz.Vertical

open Filter Topology Set Complex
open scoped ComplexConjugate
@[expose] public section
noncomputable section

namespace Krzyz.Height

/-- A strictly decreasing positive-height profile that is eventually above
one at the boundary and decays to zero has exactly one positive crossing. -/
theorem existsUnique_positive_level_one {R : ℝ → ℝ}
    (hcont : ∀ y, 0 < y → ContinuousAt R y)
    (hanti : StrictAntiOn R (Ioi 0))
    (hnear : ∀ᶠ y in 𝓝[>] (0 : ℝ), 1 < R y)
    (hinf : Tendsto R atTop (𝓝 0)) :
    ∃! y : ℝ, 0 < y ∧ R y = 1 := by
  obtain ⟨y₀, hy₀, hy₀pos⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hfar : ∀ᶠ y in atTop, R y < 1 := hinf.eventually_lt_const (by norm_num)
  obtain ⟨y₁, hy₁, hy₁pos⟩ := (hfar.and (eventually_gt_atTop y₀)).exists
  have hy₀pos' : 0 < y₀ := mem_Ioi.mp hy₀pos
  have hy₀₁ : y₀ < y₁ := hy₁pos
  have hcontOn : ContinuousOn R (Icc y₀ y₁) := by
    intro y hy
    exact (hcont y (lt_of_lt_of_le hy₀pos' hy.1)).continuousWithinAt
  have hval : 1 ∈ Icc (R y₁) (R y₀) := ⟨le_of_lt hy₁, le_of_lt hy₀⟩
  obtain ⟨y, hyIcc, hyval⟩ := (intermediate_value_Icc' hy₀₁.le hcontOn) hval
  have hypos : 0 < y := lt_of_lt_of_le hy₀pos' hyIcc.1
  refine ⟨y, ⟨hypos, hyval⟩, ?_⟩
  intro z hz
  rcases hz with ⟨hzpos, hzval⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstrict := hanti (mem_Ioi.mpr hzpos) (mem_Ioi.mpr hypos) hlt
    rw [hyval, hzval] at hstrict
    linarith
  · have hstrict := hanti (mem_Ioi.mpr hypos) (mem_Ioi.mpr hzpos) hgt
    rw [hzval, hyval] at hstrict
    linarith

/-- A finite boundary limit above one provides the eventual sign needed by
`existsUnique_positive_level_one`. -/
theorem existsUnique_positive_level_one_of_limit {R : ℝ → ℝ} {L : ℝ}
    (hcont : ∀ y, 0 < y → ContinuousAt R y)
    (hanti : StrictAntiOn R (Ioi 0))
    (hzero : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 L)) (hL : 1 < L)
    (hinf : Tendsto R atTop (𝓝 0)) :
    ∃! y : ℝ, 0 < y ∧ R y = 1 :=
  existsUnique_positive_level_one hcont hanti (hzero.eventually_const_lt hL) hinf

/-- A strictly decreasing profile lies strictly below its right boundary
limit at every positive argument. -/
theorem strictAnti_lt_of_nhdsGT_limit {R : ℝ → ℝ} {L y : ℝ}
    (hanti : StrictAntiOn R (Ioi 0))
    (hzero : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 L)) (hy : 0 < y) : R y < L := by
  let z := y / 2
  have hz : 0 < z := by dsimp [z]; positivity
  have hzy : z < y := by dsimp [z]; linarith
  have hzle : R z ≤ L := by
    by_contra hnle
    have hLz : L < R z := lt_of_not_ge hnle
    let m := (L + R z) / 2
    have hLm : L < m := by dsimp [m]; linarith
    have hmz : m < R z := by dsimp [m]; linarith
    have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), R t < m := hzero.eventually_lt_const hLm
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < z :=
      (eventually_lt_nhds hz).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ⟨hRt, htz⟩, htpos⟩ := (hnear.and hsmall).and self_mem_nhdsWithin |>.exists
    have hdec := hanti (mem_Ioi.mpr htpos) (mem_Ioi.mpr hz) htz
    linarith
  have hdec := hanti (mem_Ioi.mpr hz) (mem_Ioi.mpr hy) hzy
  exact lt_of_lt_of_le hdec hzle

/-- At a positive level-one crossing, strict decrease exactly determines the
signs on either side. -/
theorem strictAnti_level_one_signs {R : ℝ → ℝ} {w : ℝ}
    (hanti : StrictAntiOn R (Ioi 0)) (hw : 0 < w) (hroot : R w = 1) :
    ∀ y, 0 < y → (R y < 1 ↔ w < y) ∧ (1 < R y ↔ y < w) := by
  intro y hy
  constructor
  · constructor
    · intro hRy
      by_contra hnot
      have hyw : y ≤ w := le_of_not_gt hnot
      rcases lt_or_eq_of_le hyw with hlt | heq
      · have hdec := hanti (mem_Ioi.mpr hy) (mem_Ioi.mpr hw) hlt
        rw [hroot] at hdec
        linarith
      · rw [heq, hroot] at hRy
        linarith
    · intro hwy
      have hdec := hanti (mem_Ioi.mpr hw) (mem_Ioi.mpr hy) hwy
      rw [hroot] at hdec
      exact hdec
  · constructor
    · intro hRy
      by_contra hnot
      have hwy : w ≤ y := le_of_not_gt hnot
      rcases lt_or_eq_of_le hwy with hlt | heq
      · have hdec := hanti (mem_Ioi.mpr hw) (mem_Ioi.mpr hy) hlt
        rw [hroot] at hdec
        linarith
      · rw [← heq, hroot] at hRy
        linarith
    · intro hyw
      have hdec := hanti (mem_Ioi.mpr hy) (mem_Ioi.mpr hw) hyw
      rw [hroot] at hdec
      exact hdec

end Krzyz.Height

namespace Krzyz.Phase

variable {n N : ℕ} {f : ℂ → ℂ}

/-- The normalized imaginary part along a vertical line. -/
def verticalRatio (a : Atoms N f) (n : ℕ) (x y : ℝ) : ℝ :=
  (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y

private lemma cayley_re_graph (w : ℂ) :
    ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, div_re]
  simp only [one_re, one_im, sub_re, add_re, sub_im, add_im, normSq_apply]
  ring

private lemma term_re_real_axis {n : ℕ} {v : ℂ} (hv : ‖v‖ = 1) (x : ℝ) :
    (term n v (x : ℂ)).re = 0 := by
  rw [term, herglotz, cayley_re_graph]
  have hw : ‖v * lift n (x : ℂ)‖ = 1 := by
    rw [norm_mul, hv, lift_norm]
    simp
  rw [hw]
  norm_num

/-- The phase is real on the real axis, including its canonical values at
boundary poles. -/
theorem Y_im_real_axis_eq_zero {n N : ℕ} {f : ℂ → ℂ}
    (a : Atoms N f) (x : ℝ) : (Y a n (x : ℂ)).im = 0 := by
  rw [Y, I_mul_im, re_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Complex.mul_re]
  simp only [ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [term_re_real_axis (a.unit j) x]
  simp

private lemma q_im_eq_height_mul_ratio {n N : ℕ} {f : ℂ → ℂ}
    (a : Atoms N f) (x y : ℝ) (hy : 0 < y) :
    (Q a n ((x : ℂ) + (y : ℂ) * I)).im =
      y * (1 - verticalRatio a n x y) := by
  have hY : (Y a n ((x : ℂ) + (y : ℂ) * I)).im =
      y * ((Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) := by
    field_simp [ne_of_gt hy]
  rw [Q]
  simp only [sub_im, ofReal_im, add_im, mul_im, ofReal_re, I_re, I_im,
    zero_mul, mul_one]
  rw [hY]
  simp [verticalRatio]
  ring

private lemma slope_term_re_of_unit {r : ℂ} (hr : ‖r‖ = 1) (hreg : r ≠ 1) :
    (-2 * r / (1 - r) ^ 2).re = 1 / (1 - r.re) := by
  have hnorm : r.re ^ 2 + r.im ^ 2 = 1 := by
    have hs := Complex.normSq_eq_norm_sq r
    rw [hr] at hs
    have hs' : r.re * r.re + r.im * r.im = 1 := by simpa [Complex.normSq_apply] using hs
    nlinarith [hs']
  have hidentity : (1 - r) ^ 2 = -2 * r * (1 - r.re) := by
    apply Complex.ext
    · simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, one_re, one_im, ofReal_re, ofReal_im]
      nlinarith [hnorm]
    · simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, one_re, one_im, ofReal_re, ofReal_im]
      nlinarith [hnorm]
  have hc : 1 - r.re ≠ 0 := by
    intro hh
    have him : r.im = 0 := by nlinarith [hnorm]
    have hre : r.re = 1 := by linarith
    apply hreg
    apply Complex.ext <;> simp [hre, him]
  have hd : (1 - r) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hreg))
  have hval : -2 * r / (1 - r) ^ 2 = (1 / (1 - r.re) : ℂ) := by
    rw [hidentity]
    have hr0 : r ≠ 0 := by intro h; simp [h] at hr
    have hcC : (1 - (r.re : ℂ)) ≠ 0 := by exact_mod_cast hc
    field_simp [hr0, hcC]
  have hrhs : (1 / (1 - (r.re : ℂ)) : ℂ) = ((1 / (1 - r.re) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hRe := congrArg Complex.re hval
  rw [hrhs, Complex.ofReal_re] at hRe
  exact hRe

private lemma re_lt_one_of_unit_ne_one {r : ℂ} (hr : ‖r‖ = 1) (h : r ≠ 1) : r.re < 1 := by
  have habs := Complex.abs_re_le_norm r
  rw [hr] at habs
  have hre : r.re ≤ 1 := (abs_le.mp habs).2
  by_contra hnlt
  have hre' : r.re = 1 := le_antisymm hre (le_of_not_gt hnlt)
  have hnorm : r.re ^ 2 + r.im ^ 2 = 1 := by
    have hs := Complex.normSq_eq_norm_sq r
    rw [hr] at hs
    have hs' : r.re * r.re + r.im * r.im = 1 := by simpa [Complex.normSq_apply] using hs
    nlinarith [hs']
  have him : r.im = 0 := by rw [hre'] at hnorm; nlinarith [hnorm]
  apply h
  apply Complex.ext <;> simp [hre', him]

/-- The regular boundary quotient equals one plus the normalized real
derivative of the phase. -/
theorem vertical_boundary_ratio_eq_slope {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n)
    (a : Atoms N f) (x : ℝ) (hreg : RegularAt a n (x : ℂ)) :
    (∑ j : Fin N, a.mass j *
      (1 / ((n : ℝ) * (1 - (a.node j * lift n (x : ℂ)).re)))) =
      1 + (slope a n (lift n (x : ℂ))).re / n := by
  have hunit (j : Fin N) : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
    rw [norm_mul, a.unit, lift_norm]
    simp
  have hc (j : Fin N) : (a.node j * lift n (x : ℂ)).re < 1 :=
    re_lt_one_of_unit_ne_one (hunit j) (hreg j)
  have hslope : (slope a n (lift n (x : ℂ))).re =
      (∑ j : Fin N, a.mass j *
        (1 / (1 - (a.node j * lift n (x : ℂ)).re))) - n := by
    unfold slope
    rw [sub_re, re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rw [slope_term_re_of_unit (hunit j) (hreg j)]
  have hcomm (j : Fin N) :
      (a.node j * lift n (x : ℂ)).re = (lift n (x : ℂ) * a.node j).re := by
    rw [Complex.mul_re, Complex.mul_re]
    ring
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  calc
    _ = (∑ j : Fin N, a.mass j *
        (1 / (1 - (a.node j * lift n (x : ℂ)).re))) / n := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      have hden : 1 - (a.node j * lift n (x : ℂ)).re ≠ 0 :=
        ne_of_gt (by linarith [hc j])
      field_simp [hn0, hden]
    _ = 1 + (slope a n (lift n (x : ℂ))).re / n := by
      rw [hslope]
      simp_rw [hcomm]
      field_simp [hn0]
      ring

/-- At a regular boundary point, the limit is determined by `slope`. -/
theorem vertical_ratio_tendsto_boundary_of_regular {n N : ℕ} {f : ℂ → ℂ}
    (hn : 1 ≤ n) (a : Atoms N f) (x : ℝ) (hreg : RegularAt a n (x : ℂ)) :
    Tendsto (verticalRatio a n x) (𝓝[>] (0 : ℝ))
      (𝓝 (1 + (slope a n (lift n (x : ℂ))).re / n)) := by
  have hc (j : Fin N) : (a.node j * lift n (x : ℂ)).re < 1 := by
    have hunit : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
      rw [norm_mul, a.unit, lift_norm]
      simp
    exact re_lt_one_of_unit_ne_one hunit (hreg j)
  have h := vertical_ratio_tendsto_boundary hn a x hc
  rw [vertical_boundary_ratio_eq_slope hn a x hreg] at h
  change Tendsto (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y)
    (𝓝[>] (0 : ℝ)) _
  exact h

/-- A boundary pole makes the full atomic vertical quotient diverge. -/
theorem vertical_ratio_tendsto_atTop_of_pole {n N : ℕ} {f : ℂ → ℂ}
    (hn : 1 ≤ n) (a : Atoms N f) (x : ℝ)
    (hpole : ¬ RegularAt a n (x : ℂ)) :
    Tendsto (verticalRatio a n x) (𝓝[>] (0 : ℝ)) atTop := by
  obtain ⟨j, hj⟩ : ∃ j : Fin N, a.node j * lift n (x : ℂ) = 1 := by
    by_contra h
    apply hpole
    intro k
    exact fun hk => h ⟨k, hk⟩
  have hnorm (k : Fin N) : ‖a.node k * lift n (x : ℂ)‖ = 1 := by
    rw [norm_mul, a.unit, lift_norm]
    simp
  have hc_le (k : Fin N) : -1 ≤ (a.node k * lift n (x : ℂ)).re ∧
      (a.node k * lift n (x : ℂ)).re ≤ 1 := by
    have habs := Complex.abs_re_le_norm (a.node k * lift n (x : ℂ))
    rw [hnorm k] at habs
    exact abs_le.mp habs
  have hnReal : (0 : ℝ) < n := by positivity
  have hjmass : 0 < a.mass j := a.positive j
  have hterm : Tendsto (fun y : ℝ => a.mass j * Krzyz.Height.scaledKernel (n : ℝ) y 1)
      (𝓝[>] (0 : ℝ)) atTop :=
    Tendsto.const_mul_atTop hjmass (scaledKernel_tendsto_atTop_nhdsGT_zero hnReal)
  have hlower : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ),
      a.mass j * Krzyz.Height.scaledKernel (n : ℝ) y 1 ≤
        Krzyz.Height.weightedRatio Finset.univ a.mass
          (fun k => (a.node k * lift n (x : ℂ)).re) (n : ℝ) y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hypos : 0 < y := Set.mem_Ioi.mp hy
    have hcj : (a.node j * lift n (x : ℂ)).re = 1 := by rw [hj]; simp
    have hnonneg (k : Fin N) : 0 ≤ a.mass k *
        Krzyz.Height.scaledKernel (n : ℝ) y ((a.node k * lift n (x : ℂ)).re) := by
      rw [Krzyz.Height.scaledKernel_eq hnReal]
      have hb : 0 < y / n := div_pos hypos hnReal
      have hden : 0 < y * (Real.cosh (y / n) - (a.node k * lift n (x : ℂ)).re) :=
        mul_pos hypos (by linarith [(Real.one_lt_cosh).2 hb.ne', (hc_le k).2])
      exact mul_nonneg (a.positive k).le (div_nonneg (Real.sinh_nonneg_iff.mpr hb.le) hden.le)
    unfold Krzyz.Height.weightedRatio
    rw [← hcj]
    exact Finset.single_le_sum (fun k hk => hnonneg k) (Finset.mem_univ j)
  have hwt : Tendsto (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass
      (fun k => (a.node k * lift n (x : ℂ)).re) (n : ℝ) y) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) hlower hterm
  have heq : (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass
      (fun k => (a.node k * lift n (x : ℂ)).re) (n : ℝ) y) =ᶠ[𝓝[>] (0 : ℝ)]
      (verticalRatio a n x) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (vertical_ratio_eq_weighted hn a x y (Set.mem_Ioi.mp hy)).symm
  exact hwt.congr' heq

/-- A boundary ratio limit above one yields a unique positive intersection
with the horizontal line `Im Q = 0`. -/
theorem existsUnique_vertical_crossing (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x L : ℝ)
    (hzero : Tendsto (verticalRatio a n x) (𝓝[>] (0 : ℝ)) (𝓝 L)) (hL : 1 < L) :
    ∃! y : ℝ, 0 < y ∧ (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
  let c : Fin N → ℝ := fun j => (a.node j * lift n (x : ℂ)).re
  have hc : ∀ j : Fin N, c j ≤ 1 := by
    intro j
    have hnorm : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
      rw [norm_mul, a.unit, lift_norm]
      simp
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hnorm)).2
  have hcont : ∀ y, 0 < y → ContinuousAt (verticalRatio a n x) y := by
    intro y hy
    have hW := (Krzyz.Height.weightedRatio_hasDerivAt (s := Finset.univ)
      (weight := a.mass) (c := c) (n := (n : ℝ)) (y := y) (by positivity) hy
      (fun j hj => hc j)).continuousAt
    have heq : (fun t : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c (n : ℝ) t) =ᶠ[𝓝 y]
        (verticalRatio a n x) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      simpa [verticalRatio, c] using (vertical_ratio_eq_weighted hn a x t ht).symm
    exact hW.congr heq
  have hanti : StrictAntiOn (verticalRatio a n x) (Ioi 0) := by
    change StrictAntiOn (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) (Ioi 0)
    exact vertical_ratio_strictAntiOn hn hN a x
  have hinf : Tendsto (verticalRatio a n x) atTop (𝓝 0) := by
    change Tendsto (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) atTop (𝓝 0)
    exact vertical_ratio_tendsto_zero_atTop hn a x
  obtain ⟨y, ⟨hy, hratio⟩, hunique⟩ :=
    Krzyz.Height.existsUnique_positive_level_one_of_limit hcont hanti hzero hL hinf
  have hcross : (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
    have hratio' : (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y = 1 := by
      simpa [verticalRatio] using hratio
    have hY : (Y a n ((x : ℂ) + (y : ℂ) * I)).im = y := by
      simpa using (div_eq_iff (ne_of_gt hy)).mp hratio'
    simp [Q, hY]
  refine ⟨y, ⟨hy, hcross⟩, ?_⟩
  intro z hz
  have hz' : verticalRatio a n x z = 1 := by
    dsimp [verticalRatio]
    have hY : (Y a n ((x : ℂ) + (z : ℂ) * I)).im = z := by
      have hqim := hz.2
      change ((x : ℂ) + (z : ℂ) * I).im -
        (Y a n ((x : ℂ) + (z : ℂ) * I)).im = 0 at hqim
      simp at hqim
      linarith
    rw [hY]
    exact div_self (ne_of_gt hz.1)
  exact hunique z ⟨hz.1, hz'⟩

/-- A regular boundary point with positive real slope has a unique positive
vertical crossing. -/
theorem existsUnique_vertical_crossing_of_regular_slope_pos (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) (hreg : RegularAt a n (x : ℂ))
    (hslope : 0 < (slope a n (lift n (x : ℂ))).re) :
    ∃! y : ℝ, 0 < y ∧ (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
  have hzero := vertical_ratio_tendsto_boundary_of_regular hn a x hreg
  have hnReal : 0 < (n : ℝ) := by positivity
  have hL : 1 < 1 + (slope a n (lift n (x : ℂ))).re / n := by
    have := div_pos hslope hnReal
    linarith
  exact existsUnique_vertical_crossing hn hN a x _ hzero hL

/-- A vertical boundary pole also forces a unique positive crossing. -/
theorem existsUnique_vertical_crossing_of_pole (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) (hpole : ¬ RegularAt a n (x : ℂ)) :
    ∃! y : ℝ, 0 < y ∧ (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
  have htop := vertical_ratio_tendsto_atTop_of_pole hn a x hpole
  have hnear : ∀ᶠ y in 𝓝[>] (0 : ℝ), 1 < verticalRatio a n x y := by
    filter_upwards [htop.eventually_ge_atTop 2] with y hy
    linarith
  let c : Fin N → ℝ := fun j => (a.node j * lift n (x : ℂ)).re
  have hc : ∀ j : Fin N, c j ≤ 1 := by
    intro j
    have hnorm : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
      rw [norm_mul, a.unit, lift_norm]
      simp
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hnorm)).2
  have hcont : ∀ y, 0 < y → ContinuousAt (verticalRatio a n x) y := by
    intro y hy
    have hW := (Krzyz.Height.weightedRatio_hasDerivAt (s := Finset.univ)
      (weight := a.mass) (c := c) (n := (n : ℝ)) (y := y) (by positivity) hy
      (fun j hj => hc j)).continuousAt
    have heq : (fun t : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c (n : ℝ) t) =ᶠ[𝓝 y]
        (verticalRatio a n x) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      simpa [verticalRatio, c] using (vertical_ratio_eq_weighted hn a x t ht).symm
    exact hW.congr heq
  have hanti : StrictAntiOn (verticalRatio a n x) (Ioi 0) := by
    change StrictAntiOn (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) (Ioi 0)
    exact vertical_ratio_strictAntiOn hn hN a x
  obtain ⟨y, ⟨hy, hratio⟩, hunique⟩ :=
    Krzyz.Height.existsUnique_positive_level_one hcont hanti hnear
      (vertical_ratio_tendsto_zero_atTop hn a x)
  have hcross : (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
    have hratio' : (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y = 1 := by
      simpa [verticalRatio] using hratio
    have hY : (Y a n ((x : ℂ) + (y : ℂ) * I)).im = y := by
      simpa using (div_eq_iff (ne_of_gt hy)).mp hratio'
    simp [Q, hY]
  refine ⟨y, ⟨hy, hcross⟩, ?_⟩
  intro z hz
  have hz' : verticalRatio a n x z = 1 := by
    dsimp [verticalRatio]
    have hY : (Y a n ((x : ℂ) + (z : ℂ) * I)).im = z := by
      have hqim := hz.2
      change ((x : ℂ) + (z : ℂ) * I).im -
        (Y a n ((x : ℂ) + (z : ℂ) * I)).im = 0 at hqim
      simp at hqim
      linarith
    rw [hY]
    exact div_self (ne_of_gt hz.1)
  exact hunique z ⟨hz.1, hz'⟩

/-- The selected vertical height is the unique positive crossing when the
boundary is singular or its regular slope is positive, and is zero otherwise. -/
noncomputable def verticalHeight (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) : ℝ := by
  classical
  exact if hpole : ¬ RegularAt a n (x : ℂ) then
    Classical.choose (existsUnique_vertical_crossing_of_pole hn hN a x hpole).exists
  else if hslope : 0 < (slope a n (lift n (x : ℂ))).re then
    Classical.choose
      (existsUnique_vertical_crossing_of_regular_slope_pos hn hN a x (Classical.not_not.mp hpole) hslope).exists
  else 0

theorem verticalHeight_pos_iff (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    0 < verticalHeight hn hN a x ↔
      ¬ RegularAt a n (x : ℂ) ∨ 0 < (slope a n (lift n (x : ℂ))).re := by
  classical
  by_cases hpole : ¬ RegularAt a n (x : ℂ)
  · have hpos := (Classical.choose_spec
      (existsUnique_vertical_crossing_of_pole hn hN a x hpole).exists).1
    simp [verticalHeight, hpole, hpos]
  · by_cases hslope : 0 < (slope a n (lift n (x : ℂ))).re
    · have hreg : RegularAt a n (x : ℂ) := Classical.not_not.mp hpole
      have hpos := (Classical.choose_spec
        (existsUnique_vertical_crossing_of_regular_slope_pos hn hN a x hreg hslope).exists).1
      simp [verticalHeight, hpole, hslope, hpos]
    · simp [verticalHeight, hpole, hslope]

theorem verticalHeight_nonneg (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) : 0 ≤ verticalHeight hn hN a x := by
  classical
  by_cases hpole : ¬ RegularAt a n (x : ℂ)
  · exact le_of_lt ((verticalHeight_pos_iff hn hN a x).2 (Or.inl hpole))
  · by_cases hslope : 0 < (slope a n (lift n (x : ℂ))).re
    · exact le_of_lt ((verticalHeight_pos_iff hn hN a x).2 (Or.inr hslope))
    · simp [verticalHeight, hpole, hslope]

/-- The selected graph always lies on the real preimage of the phase. -/
theorem verticalHeight_crosses (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    (Q a n ((x : ℂ) + (verticalHeight hn hN a x : ℂ) * I)).im = 0 := by
  classical
  by_cases hpole : ¬ RegularAt a n (x : ℂ)
  · simpa [verticalHeight, hpole] using
      (Classical.choose_spec (existsUnique_vertical_crossing_of_pole hn hN a x hpole).exists).2
  · have hreg : RegularAt a n (x : ℂ) := Classical.not_not.mp hpole
    by_cases hslope : 0 < (slope a n (lift n (x : ℂ))).re
    · simpa [verticalHeight, hpole, hslope] using
        (Classical.choose_spec
          (existsUnique_vertical_crossing_of_regular_slope_pos hn hN a x hreg hslope).exists).2
    · have hw : verticalHeight hn hN a x = 0 := by simp [verticalHeight, hpole, hslope]
      rw [hw]
      simpa [Q] using Y_im_real_axis_eq_zero a x

/-- The sign of `Im Q` is determined exactly by whether the height is below
or above the queried point in the upper half-plane. -/
theorem verticalHeight_signs (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) {z : ℂ} (hz : 0 < z.im) :
    (0 < (Q a n z).im ↔ verticalHeight hn hN a z.re < z.im) ∧
    ((Q a n z).im < 0 ↔ z.im < verticalHeight hn hN a z.re) := by
  rw [← Complex.re_add_im z]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
    mul_zero, mul_one, add_zero, zero_add, sub_zero]
  by_cases hpos : 0 < verticalHeight hn hN a z.re
  · have hw := hpos
    have hcross := verticalHeight_crosses hn hN a z.re
    have hroot : verticalRatio a n z.re (verticalHeight hn hN a z.re) = 1 := by
      have hq := q_im_eq_height_mul_ratio (n := n) a z.re
        (verticalHeight hn hN a z.re) hw
      rw [hcross] at hq
      have hfac := (mul_eq_zero.mp hq.symm).resolve_left (ne_of_gt hw)
      linarith
    have hanti : StrictAntiOn (verticalRatio a n z.re) (Ioi 0) := by
      change StrictAntiOn (fun y : ℝ => (Y a n ((z.re : ℂ) + (y : ℂ) * I)).im / y) (Ioi 0)
      exact vertical_ratio_strictAntiOn hn hN a z.re
    have hside := Krzyz.Height.strictAnti_level_one_signs hanti hw hroot z.im hz
    rw [q_im_eq_height_mul_ratio (n := n) a z.re z.im hz]
    have hpositive : 0 < z.im * (1 - verticalRatio a n z.re z.im) ↔
        verticalRatio a n z.re z.im < 1 := by
      rw [mul_pos_iff_of_pos_left hz, sub_pos]
    have hnegative : z.im * (1 - verticalRatio a n z.re z.im) < 0 ↔
        1 < verticalRatio a n z.re z.im := by
      constructor
      · intro hneg
        have hfactor : 1 - verticalRatio a n z.re z.im < 0 := by
          by_contra hnot
          exact (not_lt_of_ge (mul_nonneg hz.le (le_of_not_gt hnot))) hneg
        linarith
      · intro hratio
        exact mul_neg_of_pos_of_neg hz (by linarith)
    exact ⟨hpositive.trans hside.1, hnegative.trans hside.2⟩
  · have hw : verticalHeight hn hN a z.re = 0 := by
      apply le_antisymm (le_of_not_gt hpos)
      exact verticalHeight_nonneg hn hN a z.re
    have hreg : RegularAt a n (z.re : ℂ) := by
      by_contra hpole
      have := (verticalHeight_pos_iff hn hN a z.re).2 (Or.inl hpole)
      exact hpos this
    have hslope : ¬ 0 < (slope a n (lift n (z.re : ℂ))).re := by
      intro hs
      have := (verticalHeight_pos_iff hn hN a z.re).2 (Or.inr hs)
      exact hpos this
    have hlim := vertical_ratio_tendsto_boundary_of_regular hn a z.re hreg
    have hlimle : 1 + (slope a n (lift n (z.re : ℂ))).re / n ≤ 1 := by
      have hnR : 0 < (n : ℝ) := by positivity
      have hs : (slope a n (lift n (z.re : ℂ))).re ≤ 0 := le_of_not_gt hslope
      have hd : (slope a n (lift n (z.re : ℂ))).re / n ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hs hnR.le
      linarith
    have hanti : StrictAntiOn (verticalRatio a n z.re) (Ioi 0) := by
      change StrictAntiOn (fun y : ℝ => (Y a n ((z.re : ℂ) + (y : ℂ) * I)).im / y) (Ioi 0)
      exact vertical_ratio_strictAntiOn hn hN a z.re
    have hratio : verticalRatio a n z.re z.im < 1 :=
      (Krzyz.Height.strictAnti_lt_of_nhdsGT_limit hanti hlim hz).trans_le hlimle
    rw [q_im_eq_height_mul_ratio a z.re z.im hz]
    have hqpos : 0 < z.im * (1 - verticalRatio a n z.re z.im) :=
      mul_pos hz (sub_pos.mpr hratio)
    constructor
    · constructor
      · intro _
        simpa [hw] using hz
      · intro _
        exact hqpos
    · constructor
      · intro hneg
        exact False.elim ((not_lt_of_ge hqpos.le) hneg)
      · intro hlt
        have hlt' : z.im < 0 := by simpa [hw] using hlt
        exact False.elim ((not_lt_of_ge hz.le) hlt')

/-- The zero set of the vertical phase depends continuously on the boundary
coordinate, including where its height vanishes. -/
theorem verticalHeight_continuousAt (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) : ContinuousAt (verticalHeight hn hN a) x := by
  apply Metric.continuousAt_iff'.2
  intro ε hε
  have hQcont (y : ℝ) (hy : 0 < y) :
      ContinuousAt (fun t : ℝ => (Q a n ((t : ℂ) + (y : ℂ) * I)).im) x := by
    let z : ℂ := (x : ℂ) + (y : ℂ) * I
    have hz : 0 < z.im := by dsimp [z]; simp [hy]
    have hreg := regular_nonreal a hn (ne_of_gt hz)
    have hcurve : ContinuousAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) x := by
      exact continuous_ofReal.continuousAt.add continuousAt_const
    have hq : ContinuousAt (Q a n) ((x : ℂ) + (y : ℂ) * I) :=
      (analytic_Q a hreg).continuousAt
    have hImQ : ContinuousAt (fun w : ℂ => (Q a n w).im)
        ((x : ℂ) + (y : ℂ) * I) :=
      Complex.continuous_im.continuousAt.comp hq
    have hfinal : ContinuousAt
        (fun t : ℝ => (fun w : ℂ => (Q a n w).im) ((t : ℂ) + (y : ℂ) * I)) x := by
      exact ContinuousAt.comp' (f := fun t : ℝ => (t : ℂ) + (y : ℂ) * I)
        (x := x) hImQ hcurve
    simpa only [Function.comp_def] using hfinal
  by_cases hw : 0 < verticalHeight hn hN a x
  · let δ := min (ε / 2) (verticalHeight hn hN a x / 2)
    let lo := verticalHeight hn hN a x - δ
    let hi := verticalHeight hn hN a x + ε / 2
    have hδpos : 0 < δ := by
      dsimp [δ]
      exact lt_min (by positivity) (by positivity)
    have hδeps : δ < ε := by
      have hδle : δ ≤ ε / 2 := min_le_left _ _
      dsimp [δ]
      linarith
    have hδheight : δ < verticalHeight hn hN a x := by
      have hδle : δ ≤ verticalHeight hn hN a x / 2 := min_le_right _ _
      dsimp [δ]
      linarith
    have hlo : 0 < lo := by dsimp [lo]; linarith
    have hlo_lt : lo < verticalHeight hn hN a x := by dsimp [lo]; linarith
    have hlo_eps : verticalHeight hn hN a x - ε < lo := by
      dsimp [lo]
      linarith
    have hhi : verticalHeight hn hN a x < hi := by dsimp [hi]; linarith
    have hhi_eps : hi < verticalHeight hn hN a x + ε := by dsimp [hi]; linarith
    have hhiPos : 0 < hi := by dsimp [hi]; linarith
    have hloIm : 0 < ((x : ℂ) + (lo : ℂ) * I).im := by simp [hlo]
    have hhiIm : 0 < ((x : ℂ) + (hi : ℂ) * I).im := by
      simpa using hhiPos
    have hnegBase : (Q a n ((x : ℂ) + (lo : ℂ) * I)).im < 0 := by
      have hparts : ((x : ℂ) + (lo : ℂ) * I).re = x ∧
          ((x : ℂ) + (lo : ℂ) * I).im = lo := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (x : ℂ) + (lo : ℂ) * I) hloIm).2
      have hlt : ((x : ℂ) + (lo : ℂ) * I).im <
          verticalHeight hn hN a ((x : ℂ) + (lo : ℂ) * I).re := by
        rw [hparts.2, hparts.1]
        exact hlo_lt
      exact hsign.mpr hlt
    have hposBase : 0 < (Q a n ((x : ℂ) + (hi : ℂ) * I)).im := by
      have hparts : ((x : ℂ) + (hi : ℂ) * I).re = x ∧
          ((x : ℂ) + (hi : ℂ) * I).im = hi := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (x : ℂ) + (hi : ℂ) * I) hhiIm).1
      have hlt : verticalHeight hn hN a ((x : ℂ) + (hi : ℂ) * I).re <
          ((x : ℂ) + (hi : ℂ) * I).im := by
        rw [hparts.1, hparts.2]
        exact hhi
      exact hsign.mpr hlt
    have hnegNear := (hQcont lo hlo).eventually (Iio_mem_nhds hnegBase)
    have hposNear := (hQcont hi (lt_trans hw hhi)).eventually (Ioi_mem_nhds hposBase)
    filter_upwards [hnegNear, hposNear] with t htlo hthi
    have hloT : 0 < ((t : ℂ) + (lo : ℂ) * I).im := by simp [hlo]
    have hhiT : 0 < ((t : ℂ) + (hi : ℂ) * I).im := hhiIm
    have hlow : lo < verticalHeight hn hN a t := by
      have hparts : ((t : ℂ) + (lo : ℂ) * I).re = t ∧
          ((t : ℂ) + (lo : ℂ) * I).im = lo := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (t : ℂ) + (lo : ℂ) * I) hloT).2.mp htlo
      rw [hparts.1, hparts.2] at hsign
      exact hsign
    have hhigh : verticalHeight hn hN a t < hi := by
      have hparts : ((t : ℂ) + (hi : ℂ) * I).re = t ∧
          ((t : ℂ) + (hi : ℂ) * I).im = hi := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (t : ℂ) + (hi : ℂ) * I)
        hhiT).1.mp hthi
      rw [hparts.1, hparts.2] at hsign
      exact hsign
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have hw0 : verticalHeight hn hN a x = 0 := by
      apply le_antisymm (le_of_not_gt hw)
      exact verticalHeight_nonneg hn hN a x
    let y := ε / 2
    have hy : 0 < y := by dsimp [y]; positivity
    have hposBase : 0 < (Q a n ((x : ℂ) + (y : ℂ) * I)).im := by
      have hxim : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
      have hparts : ((x : ℂ) + (y : ℂ) * I).re = x ∧
          ((x : ℂ) + (y : ℂ) * I).im = y := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (x : ℂ) + (y : ℂ) * I) hxim).1
      have hlt : verticalHeight hn hN a ((x : ℂ) + (y : ℂ) * I).re <
          ((x : ℂ) + (y : ℂ) * I).im := by
        rw [hparts.1, hparts.2, hw0]
        exact hy
      exact hsign.mpr hlt
    have hposNear := (hQcont y hy).eventually (Ioi_mem_nhds hposBase)
    filter_upwards [hposNear] with t ht
    have hyt : 0 < ((t : ℂ) + (y : ℂ) * I).im := by simp [hy]
    have hbound : verticalHeight hn hN a t < y := by
      have hparts : ((t : ℂ) + (y : ℂ) * I).re = t ∧
          ((t : ℂ) + (y : ℂ) * I).im = y := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (t : ℂ) + (y : ℂ) * I) hyt).1.mp ht
      rw [hparts.1, hparts.2] at hsign
      exact hsign
    rw [Real.dist_eq, abs_lt]
    constructor
    · rw [hw0]
      have hwt := verticalHeight_nonneg hn hN a t
      linarith
    · rw [hw0]
      dsimp [y] at hbound
      linarith

/-- Equal imaginary profiles on all positive heights have the same
nonnegative graph height. -/
theorem verticalHeight_eq_of_q_im_profile (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x₁ x₂ : ℝ)
    (hprofile : ∀ y : ℝ,
      (Q a n ((x₁ : ℂ) + (y : ℂ) * I)).im =
        (Q a n ((x₂ : ℂ) + (y : ℂ) * I)).im) :
    verticalHeight hn hN a x₁ = verticalHeight hn hN a x₂ := by
  let w₁ := verticalHeight hn hN a x₁
  let w₂ := verticalHeight hn hN a x₂
  have hnonneg₁ : 0 ≤ w₁ := verticalHeight_nonneg hn hN a x₁
  have hnonneg₂ : 0 ≤ w₂ := verticalHeight_nonneg hn hN a x₂
  have hcross₁ : (Q a n ((x₁ : ℂ) + (w₁ : ℂ) * I)).im = 0 := by
    exact verticalHeight_crosses hn hN a x₁
  have hcross₂ : (Q a n ((x₂ : ℂ) + (w₂ : ℂ) * I)).im = 0 := by
    exact verticalHeight_crosses hn hN a x₂
  by_cases h₁ : 0 < w₁
  · by_cases h₂ : 0 < w₂
    · rcases lt_trichotomy w₁ w₂ with hlt | heq | hgt
      · have hsign := verticalHeight_signs hn hN a
          (z := (x₁ : ℂ) + (w₂ : ℂ) * I) (by simpa using h₂)
        have hpos := hsign.1.mpr (by simpa [w₁] using hlt)
        have hprof := hprofile w₂
        rw [hcross₂] at hprof
        linarith
      · simpa [w₁, w₂] using heq
      · have hsign := verticalHeight_signs hn hN a
          (z := (x₁ : ℂ) + (w₂ : ℂ) * I) (by simpa using h₂)
        have hneg := hsign.2.mpr (by simpa [w₁] using hgt)
        have hprof := hprofile w₂
        rw [hcross₂] at hprof
        linarith
    · have hz₂ : w₂ = 0 := le_antisymm (le_of_not_gt h₂) hnonneg₂
      have hprofile₁ := hprofile w₁
      rw [hcross₁] at hprofile₁
      have hsign := verticalHeight_signs hn hN a
        (z := (x₂ : ℂ) + (w₁ : ℂ) * I) (by simpa using h₁)
      have hpos := hsign.1.mpr (by simpa [w₂, hz₂] using h₁)
      linarith
  · have hz₁ : w₁ = 0 := le_antisymm (le_of_not_gt h₁) hnonneg₁
    by_cases h₂ : 0 < w₂
    · have hprofile₂ := hprofile w₂
      rw [hcross₂] at hprofile₂
      have hsign := verticalHeight_signs hn hN a
        (z := (x₁ : ℂ) + (w₂ : ℂ) * I) (by simpa using h₂)
      have hpos := hsign.1.mpr (by simpa [w₁, hz₁] using h₂)
      linarith
    · have hz₂ : w₂ = 0 := le_antisymm (le_of_not_gt h₂) hnonneg₂
      simp [w₁, w₂, hz₁, hz₂]

/-- The selected height function is continuous on the whole real axis. -/
theorem verticalHeight_continuous (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) : Continuous (verticalHeight hn hN a) := by
  rw [continuous_iff_continuousAt]
  exact fun x => verticalHeight_continuousAt hn hN a x

/-- The graph point is regular, including at its zero-height boundary points. -/
theorem verticalHeight_regular (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    RegularAt a n ((x : ℂ) + (verticalHeight hn hN a x : ℂ) * I) := by
  have hw := verticalHeight_nonneg hn hN a x
  by_cases hpos : 0 < verticalHeight hn hN a x
  · apply regular_nonreal a hn
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, zero_mul,
      mul_one, add_zero]
    simpa using ne_of_gt hpos
  · have hw0 : verticalHeight hn hN a x = 0 := le_antisymm (le_of_not_gt hpos) hw
    have hreg : RegularAt a n (x : ℂ) := by
      by_contra hpole
      exact (not_lt_of_ge (le_of_not_gt hpos))
        ((verticalHeight_pos_iff hn hN a x).2 (Or.inl hpole))
    simpa [hw0] using hreg

/-- The selected graph is periodic with the phase period. -/
theorem verticalHeight_periodic (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    verticalHeight hn hN a (x + period n) = verticalHeight hn hN a x := by
  apply verticalHeight_eq_of_q_im_profile hn hN a (x + period n) x
  intro y
  have harg : ((x + period n : ℝ) : ℂ) + (y : ℂ) * I =
      ((x : ℂ) + (y : ℂ) * I) + (period n : ℂ) := by
    push_cast
    ring
  rw [harg, periodic a hn ((x : ℂ) + (y : ℂ) * I)]
  simp

end Krzyz.Phase

end
