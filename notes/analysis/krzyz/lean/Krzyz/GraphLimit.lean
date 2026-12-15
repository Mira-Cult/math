module

public import Krzyz.Primary
public import Mathlib.Topology.Instances.Real.Lemmas

open Complex Filter Topology Set Metric
@[expose] public section
noncomputable section
namespace Krzyz.Phase

variable {N : ℕ} {f : ℂ → ℂ}

private def point (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

private lemma point_re (x y : ℝ) : (point x y).re = x := by simp [point]
private lemma point_im (x y : ℝ) : (point x y).im = y := by simp [point]
private lemma point_add_period (n : ℕ) (x y : ℝ) :
    point (x + period n) y = point x y + period n := by
  simp [point]
  ring

private lemma regular_epigraph (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (point x (w x)))
    (x y : ℝ) (hy : w x ≤ y) : RegularAt a n (point x y) := by
  by_cases hzero : y = 0
  · have he : w x = 0 := le_antisymm (hzero ▸ hy) (hw0 x)
    simpa [hzero, he] using hreg x
  · have hypos : 0 < y := lt_of_le_of_ne (le_trans (hw0 x) hy) (Ne.symm hzero)
    exact regular_nonreal a hn (by simpa [point_im] using hypos.ne')

private lemma period_pos (n : ℕ) (hn : 1 ≤ n) : 0 < period n := by
  unfold period
  positivity

private def lowSet (n : ℕ) (w : ℝ → ℝ) (H : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 (period n) ∧ p.2 ∈ Icc 0 H ∧ w p.1 ≤ p.2}

private lemma lowSet_compact (n : ℕ) (w : ℝ → ℝ) (H : ℝ) (hw : Continuous w) :
    IsCompact (lowSet n w H) := by
  have hr : IsCompact (Icc (0:ℝ) (period n) ×ˢ Icc (0:ℝ) H) :=
    isCompact_Icc.prod isCompact_Icc
  have hc : IsClosed {p : ℝ × ℝ | w p.1 ≤ p.2} :=
    isClosed_le (hw.comp continuous_fst) continuous_snd
  simpa [lowSet, Set.prod, Set.inter_def, Prod.le_def, and_assoc, and_left_comm, and_comm] using hr.inter_right hc

private lemma Y_continuousOn_lowSet (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (point x (w x))) (H : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => Y a n (point p.1 p.2)) (lowSet n w H) := by
  intro p hp
  have hy : w p.1 ≤ p.2 := hp.2.2
  have hr := regular_epigraph a n hn w hw0 hreg p.1 p.2 hy
  have hQ := (analytic_Q a hr).continuousAt
  have hY : ContinuousAt (Y a n) (point p.1 p.2) := by
    have h := continuousAt_id.sub hQ
    convert h using 1
    funext z
    simp [Q]
  have hpoint : ContinuousAt (fun p : ℝ × ℝ => point p.1 p.2) p := by
    unfold point
    fun_prop
  exact (hY.comp (f := fun p : ℝ × ℝ => point p.1 p.2) hpoint).continuousWithinAt

private lemma Y_low_bounded (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (point x (w x))) (H : ℝ) :
    ∃ C : ℝ, ∀ x y : ℝ, x ∈ Icc 0 (period n) → 0 ≤ y → y ≤ H →
      w x ≤ y → ‖Y a n (point x y)‖ ≤ C := by
  have hcompact := lowSet_compact n w H hw
  have hcont := Y_continuousOn_lowSet a n hn w hw0 hreg H
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (hcompact.image_of_continuousOn hcont).isBounded
  refine ⟨C, ?_⟩
  intro x y hx hy0 hyH hwy
  exact hC _ ⟨(x, y), ⟨hx, ⟨hy0, hyH⟩, hwy⟩, rfl⟩

private lemma reduce_x (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hwper : ∀ x, w (x + period n) = w x)
    (x y : ℝ) : ∃ u ∈ Icc 0 (period n), w u = w x ∧
      Y a n (point u y) = Y a n (point x y) := by
  let g : ℝ → ℝ × ℂ := fun t => (w t, lift n (point t y))
  have hp : Function.Periodic g (period n) := by
    intro t
    dsimp [g]
    rw [hwper t, point_add_period, lift_periodic hn]
  obtain ⟨u, hu, hg⟩ := hp.exists_mem_Ico₀ (period_pos n hn) x
  have hw : w x = w u := congrArg Prod.fst hg
  have hl : lift n (point x y) = lift n (point u y) := congrArg Prod.snd hg
  refine ⟨u, Ico_subset_Icc_self hu, hw.symm, ?_⟩
  change diskY a (lift n (point u y)) = diskY a (lift n (point x y))
  exact congrArg (diskY a) hl.symm

private lemma high_lift (n : ℕ) (hn : 1 ≤ n) (x y : ℝ)
    (hy : (n : ℝ) * Real.log 2 ≤ y) :
    lift n (point x y) ∈ closedBall (0 : ℂ) (1 / 2) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdiv : Real.log 2 ≤ y / (n : ℝ) := (le_div_iff₀ hnpos).mpr (by nlinarith)
  rw [mem_closedBall, dist_zero_right, lift_norm, point_im]
  calc
    Real.exp (-y / n) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by simpa [neg_div] using neg_le_neg hdiv)
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

private lemma Y_high_bounded (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, ∀ x y : ℝ, (n : ℝ) * Real.log 2 ≤ y →
      ‖Y a n (point x y)‖ ≤ C := by
  let K : Set ℂ := closedBall 0 (1 / 2)
  have hcont : ContinuousOn (diskY a) K := by
    intro z hz
    have hz' : z ∈ ball (0 : ℂ) 1 := by
      have hzle : ‖z‖ ≤ (1 / 2 : ℝ) := by simpa [K] using hz
      simp only [mem_ball, dist_zero_right]
      linarith
    exact (analytic_diskY a z hz').continuousAt.continuousWithinAt
  have hK : IsCompact K := isCompact_closedBall (0 : ℂ) (1 / 2)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    ((hK.image_of_continuousOn hcont).isBounded)
  refine ⟨C, ?_⟩
  intro x y hy
  change ‖diskY a (lift n (point x y))‖ ≤ C
  exact hC _ ⟨_, high_lift n hn x y hy, rfl⟩

theorem Y_epigraph_bounded (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hwper : ∀ x, w (x + period n) = w x)
    (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x : ℝ, RegularAt a n ((x : ℂ) + (w x : ℂ) * I)) :
    ∃ C : ℝ, ∀ z : ℂ, w z.re ≤ z.im → ‖Y a n z‖ ≤ C := by
  let H : ℝ := (n : ℝ) * Real.log 2
  obtain ⟨C₁, hC₁⟩ := Y_low_bounded a n hn w hw hw0 hreg H
  obtain ⟨C₂, hC₂⟩ := Y_high_bounded a n hn
  refine ⟨max C₁ C₂, ?_⟩
  intro z hz
  have hp : point z.re z.im = z := by
    apply Complex.ext <;> simp [point_re, point_im]
  by_cases hhigh : H ≤ z.im
  · calc
      ‖Y a n z‖ = ‖Y a n (point z.re z.im)‖ := by rw [hp]
      _ ≤ C₂ := hC₂ z.re z.im hhigh
      _ ≤ max C₁ C₂ := le_max_right _ _
  · obtain ⟨u, hu, hwu, hYu⟩ := reduce_x a n hn w hwper z.re z.im
    have hy0 : 0 ≤ z.im := le_trans (hw0 z.re) hz
    have hyH : z.im ≤ H := le_of_lt (lt_of_not_ge hhigh)
    have hwy : w u ≤ z.im := hwu ▸ hz
    calc
      ‖Y a n z‖ = ‖Y a n (point z.re z.im)‖ := by rw [hp]
      _ = ‖Y a n (point u z.im)‖ := congrArg norm hYu.symm
      _ ≤ C₁ := hC₁ u z.im hu hy0 hyH hwy
      _ ≤ max C₁ C₂ := le_max_left _ _

open Krzyz.Slit (upper)

theorem primary_displacement_bounded (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hwper : ∀ x, w (x + period n) = w x)
    (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x : ℝ, RegularAt a n ((x : ℂ) + (w x : ℂ) * I))
    (hsign : ∀ z : ℂ, 0 < z.im →
      (0 < (Q a n z).im ↔ w z.re < z.im))
    (X : ℂ → ℂ) (hX : IsPrimary a n X) :
    ∃ C : ℝ, ∀ q ∈ upper, ‖X q - q‖ ≤ C := by
  obtain ⟨C, hC⟩ := Y_epigraph_bounded a n hn w hw hwper hw0 hreg
  refine ⟨C, ?_⟩
  intro q hq
  obtain ⟨hxu, hQ, _⟩ := hX.2 q hq
  have hpos : 0 < (Q a n (X q)).im := by rw [hQ]; exact hq
  have hepi : w (X q).re ≤ (X q).im :=
    le_of_lt ((hsign (X q) hxu).mp hpos)
  have heq : X q - q = Y a n (X q) := by
    calc
      X q - q = X q - Q a n (X q) := by rw [hQ]
      _ = Y a n (X q) := by simp [Q]
  rw [heq]
  exact hC (X q) hepi

private lemma complex_point_re_im (z : ℂ) : point z.re z.im = z := by
  apply Complex.ext <;> simp [point_re, point_im]

private lemma Q_continuousOn_epigraph (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x : ℝ, RegularAt a n (point x (w x))) :
    ContinuousOn (Q a n) {z : ℂ | w z.re ≤ z.im} := by
  intro z hz
  have hr : RegularAt a n z := by
    have h := regular_epigraph a n hn w hw0 hreg z.re z.im hz
    simpa [complex_point_re_im] using h
  exact (analytic_Q a hr).continuousAt.continuousWithinAt

private lemma unique_epigraph_real_fiber (a : Atoms N f) (n : ℕ)
    (w : ℝ → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hgraph : ∀ x, (Q a n (point x (w x))).im = 0)
    (hsign : ∀ z : ℂ, 0 < z.im →
      (0 < (Q a n z).im ↔ w z.re < z.im))
    (hinj : Function.Injective (fun t : ℝ => (Q a n (point t (w t))).re))
    (x : ℝ) (z : ℂ) (hepi : w z.re ≤ z.im)
    (hQ : Q a n z = Q a n (point x (w x))) : z = point x (w x) := by
  have hz0 : 0 ≤ z.im := le_trans (hw0 z.re) hepi
  have hgr : z.im = w z.re := by
    by_cases hzero : z.im = 0
    · have : w z.re = 0 := le_antisymm (hzero ▸ hepi) (hw0 z.re)
      exact hzero.trans this.symm
    · have hzpos : 0 < z.im := lt_of_le_of_ne hz0 (Ne.symm hzero)
      have hnot : ¬ w z.re < z.im := by
        intro ht
        have hp : 0 < (Q a n z).im := (hsign z hzpos).mpr ht
        rw [hQ, hgraph x] at hp
        exact (lt_irrefl 0) hp
      exact le_antisymm (le_of_not_gt hnot) hepi
  have hzgraph : z = point z.re (w z.re) := by
    rw [← hgr, complex_point_re_im]
  have hreal : (Q a n (point z.re (w z.re))).re =
      (Q a n (point x (w x))).re := by
    rw [← hzgraph, hQ]
  have hxeq : z.re = x := hinj hreal
  simpa [hxeq] using hzgraph

theorem primary_tendsto_graph (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hwper : ∀ x, w (x + period n) = w x)
    (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x : ℝ, RegularAt a n ((x : ℂ) + (w x : ℂ) * I))
    (hgraph : ∀ x : ℝ, (Q a n ((x : ℂ) + (w x : ℂ) * I)).im = 0)
    (hsign : ∀ z : ℂ, 0 < z.im →
      (0 < (Q a n z).im ↔ w z.re < z.im))
    (hinj : Function.Injective
      (fun t : ℝ => (Q a n ((t : ℂ) + (w t : ℂ) * I)).re))
    (X : ℂ → ℂ) (hX : IsPrimary a n X) (x : ℝ) :
    Tendsto X (𝓝[upper] (Q a n ((x : ℂ) + (w x : ℂ) * I)))
      (𝓝 ((x : ℂ) + (w x : ℂ) * I)) := by
  let z₀ : ℂ := point x (w x)
  let q₀ : ℂ := Q a n z₀
  obtain ⟨C, hC⟩ := primary_displacement_bounded a n hn w hw hwper hw0 hreg hsign X hX
  let R : ℝ := max C 0 + ‖q₀‖ + 2
  let E : Set ℂ := {z | w z.re ≤ z.im}
  have hE : IsClosed E := isClosed_le (hw.comp Complex.continuous_re) Complex.continuous_im
  have hQC : ContinuousOn (Q a n) E := Q_continuousOn_epigraph a n hn w hw0 hreg
  have hunique : ∀ z ∈ E, Q a n z = q₀ → z = z₀ := by
    intro z hz hq
    exact unique_epigraph_real_fiber a n w hw0 hgraph hsign hinj x z hz hq
  change Tendsto X (𝓝[upper] q₀) (𝓝 z₀)
  apply tendsto_def.mpr
  intro S hS
  let U : Set ℂ := interior S
  have hzU : z₀ ∈ U := mem_interior_iff_mem_nhds.mpr hS
  let K : Set ℂ := (closedBall 0 R ∩ E) ∩ Uᶜ
  have hK : IsCompact K :=
    ((isCompact_closedBall (0 : ℂ) R).inter_right hE).inter_right isOpen_interior.isClosed_compl
  have hKQ : ContinuousOn (Q a n) K := hQC.mono (by
    intro z hz
    exact hz.1.2)
  have hIm : IsClosed (Q a n '' K) := (hK.image_of_continuousOn hKQ).isClosed
  have hqnot : q₀ ∉ Q a n '' K := by
    rintro ⟨z, hz, hq⟩
    have hz0 : z = z₀ := hunique z hz.1.2 hq
    exact hz.2 (hz0 ▸ hzU)
  have hfar : (Q a n '' K)ᶜ ∈ 𝓝[upper] q₀ :=
    mem_nhdsWithin_of_mem_nhds (hIm.isOpen_compl.mem_nhds hqnot)
  have hnear : ball q₀ 1 ∈ 𝓝[upper] q₀ :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds q₀ (by norm_num))
  filter_upwards [hfar, hnear, self_mem_nhdsWithin] with q hfarq hnearq hqu
  obtain ⟨hxu, hQ, _⟩ := hX.2 q hqu
  have hpos : 0 < (Q a n (X q)).im := by rw [hQ]; exact hqu
  have hXE : X q ∈ E := le_of_lt ((hsign (X q) hxu).mp hpos)
  have hqdist : ‖q - q₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hnearq
  have hqnorm : ‖q‖ ≤ ‖q - q₀‖ + ‖q₀‖ := by
    calc
      ‖q‖ = ‖(q - q₀) + q₀‖ := by simp
      _ ≤ ‖q - q₀‖ + ‖q₀‖ := norm_add_le _ _
  have hXnorm : ‖X q‖ ≤ ‖X q - q‖ + ‖q‖ := by
    calc
      ‖X q‖ = ‖(X q - q) + q‖ := by simp
      _ ≤ ‖X q - q‖ + ‖q‖ := norm_add_le _ _
  have hXR : X q ∈ closedBall (0 : ℂ) R := by
    simp only [mem_closedBall, dist_zero_right]
    have hC' := hC q hqu
    have hmax : C ≤ max C 0 := le_max_left _ _
    dsimp [R]
    linarith
  by_contra hnot
  have hnotU : X q ∉ U := by
    intro hu
    apply hnot
    exact (show interior S ⊆ S from interior_subset) hu
  exact hfarq ⟨X q, ⟨⟨hXR, hXE⟩, hnotU⟩, hQ⟩

end Krzyz.Phase
