module

public import Krzyz.HalfPlane
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.Tannery

open Complex Filter Topology Set Metric
@[expose] public section
noncomputable section
namespace Krzyz.HarmonicSeries
open Krzyz.Slit (upper upper_open)

/-- The analytic core of the periodic slit-series identity. -/
theorem derivative_identity_core (X S : ℂ → ℂ)
    (hX : DiffContOnCl ℂ X upper) (hS : DiffContOnCl ℂ S upper)
    (hbound : ∃ C : ℝ, ∀ z ∈ upper, |(X z - z + S z).im| ≤ C)
    (htrace : ∀ t : ℝ, (X t - t + S t).im = 0)
    (z : ℂ) (hz : z ∈ upper) : deriv X z + deriv S z = 1 := by
  let D : ℂ → ℂ := fun z => X z - z + S z
  have hD : DiffContOnCl ℂ D upper := by
    exact (hX.sub differentiable_id.diffContOnCl).add hS
  obtain ⟨c, hc⟩ := Krzyz.HalfPlane.real_constant hD hbound htrace
  have hEq : D =ᶠ[𝓝 z] fun _ => (c : ℂ) := by
    filter_upwards [upper_open.mem_nhds hz] with w hw
    exact hc w hw
  have hzero : deriv D z = 0 := by rw [hEq.deriv_eq]; simp
  have hx := hX.differentiableAt upper_open hz
  have hs := hS.differentiableAt upper_open hz
  have hder : deriv D z = deriv X z - 1 + deriv S z := by
    change deriv ((X - id) + S) z = deriv X z - 1 + deriv S z
    rw [deriv_add (hx.sub differentiableAt_id) hs,
      deriv_sub hx differentiableAt_id, deriv_id]
  rw [hder] at hzero
  linear_combination hzero

def shifted (T : ℝ) (k : ℤ) (z : ℂ) : ℂ := z - ((k : ℝ) * T : ℂ)

def term (Z : ℂ → ℂ) (T : ℝ) (k : ℤ) (z : ℂ) : ℂ :=
  Z (shifted T k z) - ((Z (shifted T k 0)).re : ℂ)

def series (Z : ℂ → ℂ) (T : ℝ) (z : ℂ) : ℂ := ∑' k : ℤ, term Z T k z

def totalSeries {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ) (z : ℂ) : ℂ :=
  ∑ i, series (Z i) T z

private lemma shifted_im (T : ℝ) (k : ℤ) (z : ℂ) : (shifted T k z).im = z.im := by
  simp [shifted]

private lemma term_diffContOnCl (Z : ℂ → ℂ) (T : ℝ) (k : ℤ)
    (hZ : DiffContOnCl ℂ Z upper) : DiffContOnCl ℂ (term Z T k) upper := by
  have hshift : DiffContOnCl ℂ (shifted T k) upper := by
    exact (differentiable_id.sub_const _).diffContOnCl
  have hmap : MapsTo (shifted T k) upper upper := by
    intro z hz
    simpa [upper, shifted_im] using hz
  exact (hZ.comp hshift hmap).sub_const _

/-- A local uniform M-test on the closed half-plane for the regularized translates. -/
def LocalMajorant (Z : ℂ → ℂ) (T : ℝ) : Prop :=
  ∀ z : ℂ, 0 ≤ z.im → ∃ r > (0 : ℝ), ∃ u : ℤ → ℝ,
    Summable u ∧ ∀ k : ℤ, ∀ w ∈ ball z r, 0 ≤ w.im → ‖term Z T k w‖ ≤ u k

private lemma series_diffContOnCl (Z : ℂ → ℂ) (T : ℝ)
    (hZ : DiffContOnCl ℂ Z upper) (hM : LocalMajorant Z T) :
    DiffContOnCl ℂ (series Z T) upper := by
  have hdiff : DifferentiableOn ℂ (series Z T) upper := by
    apply differentiableOn_of_locally_differentiableOn
    intro z hz
    obtain ⟨r, hr, u, hu, hm⟩ := hM z hz.le
    refine ⟨ball z r, isOpen_ball, mem_ball_self hr, ?_⟩
    apply differentiableOn_tsum_of_summable_norm hu
    · intro k
      exact (term_diffContOnCl Z T k hZ).differentiableOn.mono inter_subset_left
    · exact upper_open.inter isOpen_ball
    · intro k w hw
      exact hm k w hw.2 (by exact hw.1.le)
  have hcont : ContinuousOn (series Z T) (closure upper) := by
    apply continuousOn_of_locally_continuousOn
    intro z hz
    have hi : 0 ≤ z.im := by simpa [upper, closure_setOfPred_lt_im] using hz
    obtain ⟨r, hr, u, hu, hm⟩ := hM z hi
    refine ⟨ball z r, isOpen_ball, mem_ball_self hr, ?_⟩
    apply continuousOn_tsum
    · intro k
      exact (term_diffContOnCl Z T k hZ).continuousOn.mono inter_subset_left
    · exact hu
    · intro k w hw
      have hwi : 0 ≤ w.im := by simpa [upper, closure_setOfPred_lt_im] using hw.1
      exact hm k w hw.2 hwi
  exact ⟨hdiff, hcont⟩

private lemma totalSeries_diffContOnCl {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) upper)
    (hM : ∀ i, LocalMajorant (Z i) T) :
    DiffContOnCl ℂ (totalSeries Z T) upper := by
  constructor
  · exact DifferentiableOn.fun_sum (fun i _ =>
      (series_diffContOnCl (Z i) T (hZ i) (hM i)).differentiableOn)
  · exact continuousOn_finsetSum _ (fun i _ =>
      (series_diffContOnCl (Z i) T (hZ i) (hM i)).continuousOn)

private lemma deriv_term (Z : ℂ → ℂ) (T : ℝ) (k : ℤ)
    (hZ : DiffContOnCl ℂ Z upper) (z : ℂ) (hz : z ∈ upper) :
    deriv (term Z T k) z = deriv Z (shifted T k z) := by
  have hsh : shifted T k z ∈ upper := by simpa [upper, shifted_im] using hz
  have hZ' := (hZ.differentiableAt upper_open hsh).hasDerivAt
  have hshift : HasDerivAt (shifted T k) 1 z := by
    change HasDerivAt (fun x : ℂ => x - ((k : ℝ) * T : ℂ)) 1 z
    exact (hasDerivAt_id z).sub_const _
  have hterm : HasDerivAt (term Z T k) (deriv Z (shifted T k z)) z := by
    change HasDerivAt
      (fun x : ℂ => Z (shifted T k x) - ((Z (shifted T k 0)).re : ℂ))
      (deriv Z (shifted T k z)) z
    simpa only [Function.comp_def, mul_one] using
      (hZ'.comp z hshift).sub_const ((Z (shifted T k 0)).re : ℂ)
  exact hterm.deriv

private lemma hasSum_deriv_series (Z : ℂ → ℂ) (T : ℝ)
    (hZ : DiffContOnCl ℂ Z upper) (hM : LocalMajorant Z T)
    (z : ℂ) (hz : z ∈ upper) :
    HasSum (fun k : ℤ => deriv Z (shifted T k z)) (deriv (series Z T) z) := by
  obtain ⟨r, hr, u, hu, hm⟩ := hM z hz.le
  have hsum := Complex.hasSum_deriv_of_summable_norm (U := upper ∩ ball z r)
    (F := fun k : ℤ => term Z T k) hu
    (fun k => (term_diffContOnCl Z T k hZ).differentiableOn.mono inter_subset_left)
    (upper_open.inter isOpen_ball)
    (fun k w hw => hm k w hw.2 hw.1.le)
    ⟨hz, mem_ball_self hr⟩
  have heq : (fun k : ℤ => deriv (term Z T k) z) =
      (fun k : ℤ => deriv Z (shifted T k z)) := by
    funext k
    exact deriv_term Z T k hZ z hz
  rw [heq] at hsum
  exact hsum

private lemma deriv_totalSeries {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (z : ℂ) (hz : z ∈ upper) :
    deriv (totalSeries Z T) z =
      ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z) := by
  change deriv (fun z => ∑ i, series (Z i) T z) z = _
  rw [deriv_fun_sum (fun i _ =>
    (series_diffContOnCl (Z i) T (hZ i) (hM i)).differentiableAt upper_open hz)]
  apply Finset.sum_congr rfl
  intro i _
  exact (hasSum_deriv_series (Z i) T (hZ i) (hM i) z hz).tsum_eq.symm

private lemma series_summable_at (Z : ℂ → ℂ) (T : ℝ)
    (hM : LocalMajorant Z T) (t : ℝ) :
    Summable (fun k : ℤ => term Z T k t) := by
  obtain ⟨r, hr, u, hu, hm⟩ := hM t (by simp)
  exact Summable.of_norm_bounded hu (fun k => hm k t (mem_ball_self hr) (by simp))

private lemma totalSeries_boundary_im {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hM : ∀ i, LocalMajorant (Z i) T) (t : ℝ) :
    (totalSeries Z T t).im =
      ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im := by
  simp only [totalSeries, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [series, Complex.im_tsum (series_summable_at (Z i) T (hM i) t)]
  congr 1
  funext k
  simp [term]

theorem periodic_derivative_identity {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hX : DiffContOnCl ℂ X upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (hBX : ∃ C : ℝ, ∀ z ∈ upper, |(X z - z).im| ≤ C)
    (hBS : ∃ C : ℝ, ∀ z ∈ upper, |(totalSeries Z T z).im| ≤ C)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (z : ℂ) (hz : z ∈ upper) :
    deriv X z + ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z) = 1 := by
  have hS := totalSeries_diffContOnCl Z T hZ hM
  have hbound : ∃ C : ℝ, ∀ w ∈ upper,
      |(X w - w + totalSeries Z T w).im| ≤ C := by
    obtain ⟨C, hC⟩ := hBX
    obtain ⟨B, hB⟩ := hBS
    refine ⟨C + B, ?_⟩
    intro w hw
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans (add_le_add (hC w hw) (hB w hw))
  have hboundary : ∀ t : ℝ, (X t - t + totalSeries Z T t).im = 0 := by
    intro t
    rw [Complex.add_im, totalSeries_boundary_im Z T hM t]
    exact htrace t
  have hcore := derivative_identity_core X (totalSeries Z T) hX hS hbound hboundary z hz
  rwa [deriv_totalSeries Z T hZ hM z hz] at hcore

theorem periodic_derivative_tendsto {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hX : DiffContOnCl ℂ X upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (hBX : ∃ C : ℝ, ∀ z ∈ upper, |(X z - z).im| ≤ C)
    (hBS : ∃ C : ℝ, ∀ z ∈ upper, |(totalSeries Z T z).im| ≤ C)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (t : ℝ) :
    Tendsto (fun z : ℂ => deriv X z +
      ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z))
      (𝓝[upper] (t : ℂ)) (𝓝 (1 : ℂ)) := by
  apply tendsto_def.mpr
  intro S hS
  filter_upwards [self_mem_nhdsWithin] with z hz
  change deriv X z + (∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z)) ∈ S
  rw [periodic_derivative_identity X Z T hX hZ hM hBX hBS htrace z hz]
  exact mem_of_mem_nhds hS

/-- Local summable bounds for the derivative lattice near one real point. -/
def LocalDerivativeMajorantAt {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ) (t : ℝ) : Prop :=
  ∀ i, ∃ r > (0 : ℝ), ∃ u : ℤ → ℝ, Summable u ∧
    ∀ k : ℤ, ∀ z ∈ ball (t : ℂ) r, z ∈ upper →
      ‖deriv (Z i) (shifted T k z)‖ ≤ u k

private lemma tendsto_deriv_series_at {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (t : ℝ) (d : Fin N → ℤ → ℂ)
    (hDM : LocalDerivativeMajorantAt Z T t)
    (hDlim : ∀ i k, Tendsto (fun z : ℂ => deriv (Z i) (shifted T k z))
      (𝓝[upper] (t : ℂ)) (𝓝 (d i k))) :
    Tendsto (fun z : ℂ => ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z))
      (𝓝[upper] (t : ℂ)) (𝓝 (∑ i, ∑' k : ℤ, d i k)) := by
  apply tendsto_finsetSum
  intro i _
  obtain ⟨r, hr, u, hu, hm⟩ := hDM i
  apply tendsto_tsum_of_dominated_convergence hu (hDlim i)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (t : ℂ) hr),
    self_mem_nhdsWithin] with z hzball hzupper
  exact fun k => hm k z hzball hzupper

theorem periodic_derivative_boundary_real {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hX : DiffContOnCl ℂ X upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (hBX : ∃ C : ℝ, ∀ z ∈ upper, |(X z - z).im| ≤ C)
    (hBS : ∃ C : ℝ, ∀ z ∈ upper, |(totalSeries Z T z).im| ≤ C)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (t : ℝ) (dX : ℂ) (d : Fin N → ℤ → ℂ)
    (hXlim : Tendsto (fun z : ℂ => deriv X z) (𝓝[upper] (t : ℂ)) (𝓝 dX))
    (hDM : LocalDerivativeMajorantAt Z T t)
    (hDlim : ∀ i k, Tendsto (fun z : ℂ => deriv (Z i) (shifted T k z))
      (𝓝[upper] (t : ℂ)) (𝓝 (d i k))) :
    dX.re + ∑ i, ∑' k : ℤ, (d i k).re = 1 := by
  let : NeBot (𝓝[upper] (t : ℂ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (Krzyz.HalfPlane.real_mem t)
  have hlimit := hXlim.add (tendsto_deriv_series_at Z T t d hDM hDlim)
  have hconst := periodic_derivative_tendsto X Z T hX hZ hM hBX hBS htrace t
  have heq : dX + ∑ i, ∑' k : ℤ, d i k = 1 := tendsto_nhds_unique hlimit hconst
  have hre := congrArg Complex.re heq
  simp only [Complex.add_re, Complex.re_sum, Complex.one_re] at hre
  have hsum (i : Fin N) : Summable (fun k : ℤ => d i k) := by
    obtain ⟨r, hr, u, hu, hm⟩ := hDM i
    have hbound (k : ℤ) : ‖d i k‖ ≤ u k := by
      apply le_of_tendsto (tendsto_norm.comp (hDlim i k))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (t : ℂ) hr),
        self_mem_nhdsWithin] with z hzball hzupper
      exact hm k z hzball hzupper
    exact hu.of_norm_bounded hbound
  simpa only [Complex.re_tsum (hsum _)] using hre

def partialSum {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (S : Finset ℤ) (z : ℂ) : ℂ :=
  ∑ i, ∑ k ∈ S, term (Z i) T k z

private lemma partial_diffContOnCl {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) upper) (S : Finset ℤ) :
    DiffContOnCl ℂ (partialSum Z T S) upper := by
  constructor
  · exact DifferentiableOn.fun_sum (fun i _ =>
      DifferentiableOn.fun_sum (fun k _ =>
        (term_diffContOnCl (Z i) T k (hZ i)).differentiableOn))
  · exact continuousOn_finsetSum _ (fun i _ =>
      continuousOn_finsetSum _ (fun k _ =>
        (term_diffContOnCl (Z i) T k (hZ i)).continuousOn))

private lemma partial_im {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (S : Finset ℤ) (z : ℂ) :
    (partialSum Z T S z).im = ∑ i, ∑ k ∈ S, (Z i (shifted T k z)).im := by
  simp [partialSum, term, Complex.im_sum]

private lemma series_summable_on_closed (Z : ℂ → ℂ) (T : ℝ)
    (hM : LocalMajorant Z T) (z : ℂ) (hz : 0 ≤ z.im) :
    Summable (fun k : ℤ => term Z T k z) := by
  obtain ⟨r, hr, u, hu, hm⟩ := hM z hz
  exact hu.of_norm_bounded (fun k => hm k z (mem_ball_self hr) hz)

private lemma partial_tendsto_total {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hM : ∀ i, LocalMajorant (Z i) T) (z : ℂ) (hz : 0 ≤ z.im) :
    Tendsto (fun S : Finset ℤ => partialSum Z T S z) atTop (𝓝 (totalSeries Z T z)) := by
  apply tendsto_finsetSum
  intro i _
  exact (series_summable_on_closed (Z i) T (hM i) z hz).hasSum

/-- The imaginary lattice sum is bounded if every finite boundary partialSum sum
has the same bound. The weak half-plane maximum principle propagates it. -/
theorem totalSeries_im_bounded_of_partial {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (hZbound : ∀ i, ∃ C : ℝ, ∀ z ∈ upper, |(Z i z).im| ≤ C)
    (B : ℝ) (hpartial : ∀ S : Finset ℤ, ∀ t : ℝ,
      |(partialSum Z T S t).im| ≤ B) :
    ∀ z ∈ upper, |(totalSeries Z T z).im| ≤ B := by
  classical
  choose C hC using hZbound
  have hpart (S : Finset ℤ) (z : ℂ) (hz : z ∈ upper) :
      |(partialSum Z T S z).im| ≤ B := by
    have hD := partial_diffContOnCl Z T hZ S
    have hinside : ∃ A : ℝ, ∀ w ∈ upper, (partialSum Z T S w).im ≤ A := by
      refine ⟨∑ i, ∑ k ∈ S, C i, ?_⟩
      intro w hw
      rw [partial_im]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      have hs : shifted T k w ∈ upper := by simpa [upper, shifted_im] using hw
      exact (le_abs_self _).trans (hC i _ hs)
    have hline : ∀ t : ℝ, (partialSum Z T S t).im ≤ B :=
      fun t => (le_abs_self _).trans (hpartial S t)
    have hplus := Krzyz.HalfPlane.weak hD hinside hline (show 0 ≤ z.im from hz.le)
    have hminus : ∃ A : ℝ, ∀ w ∈ upper, ((-partialSum Z T S) w).im ≤ A := by
      refine ⟨∑ i, ∑ k ∈ S, C i, ?_⟩
      intro w hw
      rw [Pi.neg_apply, Complex.neg_im, partial_im]
      simp only [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      have hs : shifted T k w ∈ upper := by simpa [upper, shifted_im] using hw
      exact (neg_le_abs _).trans (hC i _ hs)
    have hlineNeg : ∀ t : ℝ, ((-partialSum Z T S) t).im ≤ B := by
      intro t
      simpa using (neg_le_abs (partialSum Z T S t).im).trans (hpartial S t)
    have hneg := Krzyz.HalfPlane.weak hD.neg hminus hlineNeg (show 0 ≤ z.im from hz.le)
    apply abs_le.mpr
    constructor
    · simp only [Pi.neg_apply, Complex.neg_im] at hneg
      linarith
    · exact hplus
  intro z hz
  have hlim := partial_tendsto_total Z T hM z hz.le
  have hlimabs : Tendsto (fun S : Finset ℤ => |(partialSum Z T S z).im|)
      atTop (𝓝 |(totalSeries Z T z).im|) :=
    (continuous_abs.comp continuous_im).continuousAt.tendsto.comp hlim
  exact le_of_tendsto hlimabs (Eventually.of_forall fun S => hpart S z hz)

/-- Quantitative facts needed from a bounded slit branch at infinity. -/
structure FarBounds (Z : ℂ → ℂ) where
  C : ℝ
  R : ℝ
  Cpos : 0 < C
  Rpos : 0 < R
  differentiable : ∀ q : ℂ, R ≤ ‖q‖ → DifferentiableAt ℂ Z q
  deriv_le : ∀ q : ℂ, R ≤ ‖q‖ → ‖deriv Z q‖ ≤ C / ‖q‖ ^ 2
  im_le : ∀ q : ℂ, R ≤ ‖q‖ → |(Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2

private lemma norm_shifted_zero (T : ℝ) (hT : 0 ≤ T) (k : ℤ) :
    ‖shifted T k 0‖ = |(k : ℝ)| * T := by
  simp [shifted, Complex.norm_real, abs_of_nonneg hT]

private lemma far_norm_in_ball (T M : ℝ) (hT : 0 ≤ T) (_hM : 0 ≤ M)
    (k : ℤ) (hfar : 2 * M ≤ |(k : ℝ)| * T)
    {q : ℂ} (hq : q ∈ closedBall (shifted T k 0) M) :
    |(k : ℝ)| * T / 2 ≤ ‖q‖ := by
  have hd : ‖q - shifted T k 0‖ ≤ M := by
    simpa [mem_closedBall, dist_eq_norm] using hq
  have hn : ‖shifted T k 0‖ ≤ ‖q - shifted T k 0‖ + ‖q‖ := by
    calc
      ‖shifted T k 0‖ = ‖-(q - shifted T k 0) + q‖ := by congr 1; abel
      _ ≤ ‖-(q - shifted T k 0)‖ + ‖q‖ := norm_add_le _ _
      _ = ‖q - shifted T k 0‖ + ‖q‖ := by rw [norm_neg]
  rw [norm_shifted_zero T hT k] at hn
  linarith

private lemma term_far_bound (Z : ℂ → ℂ) (b : FarBounds Z)
    (T M : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (k : ℤ) (hlarge : 2 * (M + b.R) ≤ |(k : ℝ)| * T)
    (w : ℂ) (hw : ‖w‖ ≤ M) :
    ‖term Z T k w‖ ≤
      (b.C / (|(k : ℝ)| * T / 2) ^ 2) * M +
        b.C / (|(k : ℝ)| * T) ^ 2 := by
  let p := shifted T k 0
  let q := shifted T k w
  let r := |(k : ℝ)| * T
  have hrpos : 0 < r := by dsimp [r] at *; linarith [b.Rpos]
  have hhalf : 0 < r / 2 := by linarith
  have hrM : 2 * M ≤ r := by dsimp [r] at *; linarith [b.Rpos]
  have hrR : b.R ≤ r / 2 := by dsimp [r] at *; linarith [hM]
  have hp : p ∈ closedBall p M := by simp [hM]
  have hq : q ∈ closedBall p M := by
    simp only [mem_closedBall, dist_eq_norm]
    have heq : q - p = w := by dsimp [q, p, shifted]; ring
    simpa [heq] using hw
  have hfar (x : ℂ) (hx : x ∈ closedBall p M) : r / 2 ≤ ‖x‖ :=
    far_norm_in_ball T M hT.le hM k hrM hx
  have hZdiff (x : ℂ) (hx : x ∈ closedBall p M) : DifferentiableAt ℂ Z x :=
    b.differentiable x (hrR.trans (hfar x hx))
  have hZderiv (x : ℂ) (hx : x ∈ closedBall p M) :
      ‖deriv Z x‖ ≤ b.C / (r / 2) ^ 2 := by
    have h0 := b.deriv_le x (hrR.trans (hfar x hx))
    have hsq : (r / 2) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [hfar x hx]
    exact h0.trans (div_le_div_of_nonneg_left b.Cpos.le (sq_pos_of_pos hhalf) hsq)
  have hmean : ‖Z q - Z p‖ ≤ (b.C / (r / 2) ^ 2) * ‖q - p‖ :=
    (convex_closedBall p M).norm_image_sub_le_of_norm_deriv_le hZdiff hZderiv hp hq
  have hdist : ‖q - p‖ ≤ M := by simpa [mem_closedBall, dist_eq_norm] using hq
  have hmean' : ‖Z q - Z p‖ ≤ (b.C / (r / 2) ^ 2) * M :=
    hmean.trans (mul_le_mul_of_nonneg_left hdist (div_nonneg b.Cpos.le (sq_nonneg _)))
  have him : |(Z p).im| ≤ b.C / r ^ 2 := by
    have h0 := b.im_le p (hrR.trans (hfar p hp))
    have hpim : p.im = 0 := by simp [p, shifted]
    have hpnorm : ‖p‖ = r := norm_shifted_zero T hT.le k
    simpa [hpim, hpnorm] using h0
  have hiden : Z p - ((Z p).re : ℂ) = ((Z p).im : ℂ) * I := by
    apply Complex.ext <;> simp
  have hnorm : ‖Z p - ((Z p).re : ℂ)‖ = |(Z p).im| := by
    rw [hiden, norm_mul]
    simp
  calc
    ‖term Z T k w‖ = ‖(Z q - Z p) + (Z p - ((Z p).re : ℂ))‖ := by
      unfold term
      change ‖Z q - ((Z p).re : ℂ)‖ = _
      congr 1
      abel
    _ ≤ ‖Z q - Z p‖ + ‖Z p - ((Z p).re : ℂ)‖ := norm_add_le _ _
    _ = ‖Z q - Z p‖ + |(Z p).im| := by rw [hnorm]
    _ ≤ (b.C / (r / 2) ^ 2) * M + b.C / r ^ 2 := add_le_add hmean' him
    _ = (b.C / (|(k : ℝ)| * T / 2) ^ 2) * M +
          b.C / (|(k : ℝ)| * T) ^ 2 := rfl

private lemma term_far_pseries (Z : ℂ → ℂ) (b : FarBounds Z)
    (T M : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (k : ℤ) (hlarge : 2 * (M + b.R) ≤ |(k : ℝ)| * T)
    (w : ℂ) (hw : ‖w‖ ≤ M) :
    ‖term Z T k w‖ ≤ ((4 * b.C * M + b.C) / T ^ 2) / (k : ℝ) ^ 2 := by
  have h := term_far_bound Z b T M hT hM k hlarge w hw
  have hk : (k : ℝ) ≠ 0 := by
    intro he
    rw [he, abs_zero, zero_mul] at hlarge
    linarith [b.Rpos]
  have hT0 : T ≠ 0 := hT.ne'
  calc
    ‖term Z T k w‖ ≤ (b.C / (|(k : ℝ)| * T / 2) ^ 2) * M +
        b.C / (|(k : ℝ)| * T) ^ 2 := h
    _ = ((4 * b.C * M + b.C) / T ^ 2) / (k : ℝ) ^ 2 := by
      rw [mul_pow, sq_abs]
      field_simp
      simp only [sq_abs]
      ring

theorem localMajorant_of_farBounds (Z : ℂ → ℂ) (T : ℝ) (hT : 0 < T)
    (hZ : DiffContOnCl ℂ Z upper) (b : FarBounds Z) : LocalMajorant Z T := by
  intro z hz
  let M : ℝ := ‖z‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcast : Tendsto (fun k : ℤ => (k : ℝ)) cofinite (Bornology.cobounded ℝ) := by
    rw [Int.cofinite_eq]
    exact tendsto_intCast_atBot_sup_atTop_cobounded
  have hnorm : Tendsto (fun k : ℤ => |(k : ℝ)|) cofinite atTop := by
    simpa [Real.norm_eq_abs] using tendsto_norm_atTop_iff_cobounded.mpr hcast
  have hev : ∀ᶠ k : ℤ in cofinite, 2 * (M + b.R) ≤ |(k : ℝ)| * T := by
    have he := (tendsto_atTop.1 hnorm) (2 * (M + b.R) / T)
    filter_upwards [he] with k hk
    exact (div_le_iff₀ hT).mp hk
  have hbad : {k : ℤ | ¬ 2 * (M + b.R) ≤ |(k : ℝ)| * T}.Finite :=
    Filter.eventually_cofinite.mp hev
  let F : Finset ℤ := hbad.toFinset
  let K : Set ℂ := closedBall z 1 ∩ closure upper
  have hK : IsCompact K :=
    (isCompact_closedBall z 1).inter_right isClosed_closure
  have hBk (k : ℤ) : ∃ B : ℝ, ∀ w ∈ K, ‖term Z T k w‖ ≤ B := by
    have ht : ContinuousOn (term Z T k) K :=
      (term_diffContOnCl Z T k hZ).continuousOn.mono (by
        intro w hw
        exact hw.2)
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
      (hK.image_of_continuousOn ht).isBounded
    refine ⟨B, ?_⟩
    intro w hw
    exact hB _ ⟨w, hw, rfl⟩
  choose B hB using hBk
  let D : ℝ := (4 * b.C * M + b.C) / T ^ 2
  let u : ℤ → ℝ := fun k => if k ∈ F then B k else D / (k : ℝ) ^ 2
  have hp : Summable (fun k : ℤ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hpD : Summable (fun k : ℤ => D / (k : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using hp.mul_left D
  have hu : Summable u := by
    apply hpD.congr_cofinite
    filter_upwards [F.eventually_cofinite_notMem] with k hk
    simp [u, hk]
  refine ⟨1, by norm_num, u, hu, ?_⟩
  intro k w hw hwi
  have hwclosed : w ∈ K := by
    have hwball : w ∈ closedBall z 1 := ball_subset_closedBall hw
    have hwupper : w ∈ closure upper := by
      simpa [upper, closure_setOfPred_lt_im] using hwi
    exact ⟨hwball, hwupper⟩
  by_cases hk : k ∈ F
  · simpa [u, hk] using hB k w hwclosed
  · have hlarge : 2 * (M + b.R) ≤ |(k : ℝ)| * T := by
      by_contra hnot
      exact hk (hbad.mem_toFinset.mpr hnot)
    have hwM : ‖w‖ ≤ M := by
      have hd : ‖w - z‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
      calc
        ‖w‖ = ‖(w - z) + z‖ := by simp
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ M := by dsimp [M]; linarith
    simpa [u, hk, D] using term_far_pseries Z b T M hT hM k hlarge w hwM

private lemma deriv_far_pseries (Z : ℂ → ℂ) (b : FarBounds Z)
    (T M : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (k : ℤ) (hlarge : 2 * (M + b.R) ≤ |(k : ℝ)| * T)
    (z : ℂ) (hz : ‖z‖ ≤ M) :
    ‖deriv Z (shifted T k z)‖ ≤ (4 * b.C / T ^ 2) / (k : ℝ) ^ 2 := by
  let q := shifted T k z
  let p := shifted T k 0
  let r := |(k : ℝ)| * T
  have hM2 : 2 * M ≤ r := by dsimp [r] at *; linarith [b.Rpos]
  have hR2 : b.R ≤ r / 2 := by dsimp [r] at *; linarith [hM]
  have hq : q ∈ closedBall p M := by
    have heq : q - p = z := by dsimp [q, p, shifted]; ring
    simpa [mem_closedBall, dist_eq_norm, heq] using hz
  have hnorm : r / 2 ≤ ‖q‖ := far_norm_in_ball T M hT.le hM k hM2 hq
  have hrpos : 0 < r / 2 := lt_of_lt_of_le b.Rpos hR2
  have h0 := b.deriv_le q (hR2.trans hnorm)
  have hsq : (r / 2) ^ 2 ≤ ‖q‖ ^ 2 := by nlinarith
  have h1 : ‖deriv Z q‖ ≤ b.C / (r / 2) ^ 2 :=
    h0.trans (div_le_div_of_nonneg_left b.Cpos.le (sq_pos_of_pos hrpos) hsq)
  have hk : (k : ℝ) ≠ 0 := by
    intro he
    rw [he, abs_zero, zero_mul] at hlarge
    linarith [b.Rpos]
  have hT0 : T ≠ 0 := hT.ne'
  calc
    ‖deriv Z (shifted T k z)‖ ≤ b.C / (r / 2) ^ 2 := h1
    _ = (4 * b.C / T ^ 2) / (k : ℝ) ^ 2 := by
      dsimp [r]
      rw [div_pow, mul_pow]
      field_simp
      simp only [sq_abs]
      ring

/-- The far-field derivative estimate and the individual boundary limits give a
summable derivative majorant on a common one-sided neighborhood. -/
theorem localDerivativeMajorantAt_of_farBounds {N : ℕ}
    (Z : Fin N → ℂ → ℂ) (T : ℝ) (hT : 0 < T)
    (b : ∀ i, FarBounds (Z i)) (t : ℝ) (d : Fin N → ℤ → ℂ)
    (hDlim : ∀ i k, Tendsto (fun z : ℂ => deriv (Z i) (shifted T k z))
      (𝓝[upper] (t : ℂ)) (𝓝 (d i k))) :
    LocalDerivativeMajorantAt Z T t := by
  intro i
  let M : ℝ := ‖(t : ℂ)‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcast : Tendsto (fun k : ℤ => (k : ℝ)) cofinite (Bornology.cobounded ℝ) := by
    rw [Int.cofinite_eq]
    exact tendsto_intCast_atBot_sup_atTop_cobounded
  have hnorm : Tendsto (fun k : ℤ => |(k : ℝ)|) cofinite atTop := by
    simpa [Real.norm_eq_abs] using tendsto_norm_atTop_iff_cobounded.mpr hcast
  have hev : ∀ᶠ k : ℤ in cofinite, 2 * (M + (b i).R) ≤ |(k : ℝ)| * T := by
    have he := (tendsto_atTop.1 hnorm) (2 * (M + (b i).R) / T)
    filter_upwards [he] with k hk
    exact (div_le_iff₀ hT).mp hk
  have hbad : {k : ℤ | ¬ 2 * (M + (b i).R) ≤ |(k : ℝ)| * T}.Finite :=
    Filter.eventually_cofinite.mp hev
  let F : Finset ℤ := hbad.toFinset
  have hnear (k : ℤ) : ∀ᶠ z : ℂ in 𝓝[upper] (t : ℂ),
      ‖deriv (Z i) (shifted T k z)‖ ≤ ‖d i k‖ + 1 := by
    have he := (tendsto_norm.comp (hDlim i k)).eventually
      (eventually_lt_nhds (by linarith : ‖d i k‖ < ‖d i k‖ + 1))
    exact he.mono (fun _ hz => hz.le)
  have hfinite : ∀ᶠ z : ℂ in 𝓝[upper] (t : ℂ), ∀ k ∈ F,
      ‖deriv (Z i) (shifted T k z)‖ ≤ ‖d i k‖ + 1 :=
    (Filter.eventually_all_finset F).mpr (fun k _ => hnear k)
  obtain ⟨r, hr, hrbound⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp hfinite)
  let r' : ℝ := min r 1
  have hr' : 0 < r' := lt_min hr (by norm_num)
  let D : ℝ := 4 * (b i).C / T ^ 2
  let u : ℤ → ℝ := fun k => if k ∈ F then ‖d i k‖ + 1 else D / (k : ℝ) ^ 2
  have hp : Summable (fun k : ℤ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hpD : Summable (fun k : ℤ => D / (k : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using hp.mul_left D
  have hu : Summable u := by
    apply hpD.congr_cofinite
    filter_upwards [F.eventually_cofinite_notMem] with k hk
    simp [u, hk]
  refine ⟨r', hr', u, hu, ?_⟩
  intro k z hz hzupper
  have hzball : z ∈ ball (t : ℂ) r := ball_subset_ball (min_le_left _ _) hz
  by_cases hk : k ∈ F
  · simpa [u, hk] using hrbound z hzball hzupper k hk
  · have hlarge : 2 * (M + (b i).R) ≤ |(k : ℝ)| * T := by
      by_contra hnot
      exact hk (hbad.mem_toFinset.mpr hnot)
    have hzM : ‖z‖ ≤ M := by
      have hd : ‖z - (t : ℂ)‖ < 1 := by
        have hz1 : z ∈ ball (t : ℂ) 1 := ball_subset_ball (min_le_right _ _) hz
        simpa [mem_ball, dist_eq_norm] using hz1
      calc
        ‖z‖ = ‖(z - (t : ℂ)) + (t : ℂ)‖ := by simp
        _ ≤ ‖z - (t : ℂ)‖ + ‖(t : ℂ)‖ := norm_add_le _ _
        _ ≤ M := by dsimp [M]; linarith
    simpa [u, hk, D] using deriv_far_pseries (Z i) (b i) T M hT hM k hlarge z hzM

/-- A ready-to-use form of the interior periodic identity with the slit
far-field estimate and the finite boundary bound as inputs. -/
theorem periodic_derivative_identity_of_farBounds {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ) (hT : 0 < T)
    (hX : DiffContOnCl ℂ X upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) upper)
    (b : ∀ i, FarBounds (Z i))
    (hBX : ∃ C : ℝ, ∀ z ∈ upper, |(X z - z).im| ≤ C)
    (hZbound : ∀ i, ∃ C : ℝ, ∀ z ∈ upper, |(Z i z).im| ≤ C)
    (B : ℝ) (hpartial : ∀ S : Finset ℤ, ∀ t : ℝ,
      |(partialSum Z T S t).im| ≤ B)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (z : ℂ) (hz : z ∈ upper) :
    deriv X z + ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z) = 1 := by
  have hM : ∀ i, LocalMajorant (Z i) T :=
    fun i => localMajorant_of_farBounds (Z i) T hT (hZ i) (b i)
  have hBS : ∃ C : ℝ, ∀ w ∈ upper, |(totalSeries Z T w).im| ≤ C :=
    ⟨B, totalSeries_im_bounded_of_partial Z T hZ hM hZbound B hpartial⟩
  exact periodic_derivative_identity X Z T hX hZ hM hBX hBS htrace z hz

/-- The pointwise real boundary version of the periodic identity. Only
one-sided derivative limits are needed at the chosen regular point. -/
theorem periodic_derivative_boundary_real_of_farBounds {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ) (hT : 0 < T)
    (hX : DiffContOnCl ℂ X upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) upper)
    (b : ∀ i, FarBounds (Z i))
    (hBX : ∃ C : ℝ, ∀ z ∈ upper, |(X z - z).im| ≤ C)
    (hZbound : ∀ i, ∃ C : ℝ, ∀ z ∈ upper, |(Z i z).im| ≤ C)
    (B : ℝ) (hpartial : ∀ S : Finset ℤ, ∀ t : ℝ,
      |(partialSum Z T S t).im| ≤ B)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (t : ℝ) (dX : ℂ) (d : Fin N → ℤ → ℂ)
    (hXlim : Tendsto (fun z : ℂ => deriv X z) (𝓝[upper] (t : ℂ)) (𝓝 dX))
    (hDlim : ∀ i k, Tendsto (fun z : ℂ => deriv (Z i) (shifted T k z))
      (𝓝[upper] (t : ℂ)) (𝓝 (d i k))) :
    dX.re + ∑ i, ∑' k : ℤ, (d i k).re = 1 := by
  have hM : ∀ i, LocalMajorant (Z i) T :=
    fun i => localMajorant_of_farBounds (Z i) T hT (hZ i) (b i)
  have hBS : ∃ C : ℝ, ∀ w ∈ upper, |(totalSeries Z T w).im| ≤ C :=
    ⟨B, totalSeries_im_bounded_of_partial Z T hZ hM hZbound B hpartial⟩
  have hDM := localDerivativeMajorantAt_of_farBounds Z T hT b t d hDlim
  exact periodic_derivative_boundary_real X Z T hX hZ hM hBX hBS htrace
    t dX d hXlim hDM hDlim

end Krzyz.HarmonicSeries
