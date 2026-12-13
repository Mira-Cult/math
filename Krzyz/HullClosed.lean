module

public import Krzyz.Jets
public import Krzyz.ConvexJets
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# From radial Fourier moments to a finite convex hull

Carathéodory's bound presents the hull as a finite union of compact
images. Separation then puts every positive weighted average of circle
vectors in the same hull. The radial limit uses its closedness.
-/

open Set MeasureTheory Filter Topology Complex
open scoped Real

@[expose] public section
noncomputable section
namespace Krzyz.Jet

private def weights (k : ℕ) : Set (Fin k → ℝ) :=
  Icc 0 1 ∩ {m | ∑ i, m i = 1}

private lemma weights_compact (k : ℕ) : IsCompact (weights k) := by
  apply IsCompact.inter_right isCompact_Icc
  exact isClosed_eq (by fun_prop) continuous_const

private def combinations (d k : ℕ) : Set (Fin d → ℂ) :=
  (fun a : (Fin k → ℝ) × (Fin k → ℂ) => ∑ i, a.1 i • vector d (a.2 i)) ''
    (weights k ×ˢ {v : Fin k → ℂ | ∀ i, ‖v i‖ = 1})

private lemma vector_continuous (d : ℕ) : Continuous (vector d) := by
  unfold vector
  fun_prop

private lemma combinations_compact (d k : ℕ) : IsCompact (combinations d k) := by
  have hunit : IsCompact {u : ℂ | ‖u‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : ℂ) 1
  have hvec : IsCompact {v : Fin k → ℂ | ∀ i, ‖v i‖ = 1} :=
    isCompact_pi_infinite (s := fun _ : Fin k => {u : ℂ | ‖u‖ = 1}) (fun _ => hunit)
  apply ((weights_compact k).prod hvec).image
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp continuous_fst).smul
    ((vector_continuous d).comp ((continuous_apply i).comp continuous_snd))

theorem isCompact_hull (d : ℕ) : IsCompact (hull d) := by
  have he : hull d = ⋃ k : Fin (dimension d + 1), combinations d k.val := by
    ext z
    rw [mem_iUnion]
    constructor
    · intro hz
      obtain ⟨k, hk, v, m, hv, hm, he, hs⟩ := hull_weights hz
      have hm1 : m ≤ 1 := by
        intro i
        exact (Finset.single_le_sum (f := m) (fun j _ => (hm j).le)
          (Finset.mem_univ i)).trans he.le
      have hm0 : 0 ≤ m := fun i => (hm i).le
      exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, (m, v), ⟨⟨⟨hm0, hm1⟩, he⟩, hv⟩, hs.symm⟩
    · rintro ⟨k, ⟨m, v⟩, ⟨⟨⟨hm, _⟩, he⟩, hv⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype m (fun i => vector d (v i)) hm he
        (fun i => ⟨v i, hv i, rfl⟩) rfl
  rw [he]
  exact isCompact_iUnion fun k => combinations_compact d k.val

private lemma direction_mem (d : ℕ) (t : ℝ) : vector d (direction t) ∈ hull d := by
  apply subset_convexHull ℝ _
  exact ⟨direction t, by simp [direction, Complex.norm_exp], rfl⟩

private lemma vector_curve_continuous (d : ℕ) :
    Continuous (fun t => vector d (direction t)) := by
  apply (vector_continuous d).comp
  unfold direction
  fun_prop

/-- Any continuous nonnegative density of positive total mass gives
a point of the hull. A strict separator would contradict monotonicity
of the scalar integral. -/
theorem weighted_average_mem (d : ℕ) {w : ℝ → ℝ} (hw : Continuous w)
    (hn : ∀ t, 0 ≤ w t) {a : ℝ} (ha : 0 < a)
    (he : (∫ t in (0 : ℝ)..2 * π, w t) = a) :
    a⁻¹ • (∫ t in (0 : ℝ)..2 * π, w t • vector d (direction t)) ∈ hull d := by
  by_contra hx
  obtain ⟨f, c, hf, hsep⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) (isCompact_hull d).isClosed hx
  let g (t : ℝ) := w t • vector d (direction t)
  have hg : Continuous g := hw.smul (vector_curve_continuous d)
  have hm : (∫ t in (0 : ℝ)..2 * π, f (g t)) ≤ ∫ t in (0 : ℝ)..2 * π, w t * c := by
    apply intervalIntegral.integral_mono_on (by positivity)
      ((f.continuous.comp hg).intervalIntegrable _ _)
      ((hw.mul continuous_const).intervalIntegrable _ _)
    intro t _
    change f (w t • vector d (direction t)) ≤ w t * c
    rw [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hf _ (direction_mem d t)).le (hn t)
  rw [f.intervalIntegral_comp_comm (hg.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, he] at hm
  rw [map_smul, smul_eq_mul] at hsep
  exact hsep.not_ge ((inv_mul_le_iff₀ ha).mpr hm)

private lemma circle_in_disk {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    circleMap 0 r t ∈ Metric.ball (0 : ℂ) 1 :=
  Metric.sphere_subset_ball hr.2 (circleMap_mem_sphere 0 hr.1.le t)

private lemma weight_continuous {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : Continuous (weight p r) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hd := hp.differentiableAt (Metric.isOpen_ball.mem_nhds (circle_in_disk hr t))
  exact Complex.continuous_re.continuousAt.comp
    (hd.continuousAt.comp (continuous_circleMap 0 r).continuousAt)

/-- Multiplying the `k`th moment by `r^k` gives the average over a
circle of radius `r`. Coordinate evaluation is real-linear. -/
theorem radial_moments_mem_hull {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (h0 : (∫ t in (0 : ℝ)..2 * π, weight p r t) = 2 * π * (p 0).re)
    (hm : ∀ k : ℕ, 1 ≤ k →
      (∫ t in (0 : ℝ)..2 * π, (weight p r t : ℂ) * direction t ^ k) =
        (π : ℂ) * r ^ k * coeff k p) (d : ℕ) :
    (fun i : Fin d => (r : ℂ) ^ ((i : ℕ) + 1) * moments p d i) ∈ hull d := by
  have hp0 := hpos 0 (Metric.mem_ball_self zero_lt_one)
  have hw := weight_continuous hp hr
  have he : (fun i : Fin d => (r : ℂ) ^ ((i : ℕ) + 1) * moments p d i) =
      (2 * π * (p 0).re)⁻¹ • (∫ t in (0 : ℝ)..2 * π, weight p r t • vector d (direction t)) := by
    have hi : IntervalIntegrable (fun t => weight p r t • vector d (direction t))
        volume (0 : ℝ) (2 * π) := (hw.smul (vector_curve_continuous d)).intervalIntegrable _ _
    funext i
    have hproj := (ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℝ] ℂ).intervalIntegral_comp_comm hi
    simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, vector, Complex.real_smul] at hproj
    rw [Pi.smul_apply, Complex.real_smul, ← hproj, hm _ (Nat.succ_pos _), moments]
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hc := Complex.ofReal_ne_zero.mpr hp0.ne'
    push_cast
    field_simp
  rw [he]
  exact weighted_average_mem d hw
    (fun t => (hpos _ (circle_in_disk hr t)).le) (by positivity) h0

/-- The Fourier identities give all of the normalized moments at once
by passing to the limit `r → 1⁻` in the compact convex hull. -/
theorem moments_mem_hull {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re)
    (h0 : ∀ r ∈ Ioo (0 : ℝ) 1, (∫ t in (0 : ℝ)..2 * π, weight p r t) = 2 * π * (p 0).re)
    (hm : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k →
      (∫ t in (0 : ℝ)..2 * π, (weight p r t : ℂ) * direction t ^ k) =
        (π : ℂ) * r ^ k * coeff k p) (d : ℕ) :
    moments p d ∈ hull d := by
  let v (r : ℝ) : Fin d → ℂ := fun i => (r : ℂ) ^ ((i : ℕ) + 1) * moments p d i
  have hc : Continuous v := by
    unfold v
    fun_prop
  have hv : v 1 = moments p d := by
    funext i
    simp [v]
  have ht : Tendsto v (𝓝[<] (1 : ℝ)) (𝓝 (moments p d)) := by
    rw [← hv]
    exact tendsto_nhdsWithin_of_tendsto_nhds hc.continuousAt
  apply (isCompact_hull d).isClosed.mem_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  exact radial_moments_mem_hull hp hpos hr (h0 r hr) (hm r hr) d

end Krzyz.Jet
