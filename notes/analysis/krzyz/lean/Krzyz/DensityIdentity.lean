module

public import Krzyz.Representatives
public import Krzyz.Critical
public import Krzyz.HarmonicSeries
public import Krzyz.GraphSlit

/-!
# The density identity for all periodic translates of the slits

The pointwise density identity follows from the boundary
values of the slit branches. At each real point at most one translated
branch has nonzero imaginary part. This gives both the cancellation of
the full trace and a uniform bound for all its finite partial sums.
-/

open Set Filter Topology Complex MeasureTheory
open Krzyz.Slit (upper upper_open)
open Krzyz.HarmonicSeries
open scoped Classical
@[expose] public section
noncomputable section
namespace Krzyz.Phase.Graph.Reps

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n} (s : g.Reps)

/-- Choose the slit branch for the representative at the given node. -/
def slit (i : Fin N) : SlitData g (s.l i) (s.u i) (s.r i) i :=
  g.slitData (s.arc i) (s.node i)

/-- Real part of the derivative on the upper side of the slit. -/
def realTrace (i : Fin N) (x : ℝ) : ℝ := ((s.slit i).h₀ x).re

theorem integrable_realTrace (i : Fin N) : Integrable (s.realTrace i) :=
  (s.slit i).integrable.re

theorem realTrace_of_mem (i : Fin N) {x : ℝ} (hx : x ∈ s.pieces i) :
    s.realTrace i x = g.ρ x :=
  (s.slit i).h₀_re x hx

private lemma shifted_real (T : ℝ) (k : ℤ) (t : ℝ) :
    shifted T k t = ((t - k • T : ℝ) : ℂ) := by
  simp [shifted, zsmul_eq_mul]

private lemma shifted_trace_im (i : Fin N) (k : ℤ) (t : ℝ) :
    ((s.slit i).Z (shifted (period n) k t)).im =
      if t - k • period n ∈ s.pieces i then -(g.X₀ t).im else 0 := by
  have he : (g.X₀ (t - k • period n)).im = (g.X₀ t).im :=
    (g.X₀_im_periodic.zsmul k).sub_eq t
  rw [shifted_real, (s.slit i).im_trace, he]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- In the imaginary boundary sum there is at most one nonzero term.
When the height vanishes the choice of the index has no effect. -/
private lemma trace_support (t : ℝ) :
    ∃ (i : Fin N) (k : ℤ), ∀ j m,
      ((s.slit j).Z (shifted (period n) m t)).im =
        if m = k then (if j = i then -(g.X₀ t).im else 0) else 0 := by
  by_cases ht : 0 < (g.X₀ t).im
  · obtain ⟨⟨i, k⟩, h, hu⟩ := (s.positive_iff_existsUnique t).mp ht
    refine ⟨i, k, fun j m => ?_⟩
    rw [s.shifted_trace_im]
    by_cases hj : t - m • period n ∈ s.pieces j
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu (j, m) hj)
      simp only [ite_eq_left hj, ↓reduceIte]
    · rw [ite_eq_right hj]
      split
      · split
        · subst_vars
          exact (hj h).elim
        · rfl
      · rfl
  · have he : (g.X₀ t).im = 0 :=
      le_antisymm (not_lt.mp ht) (by rw [g.X₀_im]; exact g.nonneg _)
    refine ⟨⟨0, g.hN⟩, 0, fun j m => ?_⟩
    simp [s.shifted_trace_im, he]

/-- Cancellation of the imaginary boundary values on the entire real line. -/
theorem trace_cancellation (t : ℝ) :
    (g.X₀ t).im + ∑ i, ∑' k : ℤ, ((s.slit i).Z (shifted (period n) k t)).im = 0 := by
  obtain ⟨i, k, h⟩ := s.trace_support t
  simp [h]

private lemma partial_bound :
    ∃ B : ℝ, ∀ S : Finset ℤ, ∀ t : ℝ,
      |(partialSum (fun i => (s.slit i).Z) (period n) S t).im| ≤ B := by
  obtain ⟨B, hB⟩ := (g.per.isBounded_of_continuous (period_pos g.hn).ne' g.cont).exists_norm_le
  refine ⟨B, fun S t => ?_⟩
  have ht : |(g.X₀ t).im| ≤ B := by
    rw [g.X₀_im, ← Real.norm_eq_abs]
    exact hB _ (mem_range_self _)
  obtain ⟨i, k, h⟩ := s.trace_support t
  by_cases hk : k ∈ S
  · simpa [partialSum, HarmonicSeries.term, Complex.im_sum, h, hk] using ht
  · simpa [partialSum, HarmonicSeries.term, Complex.im_sum, h, hk] using
      (abs_nonneg _).trans ht

private lemma farBounds (i : Fin N) : Nonempty (FarBounds (s.slit i).Z) := by
  obtain ⟨C, R, hC, hR, hb⟩ := (s.slit i).bounds_with_deriv
  exact ⟨⟨C, R, hC, hR, fun q hq => (hb q hq).1, fun q hq => (hb q hq).2.2.1,
    fun q hq => (hb q hq).2.2.2⟩⟩

private lemma im_bound (i : Fin N) :
    ∃ C : ℝ, ∀ z ∈ upper, |((s.slit i).Z z).im| ≤ C := by
  obtain ⟨C, _, hc⟩ := (s.slit i).bounded
  exact ⟨C, fun z hz => (abs_im_le_norm _).trans (hc z (le_of_lt hz))⟩

private lemma shifted_deriv_limit {t : ℝ} (ht : t ∉ s.endpoints) (i : Fin N) (k : ℤ) :
    Tendsto (fun z => deriv (s.slit i).Z (shifted (period n) k z)) (𝓝[upper] (t : ℂ))
      (𝓝 ((s.slit i).h₀ (t - k • period n))) := by
  have hl : t - k • period n ≠ s.L i :=
    fun he => ht (Or.inl ⟨(i, k), (sub_eq_iff_eq_add.mp he).symm⟩)
  have hr : t - k • period n ≠ s.R i :=
    fun he => ht (Or.inr ⟨(i, k), (sub_eq_iff_eq_add.mp he).symm⟩)
  have hshift : Tendsto (shifted (period n) k) (𝓝[upper] (t : ℂ))
      (𝓝[upper] ((t - k • period n : ℝ) : ℂ)) := by
    rw [← shifted_real, tendsto_nhdsWithin_iff]
    refine ⟨((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [upper, shifted] using hz
  exact ((s.slit i).deriv_limit _ hl hr).comp hshift

private lemma extended_deriv_limit {X : ℂ → ℂ} (hX : IsPrimary a n X) {t : ℝ}
    (ht : deriv (Q a n) (g.X₀ t) ≠ 0) :
    Tendsto (deriv (Slit.extend X g.X₀)) (𝓝[upper] (t : ℂ)) (𝓝 (g.D t)) := by
  apply (g.derivative_limit hX ht).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have he : Slit.extend X g.X₀ =ᶠ[𝓝 z] X := by
    filter_upwards [upper_open.mem_nhds hz] with w hw using Slit.extend_of_mem _ _ hw
  exact he.deriv_eq.symm

private lemma extended_im_bound {X : ℂ → ℂ} (hX : IsPrimary a n X) :
    ∃ C : ℝ, ∀ z ∈ upper, |(Slit.extend X g.X₀ z - z).im| ≤ C := by
  obtain ⟨C, hC⟩ := g.displacement hX
  refine ⟨C, fun z hz => ?_⟩
  rw [Slit.extend_of_mem _ _ hz]
  exact (abs_im_le_norm _).trans (hC z hz)

/-- The pointwise identity off the critical values and the translated
endpoints, obtained by taking upper-side derivative limits. -/
theorem density_at {t : ℝ} (hreg : deriv (Q a n) (g.X₀ t) ≠ 0) (ht : t ∉ s.endpoints) :
    g.ρ t + ∑ i, ∑' k : ℤ, s.realTrace i (t - k • period n) = 1 := by
  obtain ⟨X, hX⟩ := primary a g.hn
  obtain ⟨B, hB⟩ := s.partial_bound
  refine periodic_derivative_boundary_real_of_farBounds (Slit.extend X g.X₀)
    (fun i => (s.slit i).Z) (period n) (period_pos g.hn)
    (Slit.diffContOnCl_extend hX.1 (g.X₀_approach hX)) (fun i => (s.slit i).diffContOnCl)
    (fun i => Classical.choice (s.farBounds i)) (extended_im_bound (g := g) hX) s.im_bound
    B hB ?_ t (g.D t) (fun i k => (s.slit i).h₀ (t - k • period n))
    (extended_deriv_limit hX hreg) (s.shifted_deriv_limit ht)
  intro x
  simpa only [Slit.extend_ofReal, sub_im, ofReal_im, sub_zero] using s.trace_cancellation x

/-- Equation (3) on the real line. The exceptional set is countable. -/
theorem density :
    ∀ᵐ x : ℝ, g.ρ x + ∑ i, ∑' k : ℤ, s.realTrace i (x - k • period n) = 1 := by
  filter_upwards [g.countable_critical.ae_notMem volume, s.countable_endpoints.ae_notMem volume]
    with t hc ht
  exact s.density_at hc ht

/-- The countable exceptional sets coincide. In a pole gap the right
endpoint of the left arc and the left endpoint of the right arc bracket
every zero of the height. A third, distinct zero of the slope in this
gap would contradict strict convexity. -/
theorem mem_endpoints_iff_critical (t : ℝ) :
    t ∈ s.endpoints ↔ deriv (Q a n) (g.X₀ t) = 0 := by
  constructor
  · intro ht
    have he := g.X₀_real (s.zero_of_mem_endpoints ht)
    have hr := g.X₀_regular t
    rw [he] at hr ⊢
    have hs : realSlope a n (g.χ.symm t) = 0 := by
      obtain ⟨l, u, r, ha, h⟩ := (s.mem_endpoints_iff t).mp ht
      rcases h with hl | hr
      · rw [hl, g.χ.symm_apply_apply]
        exact g.endpoint_slope ha (by simp)
      · rw [hr, g.χ.symm_apply_apply]
        exact g.endpoint_slope ha (by simp)
    rw [deriv_Q_eq_realSlope a g.hn hr, hs]
    simp
  · intro hc
    let x := g.χ.symm t
    have hz : g.w x = 0 := by
      rw [show x = g.χ.symm t from rfl, ← g.X₀_im, g.critical_real hc, ofReal_im]
    have hx : RegularAt a n x := ((g.inactive x).mp hz).1
    have hs : realSlope a n x = 0 := by
      have hn : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt g.hn
      rw [g.critical_real hc, deriv_Q_eq_realSlope a g.hn hx] at hc
      simpa [hn] using hc
    obtain ⟨u, v, hgap, hux, hxv⟩ := exists_gap a g.hn g.hN hx
    obtain ⟨p, r, ha⟩ := g.arc_at hgap.2.1
    obtain ⟨l, q, hb⟩ := g.arc_at hgap.2.2.1
    have hr : r ≤ x := le_of_not_gt fun h => (ha.positive x ⟨ha.left.trans hux, h⟩).ne' hz
    have hl : x ≤ l := le_of_not_gt fun h => (hb.positive x ⟨h, hxv.trans hb.right⟩).ne' hz
    have hf := strictConvexOn_realSlope a g.hn g.hN (convex_Ioo u v) hgap.2.2.2
    have he : x = r ∨ x = l := by
      rcases strictConvex_zeros hf ⟨hux, hxv⟩ ⟨ha.right, hr.trans_lt hxv⟩
        ⟨hux.trans_le hl, hb.left⟩ hs (g.endpoint_slope ha (by simp))
        (g.endpoint_slope hb (by simp)) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl (le_antisymm (hl.trans h.ge) hr)
    have ht : t = g.χ x := (g.χ.apply_symm_apply t).symm
    apply (s.mem_endpoints_iff t).mpr
    rcases he with h | h
    · exact ⟨p, u, r, ha, Or.inr (ht.trans (congrArg g.χ h))⟩
    · exact ⟨l, v, q, hb, Or.inl (ht.trans (congrArg g.χ h))⟩

/-- The pointwise version of (3) requires exclusion of the endpoints alone. -/
theorem density_of_notMem_endpoints {t : ℝ} (ht : t ∉ s.endpoints) :
    g.ρ t + ∑ i, ∑' k : ℤ, s.realTrace i (t - k • period n) = 1 :=
  s.density_at (fun h => ht ((s.mem_endpoints_iff_critical t).mpr h)) ht

end Krzyz.Phase.Graph.Reps
