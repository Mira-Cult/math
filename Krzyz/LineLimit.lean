module

public import Krzyz.Boundary
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Boundary integrals as limits of horizontal lines

An upper half-plane function may have finitely many boundary singularities
of order strictly less than one on the interval under consideration. We
control all sufficiently low horizontal lines by one integrable function.
A separate quadratic decay hypothesis permits integration over the whole
line. No holomorphy or regularity at the exceptional points is required.
-/

open Set Filter Topology Bornology Asymptotics MeasureTheory Complex
open scoped Interval
@[expose] public section
noncomputable section
namespace Krzyz.Slit

variable {E : Type*} [NormedAddCommGroup E] {F : ℂ → E} {f : ℝ → E}

namespace LineLimit

private lemma mem_upper (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (x : ℂ) + y * I ∈ upper := by
  simpa [upper] using hy

private lemma tends (x : ℝ) :
    Tendsto (fun y : ℝ => (x : ℂ) + y * I) (𝓝[>] 0) (𝓝[upper] ↑x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun y : ℝ => (x : ℂ) + y * I) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  · exact eventually_mem_nhdsWithin.mono fun y hy => mem_upper x hy

private lemma meas (hF : ContinuousOn F upper) (μ : Measure ℝ) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, AEStronglyMeasurable (fun t : ℝ => F (t + y * I)) μ := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hc : Continuous (fun t : ℝ => (t : ℂ) + y * I) := by fun_prop
  exact (hF.comp_continuous hc (fun t => mem_upper t hy)).aestronglyMeasurable

/-- A bound integrable on the full real line, required to dominate the
horizontal values only on s. Local bounds can then be added. -/
private def Dominated (F : ℂ → E) (s : Set ℝ) : Prop :=
  ∃ B : ℝ → ℝ, Integrable B ∧ (∀ t, 0 ≤ B t) ∧
    ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ᵐ t : ℝ, t ∈ s → ‖F (t + y * I)‖ ≤ B t

private lemma Dominated.mono {s t : Set ℝ} (h : Dominated F t) (hst : s ⊆ t) :
    Dominated F s := by
  obtain ⟨B, hi, hn, hb⟩ := h
  exact ⟨B, hi, hn, hb.mono fun _ h => h.mono fun _ ht hs => ht (hst hs)⟩

private lemma Dominated.union {s t : Set ℝ} (hs : Dominated F s) (ht : Dominated F t) :
    Dominated F (s ∪ t) := by
  obtain ⟨B, hi, hn, hb⟩ := hs
  obtain ⟨C, hj, hm, hc⟩ := ht
  refine ⟨fun t => B t + C t, hi.add hj, fun t => add_nonneg (hn t) (hm t), ?_⟩
  filter_upwards [hb, hc] with y hy hy'
  filter_upwards [hy, hy'] with t ht ht'
  rintro (hs | hu)
  · exact (ht hs).trans (le_add_of_nonneg_right (hm _))
  · exact (ht' hu).trans (le_add_of_nonneg_left (hn _))

/-- Local integrability of the absolute real power. Taking a complex power
and then its norm handles both signs of t - x. -/
private lemma integrable_power (x : ℝ) {a : ℝ} (ha : -1 < a) :
    Integrable ((Icc (-1 + x) (1 + x)).indicator (fun t => |t - x| ^ a)) := by
  have hc := intervalIntegral.intervalIntegrable_cpow' (a := -1) (b := 1)
    (r := (a : ℂ)) (by simpa using ha)
  have hr : IntervalIntegrable (fun t : ℝ => |t - x| ^ a) volume (-1 + x) (1 + x) := by
    simpa only [Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs] using
      (hc.comp_sub_right x).norm
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hr)

/-- On a small rectangle above x the horizontal distance gives the
majorant for a nonpositive power. A positive power is bounded by one. -/
private lemma dominated_near {x a : ℝ} (ha : -1 < a)
    (h : F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a)) :
    ∃ s ∈ 𝓝 x, Dominated F s := by
  obtain ⟨C, hC, hb⟩ := h.exists_nonneg
  have hb' : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ upper →
      ‖F z‖ ≤ C * ‖z - x‖ ^ a ∧ ‖z - x‖ ≤ 1 := by
    filter_upwards [eventually_nhdsWithin_iff.mp hb.bound,
      Metric.ball_mem_nhds (x : ℂ) zero_lt_one] with z hz hm
    intro hu
    have hle := hz hu
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hle
    exact ⟨hle, by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hm).le⟩
  let p (q : ℝ × ℝ) := (q.1 : ℂ) + q.2 * I
  have hc : Continuous p := by unfold p; fun_prop
  have ht : Tendsto p (𝓝 (x, 0)) (𝓝 (x : ℂ)) := by
    simpa [p] using hc.tendsto (x, 0)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (ht.eventually hb')
  let J := Icc (-1 + x) (1 + x)
  have hJ : J ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  let B := J.indicator (fun t => |t - x| ^ min a 0)
  have hB : Integrable B := integrable_power x (lt_min ha (by norm_num))
  have hB₀ : ∀ t, 0 ≤ B t :=
    Set.indicator_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨U ∩ J, inter_mem hU hJ, fun t => C * B t, hB.const_mul C,
    fun t => mul_nonneg hC (hB₀ t), ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hV, self_mem_nhdsWithin] with y hy hy'
  have hae : ∀ᵐ t : ℝ, t ≠ x := by simp [ae_iff]
  filter_upwards [hae] with t ht'
  rintro ⟨htU, htJ⟩
  have hz : p (t, y) ∈ upper := mem_upper t hy'
  obtain ⟨hF, hnorm⟩ := hUV (a := (t, y)) ⟨htU, hy⟩ hz
  change ‖F (p (t, y))‖ ≤ C * J.indicator _ t
  rw [Set.indicator_of_mem htJ]
  refine hF.trans (mul_le_mul_of_nonneg_left ?_ hC)
  rcases le_total a 0 with hneg | hpos
  · rw [min_eq_left hneg]
    have hle : |t - x| ≤ ‖p (t, y) - x‖ := by
      simpa [p] using Complex.abs_re_le_norm (p (t, y) - x)
    exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr ht')) hle hneg
  · rw [min_eq_right hpos, Real.rpow_zero]
    exact Real.rpow_le_one (norm_nonneg _) hnorm hpos

private lemma dominated_compact {K : Set ℝ} (hK : IsCompact K) (S : Finset ℝ)
    (hlim : ∀ x ∈ K, x ∉ S → Tendsto F (𝓝[upper] (x : ℂ)) (𝓝 (f x)))
    (hex : ∀ x ∈ K, x ∈ S → ∃ a : ℝ, -1 < a ∧
      F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a)) : Dominated F K := by
  apply hK.induction_on (p := Dominated F)
  · exact ⟨fun _ => 0, by simp, fun _ => le_rfl, by simp⟩
  · exact fun _ _ hst ht => ht.mono hst
  · exact fun _ _ hs ht => hs.union ht
  · intro x hx
    have hb : ∃ a : ℝ, -1 < a ∧ F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a) := by
      by_cases h : x ∈ S
      · exact hex x hx h
      · exact ⟨0, by norm_num, by simpa using (hlim x hx h).isBigO_one ℝ⟩
    obtain ⟨a, ha, hb⟩ := hb
    obtain ⟨s, hs, hd⟩ := dominated_near ha hb
    exact ⟨s, mem_nhdsWithin_of_mem_nhds hs, hd⟩

/-- The far part of every horizontal line admits the same Cauchy kernel
majorant. The norm of the complex point is at least the horizontal norm. -/
private lemma dominated_tail
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    ∃ R : ℝ, Dominated F (Icc (-R) R)ᶜ := by
  obtain ⟨C, hC, hb⟩ := hdecay.exists_nonneg
  obtain ⟨s, -, hs⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    (eventually_inf_principal.mp hb.bound)
  let R := max s 1
  refine ⟨R, fun t => (C * 2) * (1 + t ^ 2)⁻¹,
    integrable_inv_one_add_sq.const_mul (C * 2), fun t => by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  apply Eventually.of_forall
  intro t ht
  have hR : R < |t| := lt_of_not_ge (fun h => ht (abs_le.mp h))
  let z := (t : ℂ) + y * I
  have htz : |t| ≤ ‖z‖ := by simpa [z] using Complex.abs_re_le_norm z
  have hzs : s ≤ ‖z‖ := (le_max_left _ _).trans (hR.le.trans htz)
  have hz1 : 1 < ‖z‖ := (le_max_right _ _).trans_lt (hR.trans_le htz)
  have hz0 : 0 < ‖z‖ ^ 2 := pow_pos (zero_lt_one.trans hz1) _
  have hb' := hs (x := z) hzs (mem_upper t hy)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (‖z‖ ^ 2)⁻¹)] at hb'
  apply hb'.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  have hsq : t ^ 2 ≤ ‖z‖ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) htz 2
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hz0 (by positivity)]
  nlinarith

variable [NormedSpace ℝ E]

/-- Dominated convergence for the restricted Lebesgue measure. A single
sequence of good heights also verifies integrability of the limit itself. -/
private lemma apply_dct {K : Set ℝ} (hK : MeasurableSet K) (hD : Dominated F K)
    (hF : ContinuousOn F upper) (S : Finset ℝ)
    (hlim : ∀ x ∈ K, x ∉ S → Tendsto F (𝓝[upper] (x : ℂ)) (𝓝 (f x))) :
    IntegrableOn f K ∧ Tendsto (fun y : ℝ => ∫ t in K, F (t + y * I)) (𝓝[>] 0)
      (𝓝 (∫ t in K, f t)) := by
  obtain ⟨B, hi, -, hb⟩ := hD
  let G (y t : ℝ) := F (t + y * I)
  have hmeas : ∀ᶠ y in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G y) (volume.restrict K) :=
    meas hF _
  have hbound : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂volume.restrict K, ‖G y t‖ ≤ B t :=
    hb.mono fun _ h => (ae_restrict_iff' hK).mpr h
  have hpoint : ∀ᵐ t ∂volume.restrict K,
      Tendsto (fun y => G y t) (𝓝[>] 0) (𝓝 (f t)) := by
    have hae : ∀ᵐ t : ℝ, t ∉ S := by simpa [ae_iff] using S.measure_zero volume
    apply (ae_restrict_iff' hK).mpr
    exact hae.mono fun t ht htk => (hlim t htk ht).comp (tends t)
  have hi' : Integrable B (volume.restrict K) := hi.integrableOn
  refine ⟨?_, tendsto_integral_filter_of_dominated_convergence B hmeas hbound hi' hpoint⟩
  obtain ⟨u, hu, hall⟩ := exists_seq_forall_of_frequently (hmeas.and hbound).frequently
  have hseq : ∀ᵐ t ∂volume.restrict K, Tendsto (fun n => G (u n) t) atTop (𝓝 (f t)) :=
    hpoint.mono fun _ h => h.comp hu
  exact ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hall n).1) hseq,
    hasFiniteIntegral_of_dominated_convergence hi'.hasFiniteIntegral (fun n => (hall n).2) hseq⟩

end LineLimit

open LineLimit

variable [NormedSpace ℝ E]

/-- The boundary function is integrable on an arbitrary compact interval,
and the oriented integrals on horizontal translates converge to its integral.
The boundary and growth hypotheses are local to the unordered interval.
In particular this applies to a single period of a periodic function. -/
theorem line_limit_interval (hF : ContinuousOn F upper) (S : Finset ℝ) (c d : ℝ)
    (hlim : ∀ x ∈ uIcc c d, x ∉ S → Tendsto F (𝓝[upper] (x : ℂ)) (𝓝 (f x)))
    (hex : ∀ x ∈ uIcc c d, x ∈ S → ∃ a : ℝ, -1 < a ∧
      F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a)) :
    IntervalIntegrable f volume c d ∧
      Tendsto (fun y : ℝ => ∫ t in c..d, F (t + y * I)) (𝓝[>] 0)
        (𝓝 (∫ t in c..d, f t)) := by
  have hd := dominated_compact isCompact_uIcc S hlim hex
  obtain ⟨hi, ht⟩ := apply_dct measurableSet_uIoc (hd.mono uIoc_subset_uIcc) hF S
    (fun x hx => hlim x (uIoc_subset_uIcc hx))
  refine ⟨intervalIntegrable_iff.mpr hi, ?_⟩
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact tendsto_const_nhds.smul ht

/-- With quadratic decay at infinity in the upper half-plane, the boundary
function is integrable on the whole line and its integral is the limit of
the horizontal integrals. The values assigned to f on S are arbitrary. -/
theorem line_limit (hF : ContinuousOn F upper) (S : Finset ℝ)
    (hlim : ∀ x : ℝ, x ∉ S → Tendsto F (𝓝[upper] (x : ℂ)) (𝓝 (f x)))
    (hex : ∀ x ∈ S, ∃ a : ℝ, -1 < a ∧
      F =O[𝓝[upper] (x : ℂ)] (fun z => ‖z - x‖ ^ a))
    (hdecay : F =O[cobounded ℂ ⊓ 𝓟 upper] (fun z : ℂ => (‖z‖ ^ 2)⁻¹)) :
    Integrable f ∧
      Tendsto (fun y : ℝ => ∫ t : ℝ, F (t + y * I)) (𝓝[>] 0) (𝓝 (∫ t, f t)) := by
  obtain ⟨R, htail⟩ := dominated_tail hdecay
  have hmid : Dominated F (Icc (-R) R) := dominated_compact isCompact_Icc S
    (fun x _ => hlim x) (fun x _ => hex x)
  have hall : Dominated F univ := by simpa using hmid.union htail
  simpa only [IntegrableOn, Measure.restrict_univ] using
    apply_dct MeasurableSet.univ hall hF S (fun x _ => hlim x)

end Krzyz.Slit
