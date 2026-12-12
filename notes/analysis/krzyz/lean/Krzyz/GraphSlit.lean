module

public import Krzyz.Graph
public import Krzyz.GraphBoundary
public import Krzyz.Extend
public import Krzyz.SlitGrowth
public import Krzyz.Traces
public import Krzyz.Germs
public import Krzyz.Hilbert
public import Krzyz.HalfPlane

/-!
# The slit branch attached to a positive component

The inverse is defined on the complement of the closed image interval
and extended to that interval by the conjugate of the primary boundary
value. We use these prescribed values only from the upper half-plane.
The derivative has a separate boundary representative.
-/

open Set Filter Topology Bornology Asymptotics Complex ComplexConjugate MeasureTheory
open Krzyz.Slit (upper)
@[expose] public section
noncomputable section
namespace Krzyz.Phase.Graph

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {j : Fin N} {l u r t : ℝ}

/-- The analytic inverse off a slit, with its upper-side boundary values
on the slit. The endpoints l, r are in the original graph coordinate. -/
structure SlitData (g : Graph a n) (l u r : ℝ) (j : Fin N) where
  arc : Arc a n g.w l u r
  pole : a.node j * lift n u = 1
  Z : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ Z (Slit.target (g.χ l) (g.χ r))
  inverse : Slit.IsInverse (g.lensData arc pole).onePole.quotient Z (g.χ l) (g.χ r)
  boundary : ∀ t ∈ Icc (g.χ l) (g.χ r), Z t = conj (g.X₀ t)

/-- Choose a branch on the open target and prescribe its values on the
slit. The patch preserves the analytic germ at every point of the target. -/
def slitData (g : Graph a n) (h : Arc a n g.w l u r) (hj : a.node j * lift n u = 1) :
    SlitData g l u r j := by
  classical
  let T := Slit.target (g.χ l) (g.χ r)
  let Y := (g.lensData h hj).geometry.branch.choose
  have ha : AnalyticOnNhd ℂ Y T := (g.lensData h hj).geometry.branch.choose_spec.1
  have hi : Slit.IsInverse (g.lensData h hj).onePole.quotient Y (g.χ l) (g.χ r) :=
    (g.lensData h hj).geometry.branch.choose_spec.2
  let Z (z : ℂ) := if z ∈ T then Y z else conj (g.X₀ z.re)
  have heq (z : ℂ) (hz : z ∈ T) : Z z = Y z := ite_eq_left hz
  refine ⟨h, hj, Z, ?_, ?_, ?_⟩
  · intro z hz
    apply (ha z hz).congr
    filter_upwards [(Slit.isOpen _ _).mem_nhds hz] with q hq using (heq q hq).symm
  · intro z hz
    rw [heq z hz]
    exact hi z hz
  · intro x hx
    have hx' : (x : ℂ) ∉ T := by
      rw [Slit.mem_target, ofReal_im, ofReal_re]
      exact fun h => h.elim (fun he => he rfl) (fun h => h.elim hx.1.not_gt hx.2.not_gt)
    exact ite_eq_right hx'

namespace SlitData

variable {g : Graph a n} (s : SlitData g l u r j)

/-- The upper-side value of the slit branch. -/
def Z₀ (t : ℝ) : ℂ := s.Z t

include s in
lemma order : g.χ l < g.χ r := g.χ.strictMono (s.arc.left.trans s.arc.right)

lemma solves (q : ℂ) (hq : q ∈ Slit.target (g.χ l) (g.χ r)) :
    (g.lensData s.arc s.pole).onePole.quotient.Solves q (s.Z q) :=
  (s.inverse q hq).1

private lemma upper_subset (L R : ℝ) : upper ⊆ Slit.target L R :=
  fun _ hz => Slit.mem_target.mpr (Or.inl (ne_of_gt hz))

lemma analytic_upper : AnalyticOnNhd ℂ s.Z upper := s.analytic.mono (upper_subset _ _)

lemma analytic_deriv : AnalyticOnNhd ℂ (deriv s.Z) upper :=
  fun q hq => (s.analytic_upper q hq).deriv

private lemma mem_target_of_outside (ht : t ∈ Average.outside (g.χ l) (g.χ r)) :
    (t : ℂ) ∈ Slit.target (g.χ l) (g.χ r) :=
  Slit.mem_target.mpr (Or.inr ht)

private lemma solves_conj (q z : ℂ)
    (hz : (g.lensData s.arc s.pole).onePole.quotient.Solves q z) :
    (g.lensData s.arc s.pole).onePole.quotient.Solves (conj q) (conj z) := by
  let p := (g.lensData s.arc s.pole).onePole.quotient
  have hm : z ∈ lens g.w l r := hz.1
  have hc : conj z ∈ lens g.w l r :=
    ⟨hm.1, by simpa only [conj_im, abs_neg, conj_re] using hm.2⟩
  have hne : p.D (conj z) ≠ 0 := by
    change conj z - (u : ℂ) ≠ 0
    have he : z - (u : ℂ) ≠ 0 := p.den_ne hz
    simpa only [map_sub, conj_ofReal] using ((map_ne_zero (conj : ℂ →+* ℂ)).mpr he)
  refine ⟨hc, (div_eq_iff hne).mp ?_⟩
  change (g.lensData s.arc s.pole).onePole.quotient.Q (conj z) = conj q
  rw [OnePole.reflection, QuotientOn.value _ hz]

theorem real_outside (t : ℝ) (ht : t ∈ Average.outside (g.χ l) (g.χ r)) :
    (s.Z t).im = 0 ∧ (deriv s.Z t).im = 0 :=
  Slit.real_outside s.inverse s.solves_conj (mem_target_of_outside ht)

/-- Boundary derivative. At the two endpoints its assigned values do not
enter the integrals. -/
def h₀ (t : ℝ) : ℂ :=
  if t ∈ Ioo (g.χ l) (g.χ r) then conj (g.D t) else deriv s.Z t

lemma h₀_re (t : ℝ) (ht : t ∈ Ioo (g.χ l) (g.χ r)) : (s.h₀ t).re = g.ρ t := by
  rw [h₀, ite_eq_left ht, conj_re, ρ]

lemma h₀_exterior (t : ℝ) (ht : t ∈ Average.outside (g.χ l) (g.χ r)) :
    AnalyticAt ℂ (deriv s.Z) (t : ℂ) ∧ deriv s.Z t = s.h₀ t := by
  have hn : t ∉ Ioo (g.χ l) (g.χ r) :=
    fun h => ht.elim h.1.not_gt h.2.not_gt
  exact ⟨(s.analytic _ (mem_target_of_outside ht)).deriv, (ite_eq_right hn).symm⟩

lemma h₀_real (t : ℝ) (ht : t ∈ Average.outside (g.χ l) (g.χ r)) : (s.h₀ t).im = 0 := by
  rw [← (s.h₀_exterior t ht).2]
  exact (s.real_outside t ht).2

private lemma inside (ht : t ∈ Ioo (g.χ l) (g.χ r)) : g.χ.symm t ∈ Ioo l r := by
  simpa using And.intro (g.χ.symm.strictMono ht.1) (g.χ.symm.strictMono ht.2)

/-- Equation (2) at an interior point of the slit. The derivative of
the primary branch at this regular boundary value identifies the
derivative supplied by local continuation. -/
theorem traces (ht : t ∈ Ioo (g.χ l) (g.χ r)) :
    Tendsto s.Z (𝓝[upper] (t : ℂ)) (𝓝 (conj (g.X₀ t))) ∧
    Tendsto (deriv s.Z) (𝓝[upper] (t : ℂ)) (𝓝 (conj (g.D t))) := by
  have hx := inside ht
  have hpos : 0 < (g.X₀ t).im := by rw [g.X₀_im]; exact s.arc.positive _ hx
  obtain ⟨X, hX⟩ := primary a g.hn
  obtain ⟨D, -, -, hd, hz, hdz⟩ := (g.lensData s.arc s.pole).onePole.traces hX s.inverse
    (z := g.X₀ t) hpos (g.X₀_value t) ((g.lensData s.arc s.pole).side hx)
  let : NeBot (𝓝[upper] (t : ℂ)) := mem_closure_iff_nhdsWithin_neBot.mp (HalfPlane.real_mem _)
  have he : D = g.D t := tendsto_nhds_unique hd (g.derivative_limit hX (g.regular_above hpos))
  exact ⟨hz, he ▸ hdz⟩

/-- At a source endpoint the quotient is regular as a function, but
its first derivative vanishes. The full estimate holds off the slit. -/
theorem endpoint_bounds {x : ℝ} (hx : x ∈ ({l,r} : Set ℝ)) :
    (fun z => s.Z z - (x : ℂ)) =O[𝓝[Slit.target (g.χ l) (g.χ r)] (g.χ x : ℂ)]
      (fun z => ‖z - g.χ x‖ ^ (1 / 3 : ℝ)) ∧
    deriv s.Z =O[𝓝[Slit.target (g.χ l) (g.χ r)] (g.χ x : ℂ)]
      (fun z => ‖z - g.χ x‖ ^ (-2 / 3 : ℝ)) := by
  have hg := (g.lensData s.arc s.pole).geometry
  have h := hg.bounds s.analytic s.solves hx (g.contact s.arc s.pole hx)
  have he : (g.lensData s.arc s.pole).onePole.quotient.Q x = (g.χ x : ℂ) := by
    rcases hx with rfl | hx
    · exact hg.atLeft
    obtain rfl : x = r := hx
    exact hg.atRight
  rwa [he] at h

lemma left_bound :
    deriv s.Z =O[𝓝[upper] (g.χ l : ℂ)] (fun z => ‖z - g.χ l‖ ^ (-2 / 3 : ℝ)) :=
  (s.endpoint_bounds (x := l) (by simp)).2.mono (nhdsWithin_mono _ (upper_subset _ _))

lemma right_bound :
    deriv s.Z =O[𝓝[upper] (g.χ r : ℂ)] (fun z => ‖z - g.χ r‖ ^ (-2 / 3 : ℝ)) :=
  (s.endpoint_bounds (x := r) (by simp)).2.mono (nhdsWithin_mono _ (upper_subset _ _))

lemma endpoint {x : ℝ} (hx : x ∈ ({l, r} : Set ℝ)) : s.Z (g.χ x) = (x : ℂ) := by
  have hh : g.χ x ∈ Icc (g.χ l) (g.χ r) ∧ g.w x = 0 := by
    rcases hx with rfl | hx
    · exact ⟨⟨le_rfl, s.order.le⟩, s.arc.zeroLeft⟩
    obtain rfl : x = r := hx
    exact ⟨⟨s.order.le, le_rfl⟩, s.arc.zeroRight⟩
  rw [s.boundary _ hh.1]
  simp [X₀, graphPoint, hh.2]

lemma endpoint_limit {x : ℝ} (hx : x ∈ ({l, r} : Set ℝ)) :
    Tendsto s.Z (𝓝[upper] (g.χ x : ℂ)) (𝓝 (s.Z (g.χ x))) := by
  rw [s.endpoint hx, ← tendsto_sub_nhds_zero_iff]
  apply ((s.endpoint_bounds hx).1.mono (nhdsWithin_mono _ (upper_subset _ _))).trans_tendsto
  have hc : Continuous (fun z : ℂ => ‖z - (g.χ x : ℂ)‖ ^ (1 / 3 : ℝ)) :=
    (continuous_id.sub continuous_const).norm.rpow_const (fun _ => Or.inr (by norm_num))
  simpa [Real.zero_rpow] using
    (hc.tendsto (g.χ x : ℂ)).mono_left (nhdsWithin_le_nhds (s := upper))

theorem limit (t : ℝ) : Tendsto s.Z (𝓝[upper] (t : ℂ)) (𝓝 (s.Z₀ t)) := by
  by_cases ht : t ∈ Average.outside (g.χ l) (g.χ r)
  · exact (s.analytic _ (mem_target_of_outside ht)).continuousAt.continuousWithinAt
  change ¬ (t < g.χ l ∨ g.χ r < t) at ht
  rw [not_or, not_lt, not_lt] at ht
  rcases ht.1.eq_or_lt with he | hl
  · subst t
    exact s.endpoint_limit (x := l) (by simp)
  rcases ht.2.eq_or_lt with he | hr
  · subst t
    exact s.endpoint_limit (x := r) (by simp)
  rw [Z₀, s.boundary _ ht]
  exact (s.traces ⟨hl, hr⟩).1

theorem deriv_limit (t : ℝ) (hl : t ≠ g.χ l) (hr : t ≠ g.χ r) :
    Tendsto (deriv s.Z) (𝓝[upper] (t : ℂ)) (𝓝 (s.h₀ t)) := by
  by_cases ht : t ∈ Average.outside (g.χ l) (g.χ r)
  · obtain ⟨ha, he⟩ := s.h₀_exterior t ht
    rw [← he]
    exact ha.continuousAt.continuousWithinAt
  change ¬ (t < g.χ l ∨ g.χ r < t) at ht
  rw [not_or, not_lt, not_lt] at ht
  have ho : t ∈ Ioo (g.χ l) (g.χ r) := ⟨ht.1.lt_of_ne hl.symm, ht.2.lt_of_ne hr⟩
  rw [h₀, ite_eq_left ho]
  exact (s.traces ho).2

theorem continuous_closure : ContinuousOn s.Z (closure upper) := by
  apply (Slit.continuousOn_extend s.analytic_upper.continuousOn s.limit).congr
  intro z hz
  by_cases hu : z ∈ upper
  · exact (Slit.extend_of_mem s.Z s.Z₀ hu).symm
  rw [upper, closure_setOfPred_lt_im] at hz
  have he : z = (z.re : ℂ) := Complex.ext rfl (le_antisymm (le_of_not_gt hu) hz)
  rw [he, Slit.extend_ofReal]
  rfl

theorem continuous : ContinuousOn s.Z {z : ℂ | 0 ≤ z.im} := by
  simpa only [upper, closure_setOfPred_lt_im] using s.continuous_closure

theorem diffContOnCl : DiffContOnCl ℂ s.Z upper :=
  ⟨s.analytic_upper.differentiableOn, s.continuous_closure⟩

theorem continuous_trace : Continuous s.Z₀ := Slit.continuous_trace s.analytic_upper s.limit

theorem hasDerivAt_trace (hl : t ≠ g.χ l) (hr : t ≠ g.χ r) :
    HasDerivAt s.Z₀ (s.h₀ t) t :=
  Slit.hasDerivAt_trace s.analytic_upper s.limit t (s.deriv_limit t hl hr)

/-- Conjugate analytic continuations for the two branches over the
open interval, as used in the equality case. -/
theorem germs {X : ℂ → ℂ} (hX : IsPrimary a n X) (ht : t ∈ Ioo (g.χ l) (g.χ r)) :
    ConjugateGerms X s.Z t := by
  have hx := inside ht
  have hpos : 0 < (g.X₀ t).im := by rw [g.X₀_im]; exact s.arc.positive _ hx
  exact (g.lensData s.arc s.pole).onePole.germs hX s.inverse
    (z := g.X₀ t) hpos (g.X₀_value t) ((g.lensData s.arc s.pole).side hx)

lemma im_real_outside (t : ℝ) (ht : t ∈ Average.outside (g.χ l) (g.χ r)) :
    (s.Z t).im = 0 := (s.real_outside t ht).1

/-- In the translated boundary sum an endpoint contributes zero, including
when two adjacent slits meet there. -/
theorem im_trace (t : ℝ) :
    (s.Z t).im = if t ∈ Ioo (g.χ l) (g.χ r) then -(g.X₀ t).im else 0 := by
  by_cases ht : t ∈ Ioo (g.χ l) (g.χ r)
  · rw [ite_eq_left ht, s.boundary t (Ioo_subset_Icc_self ht), conj_im]
  rw [ite_eq_right ht]
  by_cases ho : t ∈ Average.outside (g.χ l) (g.χ r)
  · exact s.im_real_outside t ho
  change ¬ (t < g.χ l ∨ g.χ r < t) at ho
  rw [not_or, not_lt, not_lt] at ho
  rcases ho.1.eq_or_lt with he | hl
  · subst t
    rw [s.endpoint (x := l) (by simp), ofReal_im]
  have he := ho.2.eq_of_not_lt (fun hr => ht ⟨hl, hr⟩)
  rw [he, s.endpoint (x := r) (by simp), ofReal_im]

lemma neg_im (t : ℝ) (ht : t ∈ Ioo (g.χ l) (g.χ r)) : (s.Z t).im < 0 := by
  rw [s.im_trace, ite_eq_left ht, neg_lt_zero, g.X₀_im]
  exact s.arc.positive _ (inside ht)

lemma im_nonpos (t : ℝ) : (s.Z t).im ≤ 0 := by
  by_cases ht : t ∈ Ioo (g.χ l) (g.χ r)
  · exact (s.neg_im t ht).le
  rw [s.im_trace, ite_eq_right ht]

theorem neg_im_upper {q : ℂ} (hq : q ∈ upper) : (s.Z q).im < 0 := by
  have hs := s.solves q (upper_subset _ _ hq)
  have hm : s.Z q ∈ lens g.w l r := hs.1
  have hne : s.Z q ≠ (u : ℂ) :=
    sub_ne_zero.mp ((g.lensData s.arc s.pole).onePole.quotient.den_ne hs)
  have he : Q a n (s.Z q) = q :=
    ((g.lensData s.arc s.pole).onePole.value hne).symm.trans
      ((g.lensData s.arc s.pole).onePole.quotient.value hs)
  have hp : 0 < (Q a n (s.Z q)).im := he.symm ▸ (show 0 < q.im from hq)
  rcases lt_trichotomy (s.Z q).im 0 with hn | hz | hpos
  · exact hn
  · have hi : (Q a n (s.Z q)).im = 0 := by
      apply conj_eq_iff_im.mp
      rw [← conj_Q, conj_eq_iff_im.mpr hz]
    exact (hp.ne' hi).elim
  · exact (((le_abs_self _).trans hm.2).not_gt ((g.sign _ hpos).1.mp hp)).elim

theorem bounded : ∃ B > 0, ∀ q : ℂ, 0 ≤ q.im → ‖s.Z q‖ ≤ B :=
  Slit.bounded_closed_upper s.solves s.continuous

theorem expansion :
    (fun q => s.Z q - (u : ℂ) - 2 * n * (a.mass j : ℂ) / q) =O[cobounded ℂ]
      (fun q : ℂ => (‖q‖ ^ 2)⁻¹) :=
  (g.lensData s.arc s.pole).onePole.expansion s.solves

theorem derivative_decay :
    deriv s.Z =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹) :=
  (g.lensData s.arc s.pole).onePole.derivative_decay s.analytic s.solves

theorem bounds_with_deriv :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ q : ℂ, R ≤ ‖q‖ →
      DifferentiableAt ℂ s.Z q ∧
      ‖s.Z q - (u : ℂ) - ((2 * n * a.mass j : ℝ) : ℂ) / q‖ ≤ C / ‖q‖ ^ 2 ∧
      ‖deriv s.Z q‖ ≤ C / ‖q‖ ^ 2 ∧
      |(s.Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2 :=
  (g.lensData s.arc s.pole).onePole.bounds_with_deriv s.analytic s.solves

/-- On each open slit the density for the exterior Cauchy formula is
exactly the real part of the primary derivative. -/
theorem hilbert (ht : t ∈ Average.outside (g.χ l) (g.χ r)) :
    IntegrableOn (fun x => g.ρ x * Average.density (g.χ l) (g.χ r) x t)
      (Ioo (g.χ l) (g.χ r)) ∧
    (s.h₀ t).re = -(∫ x in Ioo (g.χ l) (g.χ r),
      g.ρ x * Average.density (g.χ l) (g.χ r) x t) :=
  Average.hilbert_exterior s.order s.analytic_deriv s.deriv_limit s.h₀_real s.h₀_re
    s.h₀_exterior (s.derivative_decay.mono inf_le_left) s.left_bound s.right_bound ht

theorem integrable : Integrable s.h₀ := by
  apply (Slit.line_limit s.analytic_deriv.continuousOn {g.χ l, g.χ r} (f := s.h₀) ?_ ?_
    (s.derivative_decay.mono inf_le_left)).1
  · intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact s.deriv_limit x hx.1 hx.2
  · intro x hx
    refine ⟨-2 / 3, by norm_num, ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact s.left_bound
    · exact s.right_bound

end SlitData
end Krzyz.Phase.Graph
