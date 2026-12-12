module

public import Krzyz.GraphBoundary
public import Krzyz.LineLimit

/-!
# Exceptional points of the primary boundary derivative

Local isolation, compactness and a common exponent are sufficient
for passage to the boundary on an arbitrary finite interval. No
separation between adjacent intervals is required.
-/

open Set Filter Topology Complex Asymptotics MeasureTheory
open Krzyz.Slit (upper upper_open)
@[expose] public section
noncomputable section
namespace Krzyz.Phase.Graph

variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} (g : Graph a n)
    {t : ℝ}

theorem critical_real (hzero : deriv (Q a n) (g.X₀ t) = 0) :
    g.X₀ t = (g.χ.symm t : ℂ) :=
  g.X₀_real (of_not_not fun h => nonreal_deriv_ne_zero a g.hn g.circle h hzero)

theorem critical_order (hzero : deriv (Q a n) (g.X₀ t) = 0) :
    iteratedDeriv 3 (Q a n) (g.X₀ t) ≠ 0 := by
  have h := g.X₀_regular t
  rw [g.critical_real hzero] at h ⊢
  exact iteratedDeriv_three_Q_ne_zero a g.hn g.hN h

theorem isolated (t : ℝ) :
    ∀ᶠ s in 𝓝 t, deriv (Q a n) (g.X₀ s) = 0 → s = t := by
  have ha := (analytic_Q a (g.X₀_regular t)).deriv
  have h := ha.eventually_eq_zero_or_eventually_ne_zero
  rcases h with h | h
  · have hne := g.critical_order h.self_of_nhds
    have he : deriv (Q a n) =ᶠ[𝓝 (g.X₀ t)] fun _ => (0 : ℂ) := h
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq] at hne
    simp at hne
  have he : ∀ᶠ z in 𝓝 (g.X₀ t), z ≠ g.X₀ t → deriv (Q a n) z ≠ 0 :=
    eventually_nhdsWithin_iff.mp h
  filter_upwards [(g.X₀_continuous.tendsto t).eventually he] with s hs
  intro hz
  exact g.X₀_inj (of_not_not fun hn => hs hn hz)

theorem finite_critical (c d : ℝ) :
    {t ∈ uIcc c d | deriv (Q a n) (g.X₀ t) = 0}.Finite := by
  let U (x : ℝ) := {t | deriv (Q a n) (g.X₀ t) = 0 → t = x}
  obtain ⟨s, -, hs⟩ := isCompact_uIcc.elim_nhds_subcover (s := uIcc c d)
    U (fun x _ => g.isolated x)
  refine s.finite_toSet.subset ?_
  intro t ht
  obtain ⟨x, hx, htx⟩ := mem_iUnion₂.mp (hs ht.1)
  exact (show t = x from htx ht.2).symm ▸ hx

theorem countable_critical : {t | deriv (Q a n) (g.X₀ t) = 0}.Countable := by
  refine (countable_iUnion fun m : ℕ => (g.finite_critical (-m) m).countable).mono ?_
  intro t ht
  obtain ⟨m, hm⟩ := exists_nat_gt |t|
  exact mem_iUnion.mpr ⟨m, Icc_subset_uIcc (abs_le.mp hm.le), ht⟩

theorem critical_bound {X : ℂ → ℂ} (hX : IsPrimary a n X)
    (hzero : deriv (Q a n) (g.X₀ t) = 0) :
    deriv X =O[𝓝[upper] (t : ℂ)] (fun z => ‖z - t‖ ^ (-2/3 : ℝ)) := by
  have hb : Endpoint.Branch (Q a n) X (g.X₀ t) (𝓝[upper] (t : ℂ)) := by
    refine ⟨g.X₀_approach hX t, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    refine ⟨(hX.1 z hz).differentiableAt, ?_⟩
    filter_upwards [upper_open.mem_nhds hz] with w hw using (hX.2 w hw).2.1
  have ht : Tendsto id (𝓝[upper] (t : ℂ)) (𝓝[≠] (Q a n (g.X₀ t))) := by
    rw [g.X₀_value]
    apply tendsto_id.mono_right (nhdsWithin_mono _ ?_)
    intro z hz he
    change z = (t : ℂ) at he
    subst z
    simp [upper] at hz
  have hd := (Endpoint.estimates hb ht (analytic_Q a (g.X₀_regular t)) hzero
    (Or.inr (g.critical_order hzero))).2
  rw [g.X₀_value] at hd
  exact hd

theorem integrable_D (c d : ℝ) : IntervalIntegrable g.D volume c d := by
  obtain ⟨X, hX⟩ := primary a g.hn
  have hc : ContinuousOn (deriv X) upper :=
    fun _ hz => (hX.1 _ hz).deriv.continuousAt.continuousWithinAt
  classical
  let S := (g.finite_critical c d).toFinset
  refine (Slit.line_limit_interval (f := g.D) hc S c d ?_ ?_).1
  · intro t ht hn
    exact g.derivative_limit hX fun he =>
      hn ((g.finite_critical c d).mem_toFinset.mpr ⟨ht, he⟩)
  intro t _ h
  exact ⟨-2/3, by norm_num, g.critical_bound hX
    (((g.finite_critical c d).mem_toFinset.mp h).2)⟩

theorem integrable_ρ (c d : ℝ) : IntegrableOn g.ρ (Ioo c d) := by
  have hi := intervalIntegrable_iff.mp (g.integrable_D c d)
  exact hi.re.mono_set (Ioo_subset_Ioc_self.trans Ioc_subset_uIoc)

end Krzyz.Phase.Graph
