module

public import Krzyz.Comparison
public import Krzyz.Matching
public import Krzyz.Moments
public import Krzyz.Patches
public import Krzyz.ProfileOrder
public import Krzyz.SelectedGraph
public import Krzyz.TightPeriod

/-!
# Realizing the period of a selected extremizer

The comparison and its equality case use just the test function on the
model graph. All the integrals in the resulting period data are taken
on the actual slit intervals of the given graph.
-/

open Set Real
@[expose] public section
noncomputable section
namespace Krzyz

theorem period_of_test (model : Phase.Graph Profile.atoms 1) {L : ℝ → ℝ}
    (h : Average.Test (fun t => Profile.ψ model t - cos t) (Profile.ψ model) L)
    (hmean : (∫ t in (0 : ℝ)..2 * π, Profile.ψ model t - cos t) = 2 * π / exp 1)
    (n : ℕ) : PeriodConstruction n := by
  intro N _ o g s
  have hc := s.comparison h.nonneg h.lower
  have hm : ∀ i, (∀ t ∈ s.pieces i, (s.data (Profile.ψ model)).K i t = 0) →
      ∃ k : ℤ, s.L i = -Profile.R + (k : ℝ) * (2 * π) ∧
        s.R i = Profile.R + (k : ℝ) * (2 * π) :=
    fun i hi => h.tight (s.L_lt_R i) hi
  obtain ⟨patches⟩ := s.patches h.active (s.continuous_K h) hm hc
  refine ⟨⟨s.data (Profile.ψ model), s.moments o.normalized h hmean, hc, patches, ?_⟩⟩
  intro hn he _ ht
  exact g.matchArcs model (s.same_of_matched model (Profile.X₀_im_pos_iff model) he
    (fun i => hm i (ht i)))

end Krzyz
