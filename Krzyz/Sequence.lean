module

public import Krzyz.Perturb

/-!
# Tracking the perturbation in the ambient parameter space
-/

open Set Filter Topology
@[expose] public section
noncomputable section
namespace Krzyz.Perturb

theorem on_compact_set {K : Type*} [TopologicalSpace K]
    [FirstCountableTopology K] {S : Set K} (hc : IsCompact S) (hne : S.Nonempty)
    {J H : K → ℝ} (hJ : Continuous J) (hH : Continuous H) :
    ∃ (x : K) (u : ℕ → K) (t : ℕ → ℝ), x ∈ S ∧ IsMaxOn J S x ∧
      (∀ y ∈ S, IsMaxOn J S y → H y ≤ H x) ∧
      Tendsto u atTop (𝓝 x) ∧
      (∀ i, u i ∈ S) ∧ (∀ i, 0 < t i) ∧
      ∀ i, IsMaxOn (fun z => J z + t i * H z) S (u i) := by
  let : CompactSpace ↥S := isCompact_iff_compactSpace.mp hc
  let : Nonempty ↥S := hne.to_subtype
  let δ (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hδ : ∀ i, 0 < δ i := fun i => by unfold δ; positivity
  obtain ⟨p, a, φ, hp, -, hlim, hy, hymax⟩ :=
    exists_lexicographic_perturbation_limit
      (fun q : S => J q.val) (fun q : S => H q.val)
      (hJ.comp continuous_subtype_val) (hH.comp continuous_subtype_val)
      δ hδ tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨a.val, fun i => (p (φ i)).val, δ ∘ φ, a.property, ?_, ?_,
    (continuous_subtype_val.tendsto a).comp hlim, fun i => (p (φ i)).property,
    fun i => hδ (φ i), ?_⟩
  · exact isMaxOn_iff.mpr fun q hq => hy (mem_univ (⟨q, hq⟩ : S))
  · intro q hq hm
    exact hymax ⟨q, hq⟩ (isMaxOn_iff.mpr (fun r _ => hm r.property))
  · exact fun i => isMaxOn_iff.mpr fun q hq => hp (φ i) (mem_univ (⟨q, hq⟩ : S))

end Krzyz.Perturb
