module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Neighborhoods
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Locally constant choices on a residual set

A family of open sets with dense union admits a selector which is locally
constant on a dense open set. This applies to arbitrary index types, as
needed in both category arguments of §2 of the analytic obstruction.
-/

@[expose] public section
noncomputable section
namespace TallIdeal

open Set Filter Topology

/-- Choose the first available tag in a well-order. For a nonempty open
test region, the first tag meeting it is the choice throughout their
intersection. The values outside the union do not matter. -/
theorem exists_residual_locallyConstant {T Y : Type*} [Nonempty T] [TopologicalSpace Y]
    (U : T → Set Y) (hU : ∀ t, IsOpen (U t)) (hd : Dense (⋃ t, U t)) :
    ∃ f : Y → T, ∀ᶠ y in residual Y, y ∈ U (f y) ∧ ∀ᶠ z in 𝓝 y, f z = f y := by
  obtain ⟨ord, wf⟩ := exists_wellFoundedLT T
  have hsel (y : Y) : ∃ t : T, ∀ i, y ∈ U i → y ∈ U t ∧ t ≤ i := by
    by_cases h : {i | y ∈ U i}.Nonempty
    · obtain ⟨t, ht, hmin⟩ := wellFounded_lt.has_min _ h
      exact ⟨t, fun i hi => ⟨ht, le_of_not_gt (hmin i hi)⟩⟩
    · exact ⟨Classical.arbitrary T, fun i hi => (h ⟨i, hi⟩).elim⟩
  choose f hf using hsel
  refine ⟨f, mem_of_superset (residual_of_dense_open isOpen_interior ?_) interior_subset⟩
  apply dense_iff_inter_open.mpr
  intro W hW hne
  have hex : {t | (W ∩ U t).Nonempty}.Nonempty := by
    obtain ⟨y, hy, hu⟩ := hd.inter_open_nonempty W hW hne
    obtain ⟨t, ht⟩ := mem_iUnion.mp hu
    exact ⟨t, y, hy, ht⟩
  obtain ⟨t, ⟨y, hy, ht⟩, hmin⟩ := wellFounded_lt.has_min _ hex
  have hconst (z : Y) (hz : z ∈ W ∩ U t) : f z = t := by
    obtain ⟨hu, hle⟩ := hf z t hz.2
    exact le_antisymm hle (le_of_not_gt (hmin _ ⟨z, hz.1, hu⟩))
  have ho := hW.inter (hU t)
  refine ⟨y, hy, mem_interior.mpr ⟨W ∩ U t, ?_, ho, hy, ht⟩⟩
  intro z hz
  refine ⟨(hf z t hz.2).1, ?_⟩
  exact mem_of_superset (ho.mem_nhds hz) fun w hw => (hconst w hw).trans (hconst z hz).symm

end TallIdeal
