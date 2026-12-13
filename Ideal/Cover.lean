module

public import Ideal.Basic

/-! # Finite covering modulo an ideal

The ultrafilter argument is carried out directly via a filter consisting
of sets containing a finite-cover remainder modulo the ideal.
-/

@[expose] public section

open Set Filter

namespace TallIdeal

/-- If every ultrafilter concentrating on R and disjoint from I accepts
one of the given sets, a finite subfamily covers R modulo I. -/
theorem finite_cover {I : Set (Set ℕ)} (hI : Law I) (R : Set ℕ) (good : Set (Set ℕ))
    (hits : ∀ U : Ultrafilter ℕ, (∀ s ∈ I, s ∉ U) → R ∈ U → ∃ A ∈ good, A ∈ U) :
    ∃ F : Set (Set ℕ), F ⊆ good ∧ F.Finite ∧ R \ ⋃₀ F ∈ I := by
  classical
  by_contra h
  let f : Filter ℕ := {
    sets := {s | ∃ F : Set (Set ℕ), F ⊆ good ∧ F.Finite ∧ (R \ ⋃₀ F) \ s ∈ I}
    univ_sets := by
      refine ⟨∅, Set.empty_subset _, Set.finite_empty, ?_⟩
      simpa using hI.finite Set.finite_empty
    sets_of_superset := by
      rintro s t ⟨F, hF, hf, hs⟩ hst
      exact ⟨F, hF, hf, hI.lower (sdiff_subset_sdiff_right hst) hs⟩
    inter_sets := by
      rintro s t ⟨F, hF, hf, hs⟩ ⟨G, hG, hg, ht⟩
      refine ⟨F ∪ G, union_subset hF hG, hf.union hg, hI.lower ?_ (hI.union hs ht)⟩
      rw [Set.sUnion_union]
      rintro i ⟨⟨hir, hfg⟩, hist⟩
      by_cases hi : i ∈ s
      · exact Or.inr ⟨⟨hir, fun hig => hfg (Or.inr hig)⟩, fun hit => hist ⟨hi, hit⟩⟩
      · exact Or.inl ⟨⟨hir, fun hif => hfg (Or.inl hif)⟩, hi⟩ }
  have : f.NeBot := by
    apply Filter.neBot_iff.mpr
    intro he
    obtain ⟨F, hF, hf, hem⟩ := Filter.empty_mem_iff_bot.mpr he
    exact h ⟨F, hF, hf, by simpa using hem⟩
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le f
  have so : ∀ s ∈ I, s ∉ U := by
    intro s hs
    apply Ultrafilter.compl_mem_iff_notMem.mp
    apply Ultrafilter.mem_coe.mp
    apply hU
    refine ⟨∅, Set.empty_subset _, Set.finite_empty, hI.lower ?_ hs⟩
    exact fun _ hi => not_not.mp hi.2
  have hR : R ∈ U := by
    apply Ultrafilter.mem_coe.mp
    apply hU
    exact ⟨∅, Set.empty_subset _, Set.finite_empty, by simpa using hI.finite Set.finite_empty⟩
  obtain ⟨A, hA, ha⟩ := hits U so hR
  suffices Aᶜ ∈ U from Ultrafilter.compl_mem_iff_notMem.mp this ha
  apply Ultrafilter.mem_coe.mp
  apply hU
  refine ⟨{A}, singleton_subset_iff.mpr hA, Set.finite_singleton _, ?_⟩
  rw [sUnion_singleton]
  exact hI.lower (fun _ hi => (hi.2 hi.1.2).elim) (hI.finite Set.finite_empty)

end TallIdeal
