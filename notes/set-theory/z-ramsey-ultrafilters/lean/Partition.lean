module

public import Ramsey

/-!
# Selectivity as selection from a countable partition

The partition condition is stated for arbitrary types. On the naturals compare
Steven Warner's `MetaMathlibExt.IsRamseyUltrafilter` in atlas-lean,
`MathlibExt/SetTheory/Ultrafilter/Ramsey.lean` at
`5faf17acdf1a0302c05c508b386ff2b86804bebd`. This development uses only the
local theorem and Mathlib. It needs no equivalence between ℤ and ℕ.
-/

@[expose] public section
namespace Ramsey

variable {α : Type*} {U : Ultrafilter α}

/-- A countable partition into sets outside the ultrafilter has a member
of the ultrafilter meeting each cell at most once. Empty cells are allowed. -/
def SelectsPartitions (U : Ultrafilter α) : Prop :=
  ∀ P : ℕ → Set α, (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
    (⋃ i, P i) = Set.univ → (∀ i, P i ∉ U) →
    ∃ S ∈ U, ∀ i, (S ∩ P i).Subsingleton

/-- A partition gives its index function. Conversely, every function
partitions its domain into fibers, one of which may already be large. -/
theorem selective_iff_selectsPartitions : Selective U ↔ SelectsPartitions U := by
  constructor
  · intro hs P hd hc hsmall
    have h : ∀ x, ∃ i, x ∈ P i := fun x =>
      Set.mem_iUnion.mp (hc.symm ▸ Set.mem_univ x)
    choose f hf using h
    have uniq (x : α) (i : ℕ) (hx : x ∈ P i) : f x = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hd _ _ hne) (hf x) hx
    obtain ⟨S, hS, hinj⟩ := hs.selector f (by
      intro i hi
      apply hsmall i
      refine Filter.mem_of_superset hi ?_
      intro x hx
      exact (show f x = i from hx) ▸ hf x)
    refine ⟨S, hS, ?_⟩
    intro i x hx y hy
    exact hinj hx.1 hy.1 ((uniq x i hx.2).trans (uniq y i hy.2).symm)
  · intro hp f
    by_cases h : ∃ i, {x | f x = i} ∈ U
    · obtain ⟨i, hi⟩ := h
      exact ⟨_, hi, Or.inl ⟨i, fun _ hx => hx⟩⟩
    let P (i : ℕ) := {x | f x = i}
    have hd : ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact hij ((show f x = i from hx).symm.trans hy)
    have hc : (⋃ i, P i) = Set.univ :=
      Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨f x, rfl⟩
    obtain ⟨S, hS, hsub⟩ := hp P hd hc (fun i hi => h ⟨i, hi⟩)
    exact ⟨S, hS, Or.inr fun x hx y hy hxy => hsub (f x) ⟨hx, rfl⟩ ⟨hy, hxy.symm⟩⟩

/-- The partition conclusion for the original integer ultrafilter. -/
theorem ZRamsey.selectsPartitions {V : Ultrafilter ℤ} (hr : ZRamsey V)
    (hu : Nonprincipal V) : SelectsPartitions V :=
  selective_iff_selectsPartitions.mp (hr.selective hu)

/-- On ℕ the same criterion applies to the pushforward by absolute value. -/
theorem ZRamsey.natAbs_selectsPartitions {V : Ultrafilter ℤ} (hr : ZRamsey V)
    (hu : Nonprincipal V) : SelectsPartitions (V.map Int.natAbs) :=
  selective_iff_selectsPartitions.mp (hr.natAbs.selective hu.natAbs)

#print SelectsPartitions
#print axioms selective_iff_selectsPartitions
#print axioms ZRamsey.selectsPartitions
#print axioms ZRamsey.natAbs_selectsPartitions

end Ramsey
