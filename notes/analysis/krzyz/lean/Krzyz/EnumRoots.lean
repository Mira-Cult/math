module

public import Krzyz.Numerator
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Vector.Mem

/-!
# Counting slope roots in a gap

We index the roots with repetition. A bound of two on the distinct
roots and on their individual multiplicities gives a bound of two on
the indices if any double root is the only root in the gap.
-/

@[expose] public section
noncomputable section
namespace Krzyz.Phase

open Polynomial

variable {k n N : ℕ} {f : ℂ → ℂ}

/-- An enumeration of the multiset of roots, with one index for each
occurrence. No choice of an order on the complex plane is needed. -/
theorem exists_root_enumeration (p : Polynomial ℂ) (h : p.roots.card = k) :
    ∃ r : Fin k → ℂ, (∀ i, r i ∈ p.roots) ∧
      ∀ w, (Finset.univ.filter (fun i => r i = w)).card = p.rootMultiplicity w := by
  let v : List.Vector ℂ k := ⟨p.roots.toList, p.roots.length_toList.trans h⟩
  refine ⟨v.get, fun i => Multiset.mem_toList.mp (v.get_mem i), fun w => ?_⟩
  rw [Fin.card_filter_univ_eq_vector_get_eq_count]
  change p.roots.toList.count w = _
  rw [← Multiset.coe_count, Multiset.coe_toList, count_roots]

theorem exists_numerator_roots (a : Atoms N f) (hn : 1 ≤ n) :
    ∃ r : Fin (2 * N) → ℂ, (∀ i, r i ∈ (numerator a n).roots) ∧
      ∀ w, (Finset.univ.filter (fun i => r i = w)).card =
        (numerator a n).rootMultiplicity w :=
  exists_root_enumeration _ (numerator_card_roots a hn)

/-- Apply to the predicate of having an angular representative in a gap.
This formulation bounds any finite set of qualifying indices. -/
theorem card_root_indices_le_two {p : Polynomial ℂ} {r : Fin k → ℂ}
    (hr : ∀ i, r i ∈ p.roots)
    (hf : ∀ w, (Finset.univ.filter (fun i => r i = w)).card = p.rootMultiplicity w)
    (P : ℂ → Prop)
    (htwo : ∀ x, x ∈ p.roots → P x → p.rootMultiplicity x ≤ 2)
    (heq : ∀ x y, x ∈ p.roots → y ∈ p.roots → P x → P y → 2 ≤ p.rootMultiplicity x → x = y)
    (htrip : ∀ x y z, x ∈ p.roots → y ∈ p.roots → z ∈ p.roots →
      P x → P y → P z → x = y ∨ x = z ∨ y = z)
    (s : Finset (Fin k)) (hs : ∀ i ∈ s, P (r i)) : s.card ≤ 2 := by
  have repeated (i j : Fin k) (hi : i ∈ s) (hij : i ≠ j) (h : r i = r j) : s.card ≤ 2 := by
    have hm : 2 ≤ p.rootMultiplicity (r i) := by
      rw [← hf]
      exact Finset.one_lt_card_iff.mpr ⟨i, j, by simp, by simp [h], hij⟩
    have hsub : s ⊆ Finset.univ.filter (fun l => r l = r i) := by
      intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ l,
        (heq _ _ (hr i) (hr l) (hs i hi) (hs l hl) hm).symm⟩
    exact (Finset.card_le_card hsub).trans ((hf _).le.trans (htwo _ (hr i) (hs i hi)))
  by_contra! hc
  obtain ⟨i, j, l, hi, hj, hl, hij, hil, hjl⟩ := Finset.two_lt_card_iff.mp hc
  rcases htrip _ _ _ (hr i) (hr j) (hr l) (hs i hi) (hs j hj) (hs l hl) with h | h | h
  · exact hc.not_ge (repeated i j hi hij h)
  · exact hc.not_ge (repeated i l hi hil h)
  · exact hc.not_ge (repeated j l hj hjl h)

end Krzyz.Phase
