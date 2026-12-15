module

public import Ramsey.Integers

/-!
# Distinct distances on the original integer ultrafilter
-/

@[expose] public section

namespace Ramsey

/-- Equality of distances of two unordered pairs forces equality
of the pairs, with both possible orientations allowed. -/
def DistinctDistances (A : Set ℤ) : Prop :=
  ∀ ⦃x y u v⦄, x ∈ A → y ∈ A → u ∈ A → v ∈ A →
    x ≠ y → u ≠ v → (y - x).natAbs = (v - u).natAbs →
    (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- Order an integer pair by the absolute values of its endpoints. -/
theorem orderByMagnitude {A : Set ℤ} {B : Set ℕ} {g : ℕ → ℤ}
    (hleft : Set.LeftInvOn g Int.natAbs A)
    (hd : ∀ i j : ℕ, i < j → (g j - g i).natAbs = j - i)
    {x y : ℤ} (hx : x ∈ A ∩ (Int.natAbs ⁻¹' B)) (hy : y ∈ A ∩ (Int.natAbs ⁻¹' B))
    (hne : x ≠ y) :
    ∃ i ∈ B, ∃ j ∈ B, i < j ∧ (y - x).natAbs = j - i ∧
      ((x = g i ∧ y = g j) ∨ (x = g j ∧ y = g i)) := by
  have hxy : x.natAbs ≠ y.natAbs := fun h => hne (hleft.injOn hx.1 hy.1 h)
  rcases lt_or_gt_of_ne hxy with h | h
  · refine ⟨_, hx.2, _, hy.2, h, ?_, Or.inl ⟨(hleft.eq hx.1).symm, (hleft.eq hy.1).symm⟩⟩
    have he := hd x.natAbs y.natAbs h
    rwa [hleft.eq hx.1, hleft.eq hy.1] at he
  · refine ⟨_, hy.2, _, hx.2, h, ?_, Or.inr ⟨(hleft.eq hx.1).symm, (hleft.eq hy.1).symm⟩⟩
    have he := hd y.natAbs x.natAbs h
    rw [hleft.eq hx.1, hleft.eq hy.1] at he
    exact (show (y - x).natAbs = (x - y).natAbs by omega).trans he

/-- The two colorings produce a member of the given ultrafilter on ℤ
whose unordered pairs all have distinct distances. -/
theorem ZRamsey.distinctDistances {U : Ultrafilter ℤ} (hr : ZRamsey U)
    (hu : Nonprincipal U) : ∃ A ∈ U, DistinctDistances A := by
  obtain ⟨A, hA, g, hleft, hd⟩ := halfLine U
  obtain ⟨B, hB, hg⟩ := hr.natAbs.uniqueGaps hu.natAbs
  refine ⟨A ∩ (Int.natAbs ⁻¹' B), Filter.inter_mem hA (Ultrafilter.mem_map.mp hB), ?_⟩
  intro x y u v hx hy hu' hv hxy huv he
  obtain ⟨i, hi, j, hj, hij, h₁, p⟩ := orderByMagnitude hleft hd hx hy hxy
  obtain ⟨k, hk, l, hl, hkl, h₂, q⟩ := orderByMagnitude hleft hd hu' hv huv
  obtain ⟨rfl, rfl⟩ := hg hi hj hk hl hij hkl (h₁.symm.trans (he.trans h₂))
  rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

end Ramsey
