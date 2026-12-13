module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.Basic
public import Ramsey

/-! # Every nonprincipal ℤ-Ramsey ultrafilter is selective -/

@[expose] public section

open Set

namespace PalomarZRamsey

variable {α : Type*} {U : Ultrafilter α}

/-- The ultrafilter is not concentrated at any one point. -/
def Nonprincipal (U : Ultrafilter α) : Prop := ∀ x, U ≠ pure x

/-- The values of a pair coloring on the diagonal are immaterial. -/
def ZRamsey (U : Ultrafilter ℤ) : Prop :=
  ∀ c : ℤ → ℤ → Bool,
    (∀ x y, x ≠ y → c x y = c y x) →
    (∀ x y z, x ≠ y → c (x + z) (y + z) = c x y) →
    ∃ A ∈ U, ∃ b : Bool, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c x y = b

/-- Every function to the naturals is constant or injective on a member. -/
def Selective (U : Ultrafilter α) : Prop :=
  ∀ f : α → ℕ, ∃ A ∈ U, (∃ n, ∀ x ∈ A, f x = n) ∨ Set.InjOn f A

/-- The countable partition definition. The cells are the fibers of `f`,
and no cell is allowed to be large. Empty cells are permitted. -/
def PPoint (U : Ultrafilter α) : Prop :=
  Nonprincipal U ∧ ∀ f : α → ℕ, (∀ n, {x | f x = n} ∉ U) →
    ∃ A ∈ U, ∀ n, {x ∈ A | f x = n}.Finite

/-- Every sequence of members has a pseudointersection in the ultrafilter. -/
def HasPseudointersections (U : Ultrafilter α) : Prop :=
  ∀ S : ℕ → Set α, (∀ n, S n ∈ U) → ∃ A ∈ U, ∀ n, (A \ S n).Finite

/-- Equality of distances of two unordered pairs forces equality
of the pairs, with both possible orientations allowed. -/
def DistinctDistances (A : Set ℤ) : Prop :=
  ∀ ⦃x y u v⦄, x ∈ A → y ∈ A → u ∈ A → v ∈ A →
    x ≠ y → u ≠ v → (y - x).natAbs = (v - u).natAbs →
    (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- The fixed integer ultrafilter has a member with distinct distances, is selective, and satisfies both P-point formulations. -/
theorem resolution (U : Ultrafilter ℤ) (hu : Nonprincipal U) (hr : ZRamsey U) :
    (∃ A ∈ U, DistinctDistances A) ∧ Selective U ∧ PPoint U ∧ HasPseudointersections U := by
  exact Ramsey.resolution U hu hr

end PalomarZRamsey
