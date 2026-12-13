module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.Basic

/-!
# Ultrafilter properties and difference colorings

Use symmetric binary colorings off the diagonal as colorings of unordered
pairs. Every operation on ultrafilters here uses mathlib's `Ultrafilter`.
-/

@[expose] public section

namespace Ramsey

variable {α : Type*} {U : Ultrafilter α}

/-- The ultrafilter is not concentrated at any one point. -/
def Nonprincipal (U : Ultrafilter α) : Prop := ∀ x, U ≠ pure x

/-- The values of a pair coloring on the diagonal are immaterial. -/
def ZRamsey (U : Ultrafilter ℤ) : Prop :=
  ∀ c : ℤ → ℤ → Bool,
    (∀ x y, x ≠ y → c x y = c y x) →
    (∀ x y z, x ≠ y → c (x + z) (y + z) = c x y) →
    ∃ A ∈ U, ∃ b : Bool, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c x y = b

/-- On the naturals a distance coloring is specified by the color of
each positive distance. Its value at zero is immaterial. -/
def DistanceRamsey (U : Ultrafilter ℕ) : Prop :=
  ∀ c : ℕ → Bool, ∃ A ∈ U, ∃ b : Bool, ∀ x ∈ A, ∀ y ∈ A, x < y → c (y - x) = b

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

/-- A member of a nonprincipal ultrafilter is infinite. -/
theorem Nonprincipal.infinite (hu : Nonprincipal U) {A : Set α} (hA : A ∈ U) :
    A.Infinite := by
  intro h
  obtain ⟨x, _, hx⟩ := Ultrafilter.eq_pure_of_finite_mem h hA
  exact hu x hx

/-- Selectivity gives a member meeting each small cell at most once. -/
theorem Selective.selector (hs : Selective U) (f : α → ℕ)
    (hf : ∀ n, {x | f x = n} ∉ U) : ∃ A ∈ U, Set.InjOn f A := by
  obtain ⟨A, hA, h | h⟩ := hs f
  · obtain ⟨n, hn⟩ := h
    exact (hf n (Filter.mem_of_superset hA hn)).elim
  · exact ⟨A, hA, h⟩

/-- The partition property for this same ultrafilter. -/
theorem Selective.pPoint (hs : Selective U) (hu : Nonprincipal U) : PPoint U := by
  refine ⟨hu, ?_⟩
  intro f hf
  obtain ⟨A, hA, hinj⟩ := hs.selector f hf
  refine ⟨A, hA, fun n => Set.Subsingleton.finite ?_⟩
  intro x hx y hy
  exact hinj hx.1 hy.1 (hx.2.trans hy.2.symm)

/-- For the other usual P-point formulation, use the first failed set
in the sequence as the cell index. -/
theorem Selective.pseudointersections (hs : Selective U) : HasPseudointersections U := by
  classical
  intro S hS
  by_cases hall : (⋂ n, S n) ∈ U
  · refine ⟨⋂ n, S n, hall, fun n => Set.finite_empty.subset ?_⟩
    intro x hx
    exact (hx.2 (Set.mem_iInter.mp hx.1 n)).elim
  let f (x : α) := if h : ∃ n, x ∉ S n then Nat.find h else 0
  have hf (n : ℕ) : {x | f x = n} ∉ U := by
    intro hn
    apply hall
    refine Filter.mem_of_superset (Filter.inter_mem hn (hS n)) ?_
    intro x hx
    have hfx : f x = n := hx.1
    rw [Set.mem_iInter]
    intro i
    by_contra hxi
    have ex : ∃ k, x ∉ S k := ⟨i, hxi⟩
    simp only [f, dite_eq_left ex] at hfx
    exact Nat.find_spec ex (hfx.symm ▸ hx.2)
  obtain ⟨A, hA, hinj⟩ := hs.selector f hf
  refine ⟨A, hA, fun n => (Set.finite_Iic n).of_injOn (f := f) ?_
    (hinj.mono Set.sdiff_subset)⟩
  intro x hx
  have ex : ∃ k, x ∉ S k := ⟨n, hx.2⟩
  change f x ≤ n
  simp only [f, dite_eq_left ex]
  exact Nat.find_min' ex hx.2

end Ramsey
