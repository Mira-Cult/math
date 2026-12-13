module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Ideal

/-! # No tall analytic ideal is Ramsey on every positive set -/

@[expose] public section

open Set

namespace PalomarTallIdeal

/-- Read a binary sequence as the subset of naturals where its bit is true. -/
def decode (x : ℕ → Bool) : Set ℕ := {i | x i = true}

/-- Characteristic-function coding of a family of subsets. -/
def codes (I : Set (Set ℕ)) : Set (ℕ → Bool) := {x | decode x ∈ I}

/-- Proper ideals on the natural numbers containing all finite sets. -/
structure Law (I : Set (Set ℕ)) : Prop where
  proper : Set.univ ∉ I
  lower : ∀ {s t : Set ℕ}, s ⊆ t → t ∈ I → s ∈ I
  union : ∀ {s t : Set ℕ}, s ∈ I → t ∈ I → s ∪ t ∈ I
  finite : ∀ {s : Set ℕ}, s.Finite → s ∈ I

/-- Every infinite set contains an infinite small subset. -/
def Tall (I : Set (Set ℕ)) : Prop :=
  ∀ s : Set ℕ, s.Infinite → ∃ t : Set ℕ, t ⊆ s ∧ t.Infinite ∧ t ∈ I

/-- Colors are read only on increasing pairs from the given positive set.
An arbitrary coloring of such pairs can be extended arbitrarily elsewhere. -/
def Ramsey (I : Set (Set ℕ)) : Prop :=
  ∀ s : Set ℕ, s ∉ I → ∀ c : ℕ → ℕ → Bool,
    ∃ t : Set ℕ, t ⊆ s ∧ t ∉ I ∧ ∃ b : Bool,
      ∀ i ∈ t, ∀ j ∈ t, i < j → c i j = b

/-- Unordered pairs of distinct elements of X. -/
abbrev Pairs (X : Set ℕ) := {s : Finset ℕ // s.card = 2 ∧ (↑s : Set ℕ) ⊆ X}

/-- A two-coloring of the unordered pairs of any positive set admits
a homogeneous positive subset. -/
def PairRamsey (I : Set (Set ℕ)) : Prop :=
  ∀ X ∉ I, ∀ c : Pairs X → Bool, ∃ Y ⊆ X, Y ∉ I ∧ ∃ b : Bool,
    ∀ p : Pairs X, (↑p.val : Set ℕ) ⊆ Y → c p = b

/-- No tall analytic ideal has the hereditary positive Ramsey property. -/
theorem noTallAnalyticRamsey :
    ¬ ∃ I : Set (Set ℕ), Law I ∧ Tall I ∧ MeasureTheory.AnalyticSet (codes I) ∧ Ramsey I := by
  intro h
  obtain ⟨I, hi, ht, ha, hr⟩ := h
  exact TallIdeal.noTallAnalyticRamsey ⟨I, ⟨hi.proper, hi.lower, hi.union, hi.finite⟩, ht, ha, hr⟩

/-- The original Borel consequence, with explicit ideal laws and coloring on unordered pairs. -/
theorem noTallBorelPairRamsey :
    ¬ ∃ I : Set (Set ℕ), univ ∉ I ∧
      (∀ s t : Set ℕ, s ⊆ t → t ∈ I → s ∈ I) ∧
      (∀ s t : Set ℕ, s ∈ I → t ∈ I → s ∪ t ∈ I) ∧
      (∀ s : Set ℕ, s.Finite → s ∈ I) ∧
      (∀ s : Set ℕ, s.Infinite → ∃ t ⊆ s, t.Infinite ∧ t ∈ I) ∧
      @MeasurableSet (ℕ → Bool) (borel _) {x | {i | x i = true} ∈ I} ∧
      PairRamsey I := by
  exact TallIdeal.noTallBorelPairRamsey

end PalomarTallIdeal
