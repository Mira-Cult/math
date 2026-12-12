module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Set.Finite.Lemmas

/-! # Tall ideals with the hereditary positive Ramsey property -/

@[expose] public section

open Set

namespace TallIdeal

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

/-- A continuous parametrization of the small sets by Baire space. -/
structure Param (I : Set (Set ℕ)) where
  f : (ℕ → ℕ) → (ℕ → Bool)
  cont : Continuous f
  small : ∀ y, decode (f y) ∈ I
  onto : ∀ s ∈ I, ∃ y, decode (f y) = s

/-- Every sequence of small pieces chosen from the respective levels
has small union. Levels avoid the initial segment of their index. -/
structure Tower (I : Set (Set ℕ)) (R : Set ℕ) (U : Ultrafilter ℕ) where
  A : ℕ → Set ℕ
  large : ∀ i, A i ∈ U
  sub : ∀ i, A i ⊆ R
  above : ∀ i, ∀ n ∈ A i, i ≤ n
  small : ∀ B : ℕ → Set ℕ, (∀ i, B i ⊆ A i) → (∀ i, B i ∈ I) → (⋃ i, B i) ∈ I

end TallIdeal
