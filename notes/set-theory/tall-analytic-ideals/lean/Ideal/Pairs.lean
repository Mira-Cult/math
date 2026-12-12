module

public import Ideal.Basic

/-! # Explicit color domains for the tall-ideal obstruction

The literal domain of a coloring on X is the type of two-element subsets of X.
The increasing-pair convention is equivalent by restriction and extension.
-/

@[expose] public section

open Set

namespace TallIdeal

/-- Unordered pairs of distinct elements of X. -/
abbrev Pairs (X : Set ℕ) := {s : Finset ℕ // s.card = 2 ∧ (↑s : Set ℕ) ⊆ X}

/-- A two-coloring of the unordered pairs of any positive set admits
a homogeneous positive subset. -/
def PairRamsey (I : Set (Set ℕ)) : Prop :=
  ∀ X ∉ I, ∀ c : Pairs X → Bool, ∃ Y ⊆ X, Y ∉ I ∧ ∃ b : Bool,
    ∀ p : Pairs X, (↑p.val : Set ℕ) ⊆ Y → c p = b

/-- Restrict a total coloring to increasing enumerations of pairs.
In the reverse direction extend a coloring arbitrarily off its domain. -/
theorem pairRamsey_iff {I : Set (Set ℕ)} : PairRamsey I ↔ Ramsey I := by
  classical
  constructor
  · intro h X hX c
    have hn (p : Pairs X) : p.val.Nonempty :=
      Finset.card_pos.mp (by rw [p.property.1]; exact Nat.zero_lt_succ 1)
    let d (p : Pairs X) := c (p.val.min' (hn p)) (p.val.max' (hn p))
    obtain ⟨Y, hY, hp, b, hb⟩ := h X hX d
    refine ⟨Y, hY, hp, b, ?_⟩
    intro i hi j hj hij
    have hsub : (↑({i, j} : Finset ℕ) : Set ℕ) ⊆ Y := by
      intro n hn'
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hn'
      rcases hn' with rfl | rfl
      · exact hi
      · exact hj
    have he := hb ⟨{i, j}, Finset.card_pair hij.ne, hsub.trans hY⟩ hsub
    simpa only [d, Finset.min'_pair, Finset.max'_pair, min_eq_left hij.le,
      max_eq_right hij.le] using he
  · intro h X hX c
    let d (i j : ℕ) := if e : ({i, j} : Finset ℕ).card = 2 ∧
        (↑({i, j} : Finset ℕ) : Set ℕ) ⊆ X then c ⟨{i, j}, e⟩ else false
    obtain ⟨Y, hY, hp, b, hb⟩ := h X hX d
    refine ⟨Y, hY, hp, b, ?_⟩
    have good (i j : ℕ) (hij : i < j) (hs : (↑({i, j} : Finset ℕ) : Set ℕ) ⊆ Y)
        (e : ({i, j} : Finset ℕ).card = 2 ∧ (↑({i, j} : Finset ℕ) : Set ℕ) ⊆ X) :
        c ⟨{i, j}, e⟩ = b := by
      have he := hb i (hs (by simp)) j (hs (by simp)) hij
      simpa only [d, dite_eq_left e] using he
    rintro ⟨s, hs⟩ hsub
    have sorted : ∃ i j, i < j ∧ s = {i, j} := by
      obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp hs.1
      rcases lt_or_gt_of_ne hij with hij | hij
      · exact ⟨i, j, hij, he⟩
      · exact ⟨j, i, hij, he.trans (Finset.pair_comm _ _)⟩
    obtain ⟨i, j, hij, rfl⟩ := sorted
    exact good i j hij hsub hs

end TallIdeal
