module

public import Ideal.Cylinders
public import Ideal.Param

/-! # Small pieces in a tower

The alphabet consists of small subsets of naturals, ordered by inclusion
and given the discrete topology. A stream codes one small piece per level,
intersected with that level before taking the union.
-/

@[expose] public section

open Set Filter Topology

namespace TallIdeal

variable {I : Set (Set ℕ)}

/-- One letter of the alphabet of small sets. -/
structure Cell (hI : Law I) where
  val : Set ℕ
  small : val ∈ I

variable {hI : Law I}

instance : PartialOrder (Cell hI) :=
  PartialOrder.lift Cell.val (by
    rintro ⟨s, hs⟩ ⟨t, ht⟩ h
    change s = t at h
    subst t
    rfl)

instance : OrderBot (Cell hI) where
  bot := ⟨∅, hI.finite Set.finite_empty⟩
  bot_le _ := Set.empty_subset _

instance : TopologicalSpace (Cell hI) := ⊥
instance : DiscreteTopology (Cell hI) := ⟨rfl⟩

/-- The row space, homeomorphic to any finite nonzero power of itself. -/
abbrev Row (hI : Law I) := ℕ → Cell hI

namespace Tower

variable {R : Set ℕ} {U : Ultrafilter ℕ} (t : Tower I R U)

/-- Union of the pieces of a row along their tower levels. -/
def collect (x : Row hI) : Set ℕ := ⋃ i, (x i).val ∩ t.A i

theorem collect_small (x : Row hI) : t.collect x ∈ I :=
  t.small _ (fun _ => inter_subset_right)
    (fun i => hI.lower inter_subset_left (x i).small)

theorem collect_sub (x : Row hI) : t.collect x ⊆ R :=
  iUnion_subset fun i => inter_subset_right.trans (t.sub i)

theorem collect_mono : Monotone (t.collect (hI := hI)) := by
  intro x y h
  exact iUnion_mono fun i _ hi => ⟨h i hi.1, hi.2⟩

/-- Membership of j only depends on letters of index at most j. -/
theorem collect_bits : ClopenBits (t.collect (hI := hI)) := by
  intro j
  let E (i : ℕ) := {x : Row hI | j ∈ (x i).val ∩ t.A i}
  have he : {x : Row hI | j ∈ t.collect x} = ⋃ i ∈ Finset.range (j+1), E i := by
    ext x
    simp only [mem_ofPred, collect, mem_iUnion, Finset.mem_range, E]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, Nat.lt_succ_of_le (t.above i j hi.2), hi⟩
    · rintro ⟨i, -, hi⟩
      exact ⟨i, hi⟩
  rw [he]
  exact isClopen_biUnion_finset fun i _ =>
    (isClopen_discrete {a : Cell hI | j ∈ a.val ∩ t.A i}).preimage (continuous_apply i)

/-- Replacing a pinned empty letter with a subset of its level simply
adjoins that set to the collected output. -/
theorem collect_fixNext (q : Row hI) (n : ℕ) (a : Cell hI) (ha : a.val ⊆ t.A n)
    (x : Row hI) :
    t.collect (fixNext q n a x) = t.collect (fixNext q n ⊥ x) ∪ a.val := by
  ext j
  simp only [collect, mem_union, mem_iUnion, mem_inter_iff]
  constructor
  · rintro ⟨i, hi, hj⟩
    by_cases he : i = n
    · subst i
      rw [fixNext_here] at hi
      exact Or.inr hi
    · rw [fixNext_other q he a ⊥] at hi
      exact Or.inl ⟨i, hi, hj⟩
  · rintro (⟨i, hi, hj⟩ | hj)
    · by_cases he : i = n
      · subst i
        rw [fixNext_here] at hi
        exact (Set.notMem_empty j hi).elim
      · rw [fixNext_other q he ⊥ a] at hi
        exact ⟨i, hi, hj⟩
    · exact ⟨n, by rw [fixNext_here]; exact hj, ha hj⟩

/-- Keep the old contribution from the first stream and use the second
stream to provide additional output from the tower. -/
def mix (G : Row hI → Set ℕ) (z : Row hI × Row hI) : Set ℕ :=
  G z.1 ∪ t.collect z.2

theorem mix_mono {G : Row hI → Set ℕ} (hG : Monotone G) : Monotone (t.mix G) := by
  intro x y h
  exact union_subset_union (hG h.1) (t.collect_mono h.2)

theorem mix_bits {G : Row hI → Set ℕ} (hG : ClopenBits G) : ClopenBits (t.mix G) :=
  (hG.comp continuous_fst).union (t.collect_bits.comp continuous_snd)

theorem mix_slice (G : Row hI → Set ℕ) (p q : Row hI) (m n : ℕ)
    (a : Cell hI) (ha : a.val ⊆ t.A n) (x : Row hI) :
    t.mix G (slice p q m n a x) = t.mix G (slice p q m n ⊥ x) ∪ a.val := by
  change G (pin p m (splitRows _ x).1) ∪ t.collect (fixNext q n a (splitRows _ x).2) =
    G (pin p m (splitRows _ x).1) ∪ t.collect (fixNext q n ⊥ (splitRows _ x).2) ∪ a.val
  rw [t.collect_fixNext q n a ha, union_assoc]

end Tower

end TallIdeal
