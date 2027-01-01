import WellFoundedRanks.TreeChild
import Mathlib.SetTheory.Ordinal.Rank

namespace Aperture.Tree
open Ordinal

/-- Standard Mathlib rank of the actual immediate-child relation, not
a second recursively assigned ordinal notation. -/
noncomputable def ordinalRank (t : Tree Nat) : Ordinal.{0} :=
  @WellFounded.rank _ Child (childWF Nat) t

theorem ordinalRankLeaf : ordinalRank .leaf = 0 := by
  unfold ordinalRank
  rw [@WellFounded.rank_eq _ Child (childWF Nat)]
  apply le_antisymm _ zero_le
  apply Ordinal.iSup_le
  intro y
  exact False.elim y.property

theorem ordinalRankNode (f : Nat→Tree Nat) :
    ordinalRank (.node f) = ⨆ n, ordinalRank (f n)+1 := by
  unfold ordinalRank
  rw [@WellFounded.rank_eq _ Child (childWF Nat)]
  apply le_antisymm
  · apply Ordinal.iSup_le
    rintro ⟨y,hy⟩
    obtain ⟨i,rfl⟩ := hy
    rw [Order.succ_eq_add_one]
    exact Ordinal.le_iSup (fun i=>@WellFounded.rank _ Child (childWF Nat) (f i)+1) i
  · apply Ordinal.iSup_le
    intro i
    have h := Ordinal.le_iSup (fun y : {b // Child b (.node f)} =>
      Order.succ (@WellFounded.rank _ Child (childWF Nat) y.val)) ⟨f i,⟨i,rfl⟩⟩
    simpa only [Order.succ_eq_add_one] using h

#print axioms ordinalRankLeaf
#print axioms ordinalRankNode
end Aperture.Tree
