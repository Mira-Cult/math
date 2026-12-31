import Mathlib.SetTheory.Ordinal.Family
import GradedClocks.Internal.ApertureOrder
open Ordinal Aperture Aperture.Descent Aperture.Tree
namespace NativeQuery.TreeOrdinalInterpretation
noncomputable section
def rank : Tree Nat → Ordinal.{0}
  | .leaf => 0
  | .node f => ⨆ i, rank (f i)+1
theorem mono {t u : Tree Nat} (h : t ≼ u) : rank t≤rank u := by
  induction t generalizing u with
  | leaf => exact bot_le
  | node f ih =>
    cases u with
    | leaf => exact False.elim h
    | node g =>
      change (⨆ i, rank (f i)+1) ≤ ⨆ j, rank (g j)+1
      apply Ordinal.iSup_le
      intro i
      obtain ⟨j,hj⟩ := h i
      exact le_trans (add_le_add (ih i hj) (le_refl _)) (Ordinal.le_iSup (fun k => rank (g k)+1) j)
instance orderWO (E : Order) : IsWellOrder Nat E.lt where
  wf := E.wf
  trichotomous a b h k := by
    rcases E.total a b with e|e|e
    · exact e
    · exact False.elim (h e)
    · exact False.elim (k e)
def segmentRank (E : Order) (A : Segment) : Ordinal.{0} :=
  ⨆ x : {x : Nat // A x}, Ordinal.typein E.lt x.val+1
theorem segmentBelow (E : Order) (x : Nat) :
    segmentRank E (below E x) = Ordinal.typein E.lt x := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro y
    exact Order.add_one_le_iff.mpr ((Ordinal.typein_lt_typein (r:=E.lt)).mpr y.property)
  · by_contra! h
    obtain ⟨y,hy⟩ := Ordinal.typein_surj E.lt (lt_trans h (Ordinal.typein_lt_type _ _))
    have hyx : E.lt y x := (Ordinal.typein_lt_typein (r:=E.lt)).mp (hy ▸ h)
    have b := Ordinal.le_iSup (fun z : {z : Nat // below E x z} => Ordinal.typein E.lt z.val+1) ⟨y,hyx⟩
    change Ordinal.typein E.lt y+1 ≤ segmentRank E (below E x) at b
    rw [hy] at b
    exact (not_le_of_gt (lt_add_one _)) b
theorem segmentWhole (E : Order) :
    segmentRank E whole = Ordinal.type E.lt := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro y
    exact Order.add_one_le_iff.mpr (Ordinal.typein_lt_type _ _)
  · by_contra! h
    obtain ⟨y,hy⟩ := Ordinal.typein_surj E.lt h
    have b := Ordinal.le_iSup (fun z : {z : Nat // whole z} => Ordinal.typein E.lt z.val+1) ⟨y,trivial⟩
    change Ordinal.typein E.lt y+1 ≤ segmentRank E whole at b
    rw [hy] at b
    exact (not_le_of_gt (lt_add_one _)) b
theorem boundedRank (E : Order) {t : Tree Nat} {A : Segment}
    (h : bounded E t A) : rank t≤segmentRank E A := by
  induction t generalizing A with
  | leaf => exact bot_le
  | node f ih =>
    apply Ordinal.iSup_le
    intro i
    obtain ⟨x,hx,hb⟩ := h i
    have a := ih i hb
    rw [segmentBelow] at a
    exact le_trans (add_le_add a (le_refl _))
      (Ordinal.le_iSup (fun z : {z : Nat // A z} => Ordinal.typein E.lt z.val+1) ⟨x,hx⟩)
theorem coversRank (E : Order) {t : Tree Nat} {A : Segment}
    (h : covers E t A) : segmentRank E A≤rank t := by
  induction t generalizing A with
  | leaf =>
    apply Ordinal.iSup_le
    intro x
    exact False.elim (h x.val x.property)
  | node f ih =>
    apply Ordinal.iSup_le
    intro x
    obtain ⟨i,hi⟩ := h x.val x.property
    have a := ih i hi
    rw [segmentBelow] at a
    exact le_trans (add_le_add a (le_refl _)) (Ordinal.le_iSup (fun j => rank (f j)+1) i)
theorem descentRank (E : Order) : rank (descent E)=Ordinal.type E.lt := by
  have lo := coversRank E (rootCovers E)
  have hi := boundedRank E (rootBound E)
  rw [segmentWhole] at lo hi
  exact le_antisymm hi lo
theorem positionRank (E : Order) (x : Nat) :
    rank (Aperture.Descent.position E x)=Ordinal.typein E.lt x := by
  have lo := coversRank E (Aperture.Descent.positionSpec E x).2
  have hi := boundedRank E (Aperture.Descent.positionSpec E x).1
  rw [segmentBelow] at lo hi
  exact le_antisymm hi lo
#print axioms positionRank
#print axioms mono
#print axioms descentRank
end
end NativeQuery.TreeOrdinalInterpretation
