import Mathlib.SetTheory.Ordinal.Exponential
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Ordinal
open scoped Ordinal InitialSeg
noncomputable section

variable (R : Nat→Nat→Prop) [IsWellOrder Nat R]

def relation (I : Nat→Prop) (x y : {n // I n}) : Prop := R x.val y.val

instance subsetWO (I : Nat→Prop) : IsWellOrder {n // I n} (relation R I) where
  wf := InvImage.wf Subtype.val (IsWellOrder.wf (r:=R))
  trichotomous a b ha hb := by
    rcases trichotomous_of R a.val b.val with hh|hh|hh
    · exact False.elim (ha hh)
    · exact Subtype.ext hh
    · exact False.elim (hb hh)

def orderType (I : Nat→Prop) : Ordinal.{0} := Ordinal.type (relation R I)

theorem subsetType {I J : Nat→Prop} (h : ∀ x,I x→J x) : orderType R I≤orderType R J := by
  let e : relation R I ↪r relation R J := {
    toFun := fun x=>⟨x.val,h _ x.property⟩
    inj' := fun a b he=>Subtype.ext (congrArg (fun x : {n // J n}=>x.val) he)
    map_rel_iff' := by intro a b; rfl }
  exact e.ordinal_type_le

theorem emptyType {I : Nat→Prop} (h : ∀ x,¬I x) : orderType R I=0 := by
  have : IsEmpty {n // I n} := ⟨fun x=>h _ x.property⟩
  exact (Ordinal.type_eq_zero_iff_isEmpty).2 this

private theorem orderLabelBound {I : Nat→Prop} (a : Ordinal.{0})
    (f : {n // I n}→Ordinal.{0}) (hs : ∀ x y,relation R I x y→f x<f y) (hb : ∀ x,f x<a) : orderType R I≤a := by
  let e : relation R I ↪r (fun x y : a.ToType=>x<y) := RelEmbedding.ofMonotone
    (fun x=>Ordinal.ToType.mk ⟨f x,hb x⟩) (fun x y hh=>Ordinal.ToType.mk.lt_iff_lt.mpr (hs _ _ hh))
  exact (e.ordinal_type_le.trans_eq (Ordinal.type_toType a))

theorem orderedUnionBound {I L U : Nat→Prop} (h : ∀ x,I x→L x∨U x)
    (ordered : ∀ x y,L x→U y→R x y) : orderType R I≤orderType R L+orderType R U := by
  classical
  let f (x : {n // I n}) : Ordinal.{0} := if hL : L x.val then Ordinal.typein (relation R L) ⟨x.val,hL⟩
    else orderType R L+Ordinal.typein (relation R U) ⟨x.val,(h _ x.property).resolve_left hL⟩
  apply orderLabelBound R _ f
  · intro x y hxy
    unfold f
    split <;> split
    · exact (Ordinal.typein_lt_typein _).2 hxy
    · rename_i hx hy
      exact (Ordinal.typein_lt_type _ _).trans_le le_self_add
    · rename_i hx hy
      exact False.elim ((IsWellOrder.wf (r:=R)).asymmetric _ _ hxy (ordered _ _ hy ((h _ x.property).resolve_left hx)))
    · apply add_lt_add_right; apply (Ordinal.typein_lt_typein (relation R U)).2; exact hxy
  · intro x
    unfold f
    split
    · exact (Ordinal.typein_lt_type _ _).trans_le le_self_add
    · exact add_lt_add_right (Ordinal.typein_lt_type _ _) _

/-- A proper initial part of a threshold set, at a particular member. -/
private def below (I : Nat→Prop) (y : Nat) (x : Nat) : Prop := I x ∧ R x y

private theorem belowTypein {I : Nat→Prop} (y : {n // I n}) :
    orderType R (below R I y.val)=Ordinal.typein (relation R I) y := by
  let e : relation R (below R I y.val) ≺i relation R I := {
    toRelEmbedding := {
      toFun := fun x=>⟨x.val,x.property.1⟩
      inj' := fun a b h=>Subtype.ext (congrArg (fun z : {n // I n}=>z.val) h)
      map_rel_iff' := by intro a b; rfl }
    top := y
    mem_range_iff_rel' := by
      intro x
      constructor
      · rintro ⟨z,rfl⟩; exact z.property.2
      · intro h; exact ⟨⟨x.val,x.property,h⟩,by rfl⟩ }
  exact (Ordinal.typein_top e).symm

/-- The union of nested initial sections needs no order-type sum. For
    every member choose a child set covering its entire lower cone. -/
theorem initialCoverBound {I : Nat→Prop} (a : Ordinal.{0})
    (h : ∀ y,I y→∃ J : Nat→Prop,(∀ x,I x→R x y→J x) ∧ orderType R J<a) : orderType R I≤a := by
  by_contra! hbad
  obtain ⟨y,hy⟩ := Ordinal.typein_surj (relation R I) hbad
  obtain ⟨J,hJ,hlt⟩:=h _ y.property
  have hb := subsetType R (I:=below R I y.val) (J:=J) (fun x hx=>hJ x hx.1 hx.2)
  rw [belowTypein R y,hy] at hb
  exact (hb.trans_lt hlt).false

/-- Singleton order types do not exceed one. -/
theorem singletonTypeBound (x : Nat) : orderType R (fun y=>y=x)≤1 := by
  apply orderLabelBound R _ (fun _=>0)
  · intro a b h
    have e : a=b := Subtype.ext (a.property.trans b.property.symm)
    subst b
    exact False.elim ((IsWellOrder.wf (r:=R)).irrefl.irrefl _ h)
  · intro a; exact zero_lt_one

#print axioms orderedUnionBound
#print axioms initialCoverBound
#print axioms singletonTypeBound
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
