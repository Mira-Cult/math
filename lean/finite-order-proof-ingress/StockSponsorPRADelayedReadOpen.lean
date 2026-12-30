import StockSponsorPRADelayedReflRead

/-!
**Search terms** · binary relation | two successive openings | equality at arbitrary sort
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Linked
open Aperture.Bridge (PR)
open Aperture.PRA
open StockIndexedUnifiedPRScaffold (lookupPR dropPR tailPR)
open StockModelOrderedCat (size len_map)
open StockModelEmptyGuardRoster (binary_m)
open StockWordFields (nth)
open StockIndexedSourcePRScope (natPR)
open Static (Rep)
open RichGentzen (E Br Line)
open Z3Source (Ctx SortTy NumTm Tm)
open StockNatMatrixCov (NumPlan NatPair)
open Numeric (readName describePR)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {l : X → Static.Scope} {c : X → Ctx}
variable {t : X → NumTm} {h : X → Tm} {a : X → E} {s : X → SortTy} {C : X → Br}
variable {plan : X → NumPlan} {np : X → NatPair}

open Static.Occurrence (target inferAt)
open StockD4SourceRoofFactor (neg_cons)
open StockD4NominalSourceLegal (nominalScope)
open Closing (inside)
open StockModelCutInference (seqM)
open StockD4OldRootSigned (rootG)

open Static.Provider (make0 make1 make2 make3 make4)
open StockModelSourceSetRefl (rule varCode)
open RelateCodeModel.ReadRank (askJob)
open Static (tick period)
open Static.Relate (clauses)
open Numeric (eqAt)

open Numeric

theorem open_second_number (v : M) (hv : Stable v) :
    plugM v O (isNat (slot 1)) = isNat v := by
  let inv := E.conj (E.invariant (.slot 0)) (E.induct (.slot 0))
  let block := Template.shift (Z : M) inv
  have st : Numeric.Safe O block :=
    ⟨Template.wf ..,Template.close _ _ 1 (by decide)⟩
  have shape (x : M) : isNat x = eAllM O (arrM block (eApM (slot 0) (liftSlot x))) := rfl
  rw [shape,shape,plug_all,plug_arr,plug_ap,slot_rise,hv.2]
  erw [(st.mono (leStep O)).plug v,slot_unchanged v 0 2 (by decide),slot_self v 2]

theorem open_inner_eq (s a b : M) (ha : Stable a) (hb : Stable b) :
    plugM b Z (plugM a O (eqAt s (slot 1) (slot 0))) = eqAt s a b := by
  by_cases e : s = Z
  · rw [e,eqAt,eqAt,eq_nat,eq_nat,natEq,natEq,plug_conj a,plug_conj a,plug_eq a,
      open_second_number _ ha]
    erw [(safe_num_slot 0 1 (by decide)).plug a,slot_self a 1,slot_unchanged a 0 1 (by decide)]
    rw [plug_conj,plug_conj,plug_eq,open_number _ hb.2,ha.1.plug]
    erw [slot_self b 0]
    let inv := E.conj (E.invariant (.slot 0)) (E.induct (.slot 0))
    let block := Template.shift (Z : M) inv
    have st : Numeric.Safe O block :=
      ⟨Template.wf ..,Template.close _ _ 1 (by decide)⟩
    have shape : isNat a = eAllM O (arrM block (eApM (slot 0) a)) := by
      unfold isNat
      rw [ha.2]
      rfl
    rw [shape,plug_all,plug_arr,plug_ap,(ha.1.mono (leZ _)).plug]
    erw [st.plug b,slot_unchanged b 0 1 (by decide)]
  · let t := Aperture.PRA.P s
    have h (i : Nat) : liftTwice (slot i : M) = slot (i+2) := by
      unfold liftTwice slot
      rw [lift_slot,lift_slot]
      rfl
    rw [← pos e,eq_succ,eq_succ,stepEq,stepEq,h,h,liftTwice,liftTwice,ha.2,ha.2,hb.2,hb.2,
      plug_all a,plug_all a,plug_arr a,plug_iff a,plug_ap a,plug_ap a]
    erw [((safe_slots t).mono (leStep _)).plug a,slot_self a 3,
      slot_unchanged a 2 3 (by decide),slot_unchanged a 1 3 (by decide),
      slot_unchanged a 0 3 (by decide)]
    rw [plug_all,plug_all,plug_arr,plug_iff,plug_ap,plug_ap,(ha.1.mono (leZ _)).plug]
    erw [(safe_slots t).plug b,slot_self b 2,slot_unchanged b 1 2 (by decide),
      slot_unchanged b 0 2 (by decide)]

def relMatrix (s x y : M) :=
  arrM (eqAt s (slot 1) (slot 0))
    (iffM (eApM (liftTwice x) (slot 1)) (eApM (liftTwice y) (slot 0)))

theorem open_relation (s x y a b : M) (hx : Stable x) (hy : Stable y)
    (ha : Stable a) (hb : Stable b) :
    plugM b Z (plugM a O (relMatrix s x y)) =
      arrM (eqAt s a b) (iffM (eApM x a) (eApM y b)) := by
  unfold relMatrix liftTwice
  simp only [hx.2,hy.2,plug_arr,plug_iff,plug_ap,open_inner_eq _ _ _ ha hb,
    (hx.1.mono (leZ O)).plug,(hy.1.mono (leZ O)).plug,hx.1.plug,hy.1.plug]
  erw [slot_self a 1,slot_unchanged a 0 1 (by decide),slot_self b 0,ha.1.plug]

#print axioms open_inner_eq
#print axioms open_relation
end StockSponsor.PRA.Delayed.Linked
