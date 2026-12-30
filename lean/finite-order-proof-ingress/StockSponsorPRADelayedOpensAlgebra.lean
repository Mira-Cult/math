import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedOpens

/-!
**Search terms** · substitution under extensional equality | arithmetic closure | witness transport
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

namespace Numeric
open Static (Rep)
open Static.NumFold (step)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockIndexedSourcePRScope (srcTag srcField testTag)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockModelEmptyGuardRoster (binary_m)


open RichGentzen (E)
open Static (Pack)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockIndexedUnifiedPRScaffold (lookupPR)
open StockRawAppend (app app_cons app_zero)
open Aperture.Code (eqIf left right constant)

variable {X : Type} {u : X → Nat} {l : X → Static.Scope} {s : X → Z3Source.SortTy}

open Static (Task Calc Clause Branch)
open Template (numWord tmWord shift)
open Z3Source (NumTm Tm)

open Static.EqProgram (equation Data zero higher)
open Static (code)
open StockD4BotRender (menu)
open StockD4OldRootSigned (FmPR)



open StockD4NominalSourceLegal (nominalScope)


set_option linter.unusedSimpArgs false
variable {v d x y a b : M}

theorem opens_zero (v d : M) : Opens v d eZeroM eZeroM := by
  have h := stable_zero (M:=M)
  unfold Opens liftTwice
  simp only [h.2,plug_zero,and_self]

theorem lift_succ (x : M) : liftSlot (eSuccM x) =
    eSuccM (liftSlot x) := by
  rw [lift_rec _ (by rw [eSuccM,fieldM_node1_0]; exact Template.lit_le (by decide))]
  simp (config := {decide := true}) only [eSuccM,fieldM_node1_0,fieldM_node1_1,fieldM_node2_0,
    fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false]

theorem Opens.succ (h : Opens v d x y) :
    Opens v d (eSuccM x) (eSuccM y) := by
  unfold Opens liftTwice at *
  simp only [lift_succ,plug_succ,h.1,h.2.1,h.2.2,and_self]

theorem lift_add (x y : M) : liftSlot (eAddM x y) =
    eAddM (liftSlot x) (liftSlot y) := by
  rw [lift_rec _ (by rw [eAddM,fieldM_node2_0]; exact Template.lit_le (by decide))]
  simp (config := {decide := true}) only [eAddM,fieldM_node1_0,fieldM_node1_1,fieldM_node2_0,
    fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false]

theorem Opens.add (h : Opens v d x y) (k : Opens v d a b) :
    Opens v d (eAddM x a) (eAddM y b) := by
  unfold Opens liftTwice at *
  simp only [lift_add,plug_add,h.1,h.2.1,h.2.2,k.1,k.2.1,k.2.2,and_self]

theorem lift_mul (x y : M) : liftSlot (eMulM x y) =
    eMulM (liftSlot x) (liftSlot y) := by
  rw [lift_rec _ (by rw [eMulM,fieldM_node2_0]; exact Template.lit_le (by decide))]
  simp (config := {decide := true}) only [eMulM,fieldM_node1_0,fieldM_node1_1,fieldM_node2_0,
    fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false]

theorem Opens.mul (h : Opens v d x y) (k : Opens v d a b) :
    Opens v d (eMulM x a) (eMulM y b) := by
  unfold Opens liftTwice at *
  simp only [lift_mul,plug_mul,h.1,h.2.1,h.2.2,k.1,k.2.1,k.2.2,and_self]

theorem Opens.natural (h : Opens v d x y) : plugM v d (isNat x) = isNat y := by
  let inv := E.conj (E.invariant (.slot 0)) (E.induct (.slot 0))
  let block := shift (Z : M) inv
  have st : Safe O block :=
    ⟨Template.wf ..,Template.close _ _ 1 (by decide)⟩
  have shape (x : M) : isNat x = eAllM O (arrM block (eApM (slot 0) (liftSlot x))) := rfl
  have base : Safe (S d) (slot 0) := safe_slot (leSucc (leZ _))
  rw [shape,shape,plug_all,plug_arr,plug_ap,(st.mono (leSucc (leZ d))).plug,base.plug,h.2.1]

theorem Opens.equal (h : Opens v d x y) (k : Opens v d a b) (s : M) :
    plugM v d (eqAt s x a) = eqAt s y b := by
  by_cases z : s = Z
  · rw [z,eqAt,eqAt,eq_nat,eq_nat,natEq,natEq,plug_conj,plug_conj,plug_eq,
      h.natural,k.natural,h.1,k.1]
  have lo : lit 2 ≤ₚ S (S d) := leSucc (leSucc (leZ _))
  have i := (safe_literal (M:=M) 0 2 (by decide)).mono lo
  have j := (safe_literal (M:=M) 1 2 (by decide)).mono lo
  rw [← pos z,eq_succ,eq_succ,stepEq,stepEq,plug_all,plug_all,plug_arr,plug_iff,plug_ap,
    plug_ap,((safe_slots _).mono lo).plug,j.plug,i.plug,h.2.2,k.2.2]

theorem plug_guard_below (s v d : M) :
    plugM v (S d) (guard s (slot 0)) = guard s (slot 0) := by
  have h : Opens v (S d) (slot 0) (slot 0) := opens_slot _ _ _ (leSucc (leZ _))
  by_cases e : s = Z
  · rw [guard,e,condZ,h.natural]
  · rw [guard,condNZ e,h.equal h]

#print axioms Opens.equal
#print axioms plug_guard_below
end Numeric
end StockSponsor.PRA.Delayed
