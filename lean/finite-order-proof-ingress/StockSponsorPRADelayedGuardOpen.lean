import StockD4QuantNominalAtoms
import StockSponsorPRADelayedSafe

/-!
**Search terms** · internal equality at relative slots | guard substitution | arbitrary sort induction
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



theorem safe_num_slot (i k : Nat) (lt : i < k) :
    Safe (lit k : M) (isNat (slot i)) := by
  have e : isNat (slot i) = shift (Z : M) (E.number (.slot i)) := by
    unfold isNat slot
    rw [lift_slot]
    rfl
  rw [e]
  refine ⟨Template.wf ..,Template.close _ _ _ ?_⟩
  have v : Template.closed (E.number (.slot i)) k =
      decide (i+1 < k+1) := by
    simp [E.number,E.up,E.induct,E.invariant,E.up2,E.arr,E.iff,Template.closed]
  rw [v]; exact decide_eq_true (by omega)

theorem safe_slots (s : M) :
    Safe (lit 2) (eqAt s (slot 1) (slot 0)) := by
  refine Model.induction (fun t => Safe (lit 2) (eqAt t (slot 1) (slot 0)))
    (by unfold Safe wfEM closedEM eqAt; pra_matrix) ?_ ?_ s
  · rw [eqAt,eq_nat]
    exact (safe_num_slot 1 2 (by decide)).conj ((safe_num_slot 0 2 (by decide)).conj
      ((safe_literal 1 2 (by decide)).eq (safe_literal 0 2 (by decide))))
  · intro t ih
    rw [eq_succ,stepEq]
    have u : Safe (lit 4) (eqAt t (slot 1) (slot 0)) := ih.mono (Template.lit_le (by decide))
    have j := safe_literal (M:=M) 1 4 (by decide)
    have i := safe_literal (M:=M) 0 4 (by decide)
    have a : liftTwice (slot 1 : M) = slot 3 := by
      unfold liftTwice slot; rw [lift_slot,lift_slot]; rfl
    have b : liftTwice (slot 0 : M) = slot 2 := by
      unfold liftTwice slot; rw [lift_slot,lift_slot]; rfl
    rw [a,b]
    apply Safe.all
    apply Safe.all
    exact u.arr (((safe_literal 3 4 (by decide)).ap j).iff ((safe_literal 2 4 (by decide)).ap i))

theorem slot_unchanged (v : M) (i j : Nat) (ne : i ≠ j) :
    plugM v (lit j) (slot i) = slot i := by
  rw [slot,plug_slot,ite_eq_right (lit_ne ne)]

theorem slot_self (v : M) (i : Nat) : plugM v (lit i) (slot i) = v := by
  rw [slot,plug_slot,ite_eq_left rfl]

theorem open_number (v : M) (fixed : liftSlot v = v) :
    plugM v Z (isNat (slot 0)) = isNat v := by
  let inv := E.conj (E.invariant (.slot 0)) (E.induct (.slot 0))
  let block := shift (Z : M) inv
  have st : Safe O block :=
    ⟨Template.wf ..,Template.close _ _ 1 (by decide)⟩
  have shape (x : M) : isNat x = eAllM O (arrM block (eApM (slot 0) (liftSlot x))) := rfl
  rw [shape,shape,plug_all,plug_arr,plug_ap,guard_shift,fixed]
  erw [st.plug v,slot_unchanged v 0 1 (by decide),slot_self v 1]

theorem open_guard (s v : M) (fixed : liftSlot v = v) :
    plugM v Z (guard s (slot 0)) = guard s v := by
  by_cases e : s = Z
  · rw [e,guard,guard,condZ,condZ,open_number _ fixed]
  · let t := Aperture.PRA.P s
    have a : liftTwice (slot 0 : M) = slot 2 := by
      unfold liftTwice slot; rw [lift_slot,lift_slot]; rfl
    have b : liftTwice v = v := by rw [liftTwice,fixed,fixed]
    rw [guard,guard,condNZ e,condNZ e,← pos e,eq_succ,eq_succ,stepEq,stepEq,
      a,b,plug_all,plug_all,plug_arr,plug_iff,plug_ap,plug_ap]
    erw [(safe_slots t).plug v,slot_self v 2,slot_unchanged v 1 2 (by decide),
      slot_unchanged v 0 2 (by decide)]

#print axioms safe_slots
#print axioms open_guard
end Numeric
end StockSponsor.PRA.Delayed
