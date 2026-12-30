import StockSponsorPRADelayedLift

/-!
**Search terms** · arithmetical guard | E.number | equation program zero branch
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

variable {a b : X → E}
def slot (i : Nat) : M := node1M 1 (lit i)

theorem slot_eval {j : X → Nat} (p : Rep u j) (x : M) :
    at1 p.E_slot.out.pr x = node1M 1 (at1 p.out.pr x) := args1_M _ _ _

theorem up_eval (p : Rep u a) (x : M) :
    at1 ((Rep.K 0).E_up p).out.pr x = liftSlot (at1 p.out.pr x) := by
  rw [Rep.E_up,Rep.renameAt,Calc_combine_M,Calc_zip_M,Rep.nat,Rep_K_M,Rep.none,Calc_K_M,lit_zero]
  rfl

def isNat (x : M) :=
  let i := slot 0
  let j := slot 1
  let k := slot 2
  let a := eApM k j
  let b := eApM k i
  let inv := eAllM Z (eAllM Z (arrM (eEqM j i) (eConjM (arrM a b) (arrM b a))))
  let ind := eConjM (eApM i eZeroM)
    (eAllM Z (arrM (eApM j i) (eApM j (eSuccM i))))
  eAllM O (arrM (eConjM inv ind) (eApM i (liftSlot x)))

def natEq (x y : M) := eConjM (isNat x) (eConjM (isNat y) (eEqM x y))

theorem isNat_eval (p : Rep u a) (x : M) :
    at1 p.E_number.out.pr x = isNat (at1 p.out.pr x) := by
  let z := Rep.K (u:=u) 0
  let i := z.E_slot
  let j := (Rep.K (u:=u) 1).E_slot
  let k := z.E_up (z.E_up i)
  let v := k.E_ap j
  let w := k.E_ap i
  let inv := z.E_all (z.E_all ((j.E_eq i).E_arr ((v.E_arr w).E_conj (w.E_arr v))))
  let ind := (i.E_ap Rep.E_zero).E_conj
    (z.E_all (((z.E_up i).E_ap i).E_arr ((z.E_up i).E_ap i.E_succ)))
  change at1 ((Rep.K 1).E_all ((inv.E_conj ind).E_arr (i.E_ap (z.E_up p)))).out.pr x = _
  unfold inv ind v w k i j z
  simp only [Rep_E_all_M,arr_rep,Rep_E_conj_M,Rep_E_ap_M,Rep_E_eq_M,
    Rep_E_succ_M,Rep_E_zero_M,up_eval,slot_eval,Rep_K_M,lift_slot]
  rfl

theorem guard_eval (g : Rep u s) (p : Rep u a) (x : M) (z : at1 g.out.pr x = Z) :
    at1 (g.E_guard p).out.pr x = isNat (at1 p.out.pr x) := by
  rw [Rep.E_guard,Calc_change_M,Calc_pick_M,Calc_K_M,lit_zero,z,ite_eq_left rfl,isNat_eval]

#print axioms isNat_eval
#print axioms guard_eval
end Numeric
end StockSponsor.PRA.Delayed
