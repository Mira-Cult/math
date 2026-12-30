import StockD4QuantNominalAtoms
import StockSponsorPRADelayedAfterPA

/-!
**Search terms** · guard opening | de Bruijn substitution | plug under arithmetic binders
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



theorem plug_p (v d s i : M) : plugM v d (ePM s i) = ePM s i := Eigen.plug_p ..
theorem lift_p (s i : M) : liftSlot (ePM s i) = ePM s i := Eigen.up_p ..
theorem plug_slot (v d i : M) :
    plugM v d (node1M 1 i) = if i = d then v else node1M 1 i := Eigen.plug_slot ..

set_option linter.unusedSimpArgs false

theorem plug_zero (v d : M) :
    plugM v d eZeroM = eZeroM := by
  rw [plugM_rec]
  simp (config := {decide := true}) only [eZeroM,fieldM_node0_0,fieldM_node1_0,fieldM_node1_1,
    fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false]

theorem plug_succ (v d a : M) :
    plugM v d (eSuccM a) = eSuccM (plugM v d a) := by
  rw [plugM_rec]
  simp (config := {decide := true}) only [eSuccM,fieldM_node0_0,fieldM_node1_0,fieldM_node1_1,
    fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false]

theorem plug_add (v d a b : M) :
    plugM v d (eAddM a b) = eAddM (plugM v d a) (plugM v d b) := by
  rw [plugM_rec]
  simp (config := {decide := true}) only [eAddM,fieldM_node0_0,fieldM_node1_0,fieldM_node1_1,
    fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false]

theorem plug_mul (v d a b : M) :
    plugM v d (eMulM a b) = eMulM (plugM v d a) (plugM v d b) := by
  rw [plugM_rec]
  simp (config := {decide := true}) only [eMulM,fieldM_node0_0,fieldM_node1_0,fieldM_node1_1,
    fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false]

theorem plug_abs (v d s a : M) :
    plugM v d (eAbsM s a) = eAbsM s (plugM v (S d) a) := by
  rw [plugM_rec]
  simp (config := {decide := true}) only [eAbsM,fieldM_node0_0,fieldM_node1_0,fieldM_node1_1,
    fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false]

theorem plug_bot (v d : M) :
    plugM v d eBotM = eBotM := by
  rw [plugM_rec]
  simp (config := {decide := true}) only [eBotM,fieldM_node0_0,fieldM_node1_0,fieldM_node1_1,
    fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false]

theorem plug_eq (v d a b : M) :
    plugM v d (eEqM a b) = eEqM (plugM v d a) (plugM v d b) := by
  rw [plugM_rec]
  simp (config := {decide := true}) only [eEqM,fieldM_node0_0,fieldM_node1_0,fieldM_node1_1,
    fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false]

theorem plug_ap (v d a b : M) :
    plugM v d (eApM a b) = eApM (plugM v d a) (plugM v d b) := by
  rw [plugM_rec]
  simp (config := {decide := true}) only [eApM,fieldM_node0_0,fieldM_node1_0,fieldM_node1_1,
    fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false]

theorem plug_neg (v d a : M) :
    plugM v d (eNegM a) = eNegM (plugM v d a) := by
  rw [plugM_rec]
  simp (config := {decide := true}) only [eNegM,fieldM_node0_0,fieldM_node1_0,fieldM_node1_1,
    fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false]

theorem plug_conj (v d a b : M) :
    plugM v d (eConjM a b) = eConjM (plugM v d a) (plugM v d b) := by
  rw [plugM_rec]
  simp (config := {decide := true}) only [eConjM,fieldM_node0_0,fieldM_node1_0,fieldM_node1_1,
    fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false]

theorem plug_all (v d s a : M) :
    plugM v d (eAllM s a) = eAllM s (plugM v (S d) a) := by
  rw [plugM_rec]
  simp (config := {decide := true}) only [eAllM,fieldM_node0_0,fieldM_node1_0,fieldM_node1_1,
    fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false]

theorem plug_arr (v d a b : M) :
    plugM v d (arrM a b) = arrM (plugM v d a) (plugM v d b) := by
  simp only [arrM,plug_neg,plug_conj]

theorem plug_iff (v d a b : M) :
    plugM v d (iffM a b) = iffM (plugM v d a) (plugM v d b) := by
  simp only [iffM,plug_arr,plug_conj]

#print axioms plug_all
#print axioms plug_arr
#print axioms plug_iff
end Numeric
end StockSponsor.PRA.Delayed
