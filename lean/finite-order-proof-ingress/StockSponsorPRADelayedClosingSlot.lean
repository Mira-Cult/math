import StockSponsorPRADelayedNominalStack
import StockSponsorPRADelayedAtom

/-!
**Search terms** · nominal stack | lookup | closing a slot under an extra binder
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

namespace Closing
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

open Static (shiftStep)
open StockIndexedUnifiedPRRawPlug (plugStep)

theorem replace_at (L i d : M) :
    at3 Static.replacement (S L) i d =
      if i <ₚ d then node1M 1 i else fetch L (i ⊖ₚ d) := by
  let g := push (S L) (push i (push d Fin.elim0))
  have g0 : g 0 = S L := rfl
  have g1 : g 1 = i := rfl
  have g2 : g 2 = d := rfl
  change eval Static.replacement g = _
  unfold Static.replacement
  rcases leOrLt d i with h|h
  · rw [ltIfFalse _ _ _ _ _ (by rw [Equations.proj,Equations.proj,g2,g1]; exact h),
      ite_eq_right (fun (lt : i <ₚ d) => notLT _ (leTrans lt h)),chooseE,Equations.proj,g0,condS]
    unfold StockIndexedUnifiedPRPaintThin.node2 StockIndexedUnifiedPRPaintThin.vector2
    simp only [chooseE,twoE,oneE,predE,subE,push_model,const_model,Equations.proj,
      Equations.zero,g0,g1,g2,predS]
    rfl
  · rw [ltIfTrue _ _ _ _ _ (by rw [Equations.proj,Equations.proj,g2,g1]; exact h),ite_eq_left h]
    unfold StockIndexedUnifiedPRArithmetic.unary
    simp only [push_model,const_model,Equations.proj,Equations.zero,g1]
    rfl

theorem replace_more (L i d v : M) (h : Named L) :
    plugM v d (at3 Static.replacement (S L) i (S d)) =
      at3 Static.replacement (S (consN v L)) i d := by
  rw [replace_at,replace_at]
  rcases leOrLt d i with le|lt
  · rw [ite_eq_right (show ¬i <ₚ d from fun e => notLT _ (leTrans e le))]
    rcases ltOrEq le with lt|e
    · have nz : i ⊖ₚ d ≠ Z := fun e => notLT _ (leTrans lt e)
      rw [ite_eq_right (fun (e : i <ₚ S d) => notLT _ (leTrans e lt)),subS]
      conv => rhs; rw [← pos nz,fetch_next]
      have a := fetch_nominal L (Aperture.PRA.P (i ⊖ₚ d)) h
      dsimp only at a
      rw [a,Numeric.plug_p]
    · subst i
      rw [ite_eq_left (show d <ₚ S d from leR _),Numeric.plug_slot,ite_eq_left rfl,subSelf,fetch_zero]
  · rw [ite_eq_left (show i <ₚ S d from leTrans lt (leStep _)),ite_eq_left lt,
      Numeric.plug_slot,ite_eq_right (fun (e : i = d) => notLT _ (e ▸ lt : d <ₚ d))]

#print axioms replace_more
end Closing
end StockSponsor.PRA.Delayed
