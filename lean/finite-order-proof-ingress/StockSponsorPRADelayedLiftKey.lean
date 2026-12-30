import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedFormCase

/-!
**Search terms** · fullLiftPR | variable depth | lifted formula table index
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


open StockIndexedSourcePRNumTransform (numPR numStep src1 src2 buildNode shiftNPR substNPR substNVar shiftTmPR)


open StockIndexedSourcePRSubst (termSubPR termStep)
open StockIndexedSourcePRScope (levelPR)
open StockIndexedSourcePRTermCheck (termHasPR)
open StockModelSourceGrammar (Parsed)

open StockIndexedSourcePRSubst (fullSubPR fstep src3)

open StockIndexedSourcePRLift (numLiftVar numLiftPR tmLiftPR lstep fullLiftPR liftVectorPR seqLiftPR)

def liftAt (s a k : M) := at2 (appendAt lstep) (pairN a k) s
def liftFetch (s a k b i : M) :=
  valAtM (pairN a k ⊖ₚ S (pairN b i)) (at2 (tableAt lstep) (pairN a k) s)

theorem liftFetch_lt (s a k b i : M) (lt : pairN b i <ₚ pairN a k) :
    liftFetch s a k b i = liftAt s b i := priorM_tableAtM _ _ lt

theorem lift_step (s a k : M) :
    let t := fieldM a 0
    let x := fieldM a 1
    let y := fieldM a 2
    let hit := fun z => at3 tmLiftPR z s k
    let l := liftFetch s a k x k
    let r := liftFetch s a k y k
    let under := liftFetch s a k y (if s = x then S k else k)
    liftAt s a k = if t = lit 0 then a
      else if t = lit 1 then node3M 1 x (hit y) (hit (fieldM a 3))
      else if t = lit 2 then node3M 2 x (hit y) (hit (fieldM a 3))
      else if t = lit 3 then node1M 3 l
      else if t = lit 4 then node2M 4 l r
      else if t = lit 5 then node2M 5 l r
      else if t = lit 6 then node2M 6 l r
      else if t = lit 7 then node2M 7 x under else node2M 8 x under := by
  intro t x y hit l r under
  let tab := at2 (tableAt lstep) (pairN a k) s
  let g := push (pairN a k) (push tab (push s Fin.elim0))
  have g0 : g 0 = pairN a k := rfl
  have g1 : g 1 = tab := rfl
  have g2 : g 2 = s := rfl
  rw [liftAt,appendAt_eq]
  change eval lstep g = _
  unfold lstep
  simp only [testTag,equalEval,source_tag,source_field,src_one,src_two,src_three,
    threeE,priorE,pairE,incE,oneE,fE,gE,Equations.proj,g0,g1,g2,
    fstPair,sndPair,const_model]
  rfl


#print axioms lift_step
end Numeric
end StockSponsor.PRA.Delayed
