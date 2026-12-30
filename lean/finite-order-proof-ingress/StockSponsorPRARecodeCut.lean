import StockSponsorPRARecodePlain

/-!
**Search terms** · actual source cut | common pivot | ordered left and right numerical results
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

namespace StockSponsor.PRA.Recode
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair constant eqIf)
open Aperture.PRA
open Aperture.PRA.Finite
open Aperture.PRA.Finite.Printer (nodeN)
open StockModelSourceGrammar (Parsed)
open StockIndexedUnifiedPRArithmetic (field)
variable {M : Type} [Ops M] [Model M]

open Checker
open StockWordFields (nth)
open StockD4SourceHeight (left right)
open StockModelCutInference (seqM)
open StockModelCutInferRow (input4)
open StockIndexedSourcePRInferAllHeads (localAll)
open StockModelSourceGrammar (Slots SlotType)
open Delayed.Roster (bumped)
attribute [local instance] Classical.propDecidable
open StockIndexedSourcePRInferLocal (localPR orRefuse wfGuard seqPR sourceUnary sourceBinary)
open StockIndexedSourcePRScope (srcField srcTag testTag)
open StockWordFields (field_model const_model)
open StockLegacyInitGate (equalEval)
open StockD4InferStrict (plainShape tag4)
open Delayed (read_head read_tail)
open StockModelCutInferRow (wfBool)
open StockRawFrameGo (fourEval)

theorem cutRow {p c l r : M} (h : Inputs 8 p c l r) :
    row p c l r = StockModelCutInference.row (wfBool (nth p 1) c) (nth p 1) l r := by
  have e := h.plain (by decide)
  unfold localPR at e
  simp (config := {decide := true}) only [testTag,equalEval,h.plainTag,const_model,
    StockStackGo.lit_eq,ite_true,ite_false] at e
  rw [fourEval,h.plainField,Equations.proj,Equations.proj,i2,i3] at e
  simp only [wfGuard,equalEval,twoE,h.plainField,incE,Equations.zero,Equations.proj,i1] at e
  exact e

theorem cut : Rule (M:=M) 8 := by
  intro p c l r h
  have e := cutRow h
  rw [StockModelCutInference.model] at e
  obtain ⟨test,e⟩ := onlyIf h.live e
  have wf : at2 StockIndexedSourcePRWell.wfPR (nth p 1) c = O := by
    unfold wfBool at test
    split at test
    · assumption
    exact False.elim (oneNeZero test.symm)
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨x,e⟩ := demand h.live e
  obtain ⟨y,e⟩ := demand h.live e
  obtain ⟨a,e⟩ := onlyIf h.live e
  obtain ⟨b,e⟩ := onlyIf h.live e
  obtain ⟨u,e⟩ := onlyIf h.live e
  obtain ⟨v,e⟩ := onlyIf h.live e
  have ok : Parsed .formula (nth p 1) := h.args.1
  apply (rule9 ..).mpr
  dsimp only
  rw [h.left (by decide) (by decide),h.right (by decide) (by decide),lSide,rSide,lSide,rSide,
    e,seqAt,sideHead x,sideTail x,sideHead y,sideTail y]
  exact ⟨typedForm _ _ ok wf,Equations.nz _,Equations.nz _,sideNz x,sideNz y,
    congrArg fm a,congrArg fm b,congrArg side u,congrArg side v,rfl⟩

#print axioms cutRow
#print axioms cut
end StockSponsor.PRA.Recode
