import StockD4LeafInfer
import StockD4SourceHeight
import StockSponsorPRACoding
import StockModelCutHeader
import StockModelCutInferRow

/-! Actual q25 leaf inference, over any PRA model. The root and call
routing use the existing original-source interface. This file merely
opens the two real strict gates and the real raw Ind formula circuit;
it neither substitutes semantic predicates nor supplies a provider tree. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.IndIngress
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair sub)
open Aperture.PRA
open StockSponsor.PRA
open StockIndexedSourcePRInferTheory (theoryPR strict right seqPR four tmConst numConst litNode)
open StockIndexedSourcePRNumTransform (src2 buildNode)
open StockIndexedSourcePRLift (fullLiftPR)
open StockIndexedSourcePRSubst (fullSubPR)
open StockIndexedSourcePRScope (srcField srcTag testTag)
open StockIndexedSourcePRTermCheck (allowed)
open StockIndexedSourcePRWell (wfPR)
open StockIndexedUnifiedPRTableAt (three)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockD4LeafInfer (tag_eval arg_eval firstArg four_actual)
open StockModelCutInferRow (input4)
open StockModelCutInference (seqM)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open Z3Source (Tm NumTm)

variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

abbrev zeroTerm : Tm := .num .zero
abbrev succSlotTerm : Tm := .num (.succ (.var 0))

def zeroTermWord : M := node1M 0 (node0M 1)
def succSlotTermWord : M := node1M 0 (node1M 2 (node1M 0 Z))

private theorem zeroSourceEval {n : Nat} (v : Fin n → M) :
    eval (tmConst zeroTerm) v = (zeroTermWord : M) := by
  simp only [tmConst,numConst,litNode,buildNode,List.foldr,incE,pairE,const_model,
    pushE,Equations.zero,zeroTermWord] <;> rfl

private theorem succSlotSourceEval {n : Nat} (v : Fin n → M) :
    eval (tmConst succSlotTerm) v = (succSlotTermWord : M) := by
  simp only [tmConst,numConst,litNode,buildNode,List.foldr,incE,pairE,const_model,
    pushE,Equations.zero,succSlotTermWord] <;> rfl

def rawIndFormula (a : M) : M :=
  let base := eval fullSubPR (input4 a Z Z zeroTermWord)
  let shifted := at3 fullLiftPR a Z O
  let step := eval fullSubPR (input4 shifted Z Z succSlotTermWord)
  node2M 4 base (node2M 4 (node2M 7 Z (node2M 4 a step)) (node2M 7 Z a))

def indFormulaCircuit {n : Nat} (a : PR n) : PR n :=
  src2 4 (four fullSubPR a .zero .zero (tmConst zeroTerm))
    (src2 4
      (src2 7 .zero (src2 4 a
        (four fullSubPR (three fullLiftPR a .zero (inc .zero)) .zero .zero
          (tmConst succSlotTerm))))
      (src2 7 .zero a))

theorem sourceBinaryEval {n : Nat} (tag : Nat) (a b : PR n) (v : Fin n → M) :
    eval (src2 tag a b) v = node2M tag (eval a v) (eval b v) := by
  rw [src2,buildNode,incE,pairE,const_model,pushE,pushE,Equations.zero] <;> rfl

theorem indFormulaCircuitEval {n : Nat} (a : PR n) (v : Fin n → M) :
    eval (indFormulaCircuit a) v = rawIndFormula (eval a v) := by
  unfold indFormulaCircuit rawIndFormula
  simp only [sourceBinaryEval,four_actual,StockModelCutHeader.threeE,zeroSourceEval,succSlotSourceEval,
    Equations.zero,incE] <;> rfl

def natGuard (c : M) : M :=
  cond (O ⊖ₚ at1 lenPR c) O Z

def matrixGuard (a c : M) : M :=
  at2 wfPR a (at1 StockIndexedSourcePRContext.pushPR (pairN c Z))

theorem indRightWord {n : Nat} (a : PR n) (v : Fin n → M) :
    eval (right (indFormulaCircuit a)) v = seqM Z (consN (rawIndFormula (eval a v)) Z) := by
  rw [right,seqPR,pushE,pushE,pushE,Equations.zero,indFormulaCircuitEval] <;> rfl

theorem actualIndLocal (p c : M) (nz : p ≠ Z) (selected : Aperture.PRA.head p = lit 25) :
    at2 (theoryPR fullLiftPR fullSubPR) p c =
      if natGuard c = O then
        if matrixGuard (firstArg p) c = O then
          seqM Z (consN (rawIndFormula (firstArg p)) Z)
        else Z
      else Z := by
  let v := push p (push c Fin.elim0)
  let matrix : PR 2 := srcField (.proj 0) 0
  have tag : eval (srcTag (.proj 0)) v = lit 25 := by
    erw [tag_eval,Equations.proj]
    exact (StockD4SourceHeight.tag_head p nz).trans selected
  have a : eval matrix v = firstArg p := by
    change eval (StockIndexedSourcePRBounds.srcField (.proj 0) 0) v = _
    rw [arg_eval,Equations.proj] <;> rfl
  have n : eval (allowed .zero (.proj 1)) v = natGuard c := by
    rw [allowed,chooseE,subE,incE,oneE,Equations.proj,Equations.zero] <;> rfl
  have g : eval (two wfPR matrix
      (one StockIndexedSourcePRContext.pushPR (pair (.proj 1) .zero))) v =
      matrixGuard (firstArg p) c := by
    rw [twoE,oneE,pairE,Equations.proj,Equations.zero,a] <;> rfl
  have w := indRightWord matrix v
  rw [a] at w
  change eval (theoryPR fullLiftPR fullSubPR) v = _
  unfold theoryPR
  simp (config := {decide := true}) only [testTag,equalEval,tag,const_model,StockStackGo.lit_eq,
    ite_true,ite_false,strict,Equations.zero,incE]
  change (if eval (allowed .zero (.proj 1)) v = O then
    if eval (two wfPR matrix (one StockIndexedSourcePRContext.pushPR (pair (.proj 1) .zero))) v = O
      then eval (right (indFormulaCircuit matrix)) v else Z
    else Z) = _
  rw [n,g,w]

#print axioms indFormulaCircuitEval
#print axioms actualIndLocal
end StockSponsor.PRA.Delayed.IndIngress
