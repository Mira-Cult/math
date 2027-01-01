import ClosedOpenNumeric
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.ClockExecutableCompiler

/-! Executable zero-child canonical BH label production: numerical
prefix formation is primitive recursive, receipt search uses the
actual open-prefix checker, and the accepted receipt is unique. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis Denumerable Encodable
open Aperture.Bridge Aperture.Code Aperture.KB
open Aperture.Batch (encode decode decoded)
open TraversalPositionHost TraversalPosition TraversalPathHost TraversalPath
open Aperture.ComputabilityBridge.ExplicitCode
open Aperture.ComputabilityBridge (evalPair evalComp leftEval rightEval)
open Aperture.ComputabilityBridge.RecursiveReceipt (findEval findPred)

def stageAddressPR (b : Nat) : PR 1 :=
  inc (pair (constant 1) (inc (pair (constant 5) (pair (constant (2*b+1)) (inc (pair .zero (.proj 0)))))))

theorem stageAddressPRExact (b : Nat) (a : Address) :
    unary (stageAddressPR b) a.code=(stageAddress b a).code := by
  unfold stageAddressPR unary stageAddress
  simp only [runInc,runPair,runConstant,PR.eval,cons,Fin.cases_zero,Address.code]

def stageLabelPR (b : Nat) : PR 2 :=
  pair .zero (pair (one (stageAddressPR b) (.proj 0)) (.proj 1))

theorem stageLabelPRExact (b : Nat) (a : Address) (r : Nat) :
    test (stageLabelPR b) a.code r=labelCode 0 (stageAddress b a) r := by
  unfold test stageLabelPR
  simp only [runPair,runOne,proj0Host,proj1Host,PR.eval,cons,Fin.cases_zero,Fin.cases_succ]
  exact congrArg (fun c=>encode 0 (encode c r)) (stageAddressPRExact b a)

def stageNodePR (b : Nat) : PR 2 := inc (pair (stageLabelPR b) .zero)
theorem stageNodePRExact (b : Nat) (a : Address) (r : Nat) :
    test (stageNodePR b) a.code r=zeroNode b a r := by
  unfold stageNodePR test zeroNode indexedNodeCode
  rw [runInc,runPair]
  change encode (test (stageLabelPR b) a.code r) 0 + 1=_
  rw [stageLabelPRExact]
  rfl

def stageGate (g b a r : Nat) : Bool :=
  decide (unary (flatLabelPR g b) (test (stageLabelPR b) a r)=1)

def stageGatePR (g b : Nat) : PR 2 :=
  eqIf (one (flatLabelPR g b) (stageLabelPR b)) (constant 1) .zero (constant 1)

theorem stageGatePRExact (g b a r : Nat) :
    test (stageGatePR g b) a r=if stageGate g b a r then 0 else 1 := by
  unfold stageGatePR stageGate test unary
  rw [runEq,runOne,runConstant]
  simp only [decide_eq_true_eq]
  rfl

def stageReceiptMachine (g b : Nat) : RCode :=
  .comp (.rfind' (binaryMachine (stageGatePR g b))) (.pair .id .zero)

theorem stageReceiptMachineExact (g b a : Nat) :
    (stageReceiptMachine g b).eval a=Nat.rfind (fun r=>Part.some (stageGate g b a r)) := by
  unfold stageReceiptMachine
  change ((Nat.Partrec.Code.pair .id .zero).eval a).bind
    (Nat.Partrec.Code.rfind' (binaryMachine (stageGatePR g b))).eval=_
  rw [evalPair (Nat.Partrec.Code.eval_id _) rfl,Part.bind_some,findEval]
  have h : findPred (binaryMachine (stageGatePR g b)) a 0=(fun r=>Part.some (stageGate g b a r)) := by
    funext r
    unfold findPred
    rw [Nat.add_zero,binaryMachineEval,stageGatePRExact,Part.map_some]
    cases stageGate g b a r <;> rfl
  rw [h]
  exact Part.map_id' (fun _=>Nat.add_zero _) _

def zeroNodeMachine (g b : Nat) : RCode :=
  .comp (binaryMachine (stageNodePR b)) (.pair .id (stageReceiptMachine g b))

theorem zeroNodeMachineTotal {g b : Nat} {a : Address} (h : StageAdmits g b 0 a) (hs : atoms a=[]) :
    ∃ r,unary (flatLabelPR g b) (labelCode 0 (stageAddress b a) r)=1 ∧
      (zeroNodeMachine g b).eval a.code=Part.some (zeroNode b a r) := by
  obtain ⟨r,hr⟩:=emptyStageLabel h hs
  have hg : stageGate g b a.code r=true := by simp [stageGate,stageLabelPRExact,hr]
  obtain ⟨i,hi,_⟩:=Nat.rfind_min' (p:=stageGate g b a.code) (m:=r) hg
  -- Every successful search output is the actual canonical receipt.
  have hl : stageGate g b a.code i=true := by
    have hb := Nat.rfind_spec hi
    simpa using hb
  refine ⟨i,by simpa [stageGate,stageLabelPRExact] using hl,?_⟩
  unfold zeroNodeMachine
  apply evalComp (evalPair (Nat.Partrec.Code.eval_id _) ?_)
  · rw [binaryMachineEval,stageNodePRExact]
  · apply Part.eq_some_iff.mpr
    rw [stageReceiptMachineExact]
    exact hi

#print axioms zeroNodeMachineTotal
end NativeLongAsk.OrderSemantic.OpenAggregate
