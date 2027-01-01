import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceLoopMeta
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceLoopData
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

open Induction in
theorem loopChildData (p i d N:M)(h:ProperLoop.SourceGuard p d)
    (old:coreCap leafCapPR (UnifiedSource.leafM (lit 4) p d)≤ₚN)(one:O≤ₚN):
    let q:=loopChildM p i d
    properCore leafCheckPR q∧ordM q=ProperLoop.commonRank p∧cutM q≤ₚsyntaxBudget d∧accM q=Z∧
      coreCap leafCapPR q≤ₚN∧withExtras (ruleExtras (ProperLoop.ruleM p i)) (Induction.endM p) (Preproof.endM q):=by
  dsimp only
  unfold loopChildM
  by_cases t:modeM p=O∧i=Z
  · rw [ite_eq_left t,t.2]
    have pp:=UnifiedSource.loopResourcePadded p d h t.1
    dsimp only at pp
    have md:=resourceLoopPaddedMeta p d h t.1
    dsimp only at md
    have endProof:=loopResourceEnd p d h t.1
    exact ⟨oldCore _ pp.1,pp.2.1,(by rw [md.1];exact leZ _),md.2,resourceLoopPaddedCap p d N h t.1 old one,endProof⟩
  · rw [ite_eq_right t]
    have pp:=UnifiedSource.loopOrdinaryPadded p i d h
    dsimp only at pp
    have md:=ordinaryLoopPaddedMeta p i d h
    dsimp only at md
    refine ⟨oldCore _ pp.1,pp.2.1,md.1,md.2,ordinaryLoopPaddedCap p i d N h old,?_⟩
    rw [pp.2.2]
    exact loopOrdinaryEnd p i h.1 t

open Induction in
theorem loopPoint (grow:PR 1)(gg:GrowLaw (M:=M) grow)(p i d:M)(h:ProperLoop.SourceGuard p d):
    let q:=UnifiedSource.leafM (lit 4) p d
    localPoint leafCheckPR leafCapPR grow q i
      (resultM (at2 rulePR q i) (at2 predPR q i) (at2 receiptPR q i))
      (resultM (at2 rulePR q Z) (at2 predPR q Z) (at2 receiptPR q Z)):=by
  dsimp only
  have ri:=loopResult p i d
  have rz:=loopResult p Z d
  dsimp only at ri rz
  rw [ri.1,ri.2.1,ri.2.2,rz.1,rz.2.1,rz.2.2]
  let q:=UnifiedSource.leafM (lit 4) p d
  let n:=loopChildM p i d
  let r:=ProperLoop.ruleM p i
  have data:=loopRuleData p i h.1
  dsimp only at data
  have cap:=(oldCap4 p d (coreCap leafCapPR q)).mp (leR _)
  have one:O≤ₚcoreCap leafCapPR q:=by
    have l:=cap.2.1
    unfold crossBudget at l
    exact leTrans (leSucc (leZ _)) l
  have ndata:=loopChildData p i d (coreCap leafCapPR q) h (leR _) one
  have nzero:=loopChildData p Z d (coreCap leafCapPR q) h (leR _) one
  dsimp only at ndata nzero
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨loopShape p i d h,loopStable p i Z h.1,?_,?_⟩
  · unfold resourceRule
    exact ⟨fun t=> (data.2.2.2.1 t).symm ▸ cap.2.2.2,fun t=> (data.2.2.2.2 t).symm ▸ leZ _⟩
  · intro _
    refine ⟨ndata.1,?_,?_,?_,?_,?_,?_⟩
    · rw [(loopLeafFields p d).2.2.1];exact ndata.2.2.1
    · rw [(loopLeafFields p d).2.2.2,ndata.2.2.2.1];exact leR _
    · rw [(loopLeafFields p d).1];exact ndata.2.2.2.2.2
    · rw [(loopLeafFields p d).2.1]
      unfold debt
      rw [ndata.2.1]
      have paid:=ProperLoop.equalStepPaid p (receiptBoundAt leafCapPR grow q i r) h.1
      by_cases t:rtag r=lit 4
      · rw [ite_eq_left t]
        rw [ite_eq_left (data.2.2.1.mp t)] at paid
        exact paid
      · rw [ite_eq_right t]
        rw [ite_eq_right (fun tt=>t (data.2.2.1.mpr tt))] at paid
        exact paid
    · exact leTrans ndata.2.2.2.2.1 (leTrans (capMaxLeft _ _ _) (capAfterFloor _ _ gg _ _ _))
    · intro _;exact ndata.2.1.trans nzero.2.1.symm

#print axioms loopPoint
end PALogic.Spec.PA.Signed.Preproof.FullSource
