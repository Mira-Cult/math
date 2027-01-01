import OrdinalAnalysisAdaptersPAClockReflection436.ProperDispatchEquations
import OrdinalAnalysisAdaptersPAClockReflection436.ProperResource
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

theorem coreAuxLe (t e o c a d u l r:M):u≤ₚnodeM t e o c a d u l r := by
  unfold nodeM
  exact leTrans (fstSmall _ _) (leTrans (sndSmall _ _) (leTrans (sndSmall _ _)
    (leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (leTrans (sndSmall _ _) (sndSmall _ _))))))

theorem invertAuxLe (p:M)(h:p=logicalInvert (uM p) (dM p) (lM p)):uM p≤ₚp := by
  have e:=coreAuxLe (lit 4:M) (inversionEnd (uM p) (dM p) (endM (lM p)))
    (ordM (lM p)) (cutM (lM p)) O (dM p) (uM p) (lM p) Z
  rw [←logicalInvertExact,←h] at e
  exact e

theorem iPickExact (u A r j:M):iPick u A r j=if iPrincipal A r then u else j := by
  unfold iPick iPickPR
  simp only [eqIfE',twoE,Equations.proj,constE]
  rfl

theorem iPickBound (u A r j N:M)(hu:u≤ₚN)(hj:j≤ₚN):iPick u A r j≤ₚN := by
  rw [iPickExact]
  split <;> assumption

theorem oldAtFixed (L:CoreLeafOps)(N q p j:M)(hp:p<ₚq)(hj:j≤ₚN):
    oldAt (fixedTable L N q) q N p j=fixedCell L N p j :=
  fixedOldRead L N q p j hp (leSucc hj)

private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)

theorem fixedCellResource (L:CoreLeafOps)(N q j:M)(h:tM q=lit 1):
    fixedCell L N q j=resultM (ruleViewM Z (absLit (dM q)) (dM q)
      (cond (uM q) (memLit (dM q)) (memLit (S (dM q))))) q Z := by
  rw [fixedCellExact]
  simp only [cellValue,h,ite_true,absLit,memLit]

theorem fixedCellAcc (L:CoreLeafOps)(N q j:M)(h:tM q=lit 2):
    fixedCell L N q j=resultM (ruleViewM (lit 7) Z (dM q) Z) (lM q) (uM q) := by
  rw [fixedCellExact]
  simp only [cellValue,h,litNe 2 1 (by decide),ite_false,ite_true]

theorem fixedCellCut (L:CoreLeafOps)(N q j:M)(h:tM q=lit 3):
    fixedCell L N q j=resultM (cutView (dM q) j) (cond j (lM q) (rM q))
      (at1 Aperture.PRA.LiteralDiagonal.StepDown.identityPR (ordM q)) := by
  rw [fixedCellExact]
  simp only [cellValue,h,litNe 3 1 (by decide),litNe 3 2 (by decide),ite_false,ite_true]

theorem fixedCellInvert (L:CoreLeafOps)(N q j:M)(h:tM q=lit 4)
    (hp:lM q<ₚq)(hu:uM q≤ₚN)(hj:j≤ₚN):
    let lr:=getRule (fixedCell L N (lM q) j)
    let i:=iPick (uM q) (dM q) lr j
    let c:=fixedCell L N (lM q) i
    fixedCell L N q j=resultM (at3 iRulePR (uM q) (dM q) lr)
      (logicalInvert (uM q) (dM q) (getNext c)) (getReceipt c) := by
  dsimp only
  rw [fixedCellExact]
  simp only [cellValue,h,litNe 4 1 (by decide),litNe 4 2 (by decide),litNe 4 3 (by decide),ite_false,ite_true]
  rw [oldAtFixed _ _ _ _ _ hp hj,
    oldAtFixed _ _ _ _ _ hp (iPickBound _ _ _ _ _ hu hj)]

theorem fixedCellReduce (L:CoreLeafOps)(N q j:M)(h:tM q=lit 5)
    (hp:rM q<ₚq)(hN:O≤ₚN)(hj:j≤ₚN):
    let rj:=fixedCell L N (rM q) j
    let r0:=fixedCell L N (rM q) Z
    let r1:=fixedCell L N (rM q) O
    let rr:=getRule rj
    fixedCell L N q j=resultM (at3 rRulePR (dM q) rr j)
      (rPred (dM q) (lM q) rr (getNext rj) (getNext r0) (getNext r1) j)
      (at2 rStepPR (lM q) (getReceipt rj)) := by
  dsimp only
  rw [fixedCellExact]
  simp only [cellValue,h,litNe 5 1 (by decide),litNe 5 2 (by decide),litNe 5 3 (by decide),
    litNe 5 4 (by decide),ite_false,ite_true]
  rw [oldAtFixed _ _ _ _ _ hp hj,oldAtFixed _ _ _ _ _ hp (leZ _),oldAtFixed _ _ _ _ _ hp hN]

theorem fixedCellElim (L:CoreLeafOps)(N q j:M)(h:tM q=lit 6)
    (hp:lM q<ₚq)(hN:O≤ₚN)(hj:j≤ₚN):
    let lj:=fixedCell L N (lM q) j
    let l0:=fixedCell L N (lM q) Z
    let l1:=fixedCell L N (lM q) O
    let lr:=getRule lj
    fixedCell L N q j=resultM (eRule lr)
      (ePred lr (getNext lj) (getNext l0) (getNext l1))
      (eStep lr (getNext lj) (getNext l0) (getReceipt lj)) := by
  dsimp only
  rw [fixedCellExact]
  simp only [cellValue,h,litNe 6 1 (by decide),litNe 6 2 (by decide),litNe 6 3 (by decide),
    litNe 6 4 (by decide),litNe 6 5 (by decide),ite_false,ite_true]
  rw [oldAtFixed _ _ _ _ _ hp hj,oldAtFixed _ _ _ _ _ hp (leZ _),oldAtFixed _ _ _ _ _ hp hN]

theorem fixedCellSource (L:CoreLeafOps)(N q j:M)(h:tM q=lit 7):
    fixedCell L N q j=resultM (at2 L.rule q j) (at2 L.next q j) (at2 L.receipt q j) := by
  rw [fixedCellExact]
  simp only [cellValue,h,litNe 7 1 (by decide),litNe 7 2 (by decide),litNe 7 3 (by decide),
    litNe 7 4 (by decide),litNe 7 5 (by decide),litNe 7 6 (by decide),ite_false,ite_true]

theorem dispatchFields (L:CoreLeafOps)(q j:M):
    at2 (coreRulePR L) q j=getRule (fixedCell L (S (q⊕ₚj)) q j)∧
    at2 (corePredPR L) q j=getNext (fixedCell L (S (q⊕ₚj)) q j)∧
    at2 (coreStepPR L) q j=getReceipt (fixedCell L (S (q⊕ₚj)) q j) := by
  unfold coreRulePR corePredPR coreStepPR at2
  simp only [oneE,readResultRule,readResultNext,readResultReceipt]
  rw [show eval (dispatchPR L) (push q (push j Fin.elim0))=fixedCell L (S (q⊕ₚj)) q j from dispatchRead L q j]
  exact ⟨rfl,rfl,rfl⟩
#print axioms fixedCellInvert
#print axioms fixedCellReduce
#print axioms fixedCellElim
#print axioms dispatchFields
end PALogic.Spec.PA.Signed.Preproof
