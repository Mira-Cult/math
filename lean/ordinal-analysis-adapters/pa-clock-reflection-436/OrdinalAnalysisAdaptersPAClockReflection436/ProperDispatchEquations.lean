import OrdinalAnalysisAdaptersPAClockReflection436.ProperDispatchCell
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def cutView (A j:M):M:=ruleViewM (lit 6) A Z (cond j (flipM A) A)
def iPick (i A r j:M):M:=eval iPickPR (push i (push A (push r (push j Fin.elim0))))
def eRule (r:M):M:=at1 eRulePR r
def oldAt (table q N p i:M):M:=tableRead (tableRead table q p) (S N) i

noncomputable def cellValue (L:CoreLeafOps)(q j:M)(old:M→M→M):M:=
  let t:=tM q
  let A:=dM q
  let u:=uM q
  let l:=lM q
  let r:=rM q
  let lj:=old l j
  let l0:=old l Z
  let l1:=old l O
  let rj:=old r j
  let r0:=old r Z
  let r1:=old r O
  let lr:=getRule lj
  let rr:=getRule rj
  let ip:=iPick u A lr j
  let ix:=old l ip
  if t=lit 1 then resultM (ruleViewM Z (pairN (lit 3) A) A
    (cond u (pairN (lit 2) A) (pairN (lit 2) (S A)))) q Z
  else if t=lit 2 then resultM (ruleViewM (lit 7) Z A Z) l u
  else if t=lit 3 then resultM (cutView A j) (cond j l r)
    (at1 Aperture.PRA.LiteralDiagonal.StepDown.identityPR (ordM q))
  else if t=lit 4 then resultM (at3 iRulePR u A lr)
    (logicalInvert u A (getNext ix)) (getReceipt ix)
  else if t=lit 5 then resultM (at3 rRulePR A rr j)
    (rPred A l rr (getNext rj) (getNext r0) (getNext r1) j)
    (at2 rStepPR l (getReceipt rj))
  else if t=lit 6 then resultM (eRule lr)
    (ePred lr (getNext lj) (getNext l0) (getNext l1))
    (eStep lr (getNext lj) (getNext l0) (getReceipt lj))
  else if t=lit 7 then resultM (at2 L.rule q j) (at2 L.next q j) (at2 L.receipt q j)
  else Z

omit [Model M] in
theorem readResultRule (r:M):at1 resultRule r=getRule r:=rfl
theorem readResultNext (r:M):at1 resultNext r=getNext r := by
  unfold resultNext at1
  rw [oneE,fE];rfl
theorem readResultReceipt (r:M):at1 resultReceipt r=getReceipt r := by
  unfold resultReceipt at1
  rw [oneE,gE];rfl

theorem dispatchCellExact (L:CoreLeafOps)(q table N j w:M):
    eval (dispatchCell L) (cellTuple q table N j w)=cellValue L q j (oldAt table q N) := by
  unfold dispatchCell cellValue
  dsimp only
  simp only [eqIfE',evalCoreResult,ruleView,pairE,evalGetRule,evalGetNext,evalGetReceipt,
    dispatchOldExact,compose4E,compose7E,oneE,twoE,Aperture.PRA.Packed.Parametric.threeEActual,
    chooseE,incE,constE,Equations.zero,Equations.proj,memberPR,absentPR]
  have e0:cellTuple q table N j w 0=pairN q (pairN table N):=rfl
  have e1:cellTuple q table N j w 1=j:=rfl
  rw [e0,e1]
  simp only [fE,fstPair,sndPair,readResultRule,readResultNext,readResultReceipt]
  rfl

theorem fixedCellExact (L:CoreLeafOps)(q N j:M):
    fixedCell L N q j=cellValue L q j (oldAt (fixedTable L N q) q N) := by
  unfold fixedCell fixedParam at3
  exact dispatchCellExact L q _ N j _
#print axioms dispatchCellExact
#print axioms fixedCellExact
end PALogic.Spec.PA.Signed.Preproof
