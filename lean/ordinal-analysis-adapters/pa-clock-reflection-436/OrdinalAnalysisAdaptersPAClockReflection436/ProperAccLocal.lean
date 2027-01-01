import OrdinalAnalysisAdaptersPAClockReflection436.ProperResourceLocal
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed BeeperPA.Ordinal.Coding.Model Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA.LiteralDiagonal.StepDown (ReceiptInfo)
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

theorem localAcc (L:CoreLeafOps) (leaf cap grow:PR 1)(N q j:M)
    (hq:properCore leaf q)(ht:tM q=lit 2)(hg:GrowLaw (M:=M) grow):
    localPoint leaf cap grow q j (fixedCell L N q j) (fixedCell L N q Z) := by
  have hread : properCore leaf (lM q) ∧
    ReceiptInfo (uM q) (ordM q) (appendM (ordM (lM q)) (consN Z Z)) (guardBase (endM q) (accM q)) ∧
    q=actualAcc (dM q) (uM q) (lM q) := by
    cases properCoreRead leaf q hq with
    | resource t => exact False.elim (numeralNe 2 1 (by decide) (ht.symm.trans t))
    | acc _ _ hp hs he => exact ⟨hp,hs,he⟩
    | cut t => exact False.elim (numeralNe 2 3 (by decide) (ht.symm.trans t))
    | invert t => exact False.elim (numeralNe 2 4 (by decide) (ht.symm.trans t))
    | reduce t => exact False.elim (numeralNe 2 5 (by decide) (ht.symm.trans t))
    | elim t => exact False.elim (numeralNe 2 6 (by decide) (ht.symm.trans t))
    | source t => exact False.elim (numeralNe 2 7 (by decide) (ht.symm.trans t))
  obtain ⟨hp,hs,he⟩:=hread
  have f:=actualAccFields (dM q) (uM q) (lM q)
  have eend : endM q=accEnd (dM q) (endM (lM q)) := (congrArg endM he).trans f.1
  have ecut : cutM q=cutM (lM q) := (congrArg cutM he).trans f.2.2.1
  have eacc : accM q=accM (lM q) := (congrArg accM he).trans f.2.2.2
  have sc:subSeq (endM (lM q)) (endM q) := by
    rw [eend,accEnd]
    intro p h
    by_cases z:dM q=Z
    · rw [ite_eq_left z]; exact h
    · rw [ite_eq_right z]; exact memberTail _ _ _ h
  have caple:coreCap cap (lM q)≤ₚcoreCap cap q := by
    rw [capAcc cap leaf q hq ht]
    exact ((normMaxLe _ _ _).mp (leR _)).2
  have rt:resourceBound (endM q)≤ₚcapMax cap q j :=
    leTrans (coreCapEnd _ _) (capMaxLeft _ _ _)
  have guardle:guardBase (endM q) (accM q)≤ₚreceiptBound cap q j := by
    rw [guardBaseExact]
    by_cases z:accM q=Z
    · rw [ite_eq_left z]; exact leTrans rt (indexBelowPower _)
    · rw [ite_eq_right z]; exact power3Mono _ _ (leSucc rt)
  rw [fixedCellAcc L N q j ht,fixedCellAcc L N q Z ht]
  let r:=ruleViewM (lit 7) Z (dM q) Z
  have t:rtag r=lit 7 := (ruleViewFields _ _ _ _).1
  change localPoint leaf cap grow q j (resultM r (lM q) (uM q)) (resultM r (lM q) (uM q))
  apply (pointView leaf cap grow q j r (lM q) (uM q) r (lM q) (uM q)).mpr
  refine ⟨tagAccessShape _ _ _ t,stableRefl r,?_,fun _=>?_⟩
  · exact ⟨fun h=>False.elim (numeralNe 7 4 (by decide) (t.symm.trans h)),
      fun h=>False.elim (numeralNe 7 6 (by decide) (t.symm.trans h))⟩
  · refine ⟨hp,by rw [ecut]; exact leR _,by rw [eacc]; exact leR _,
      (extrasAccess _ _ _ t).mpr sc,?_,leTrans caple (leTrans (capMaxLeft cap q j) (capAfterFloor cap grow hg q j r)),fun _=>rfl⟩
    rw [debtOrdinary _ _ (fun h=>numeralNe 7 4 (by decide) (t.symm.trans h))]
    exact promoteReceipt (promoteReceipt hs guardle) (receiptBoundAtLeft cap grow q j r)
#print axioms localAcc
end PALogic.Spec.PA.Signed.Preproof
