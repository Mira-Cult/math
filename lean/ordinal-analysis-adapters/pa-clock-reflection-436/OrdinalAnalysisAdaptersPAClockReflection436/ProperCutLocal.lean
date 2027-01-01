import OrdinalAnalysisAdaptersPAClockReflection436.ProperAccLocal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed BeeperPA.Ordinal.Coding.Model Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA.LiteralDiagonal.StepDown (ReceiptInfo identityInfo identityReceipt identityPR)
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

private theorem maxLeftLe (a b:M):a≤ₚnormMax a b := ((normMaxLe _ _ _).mp (leR _)).1
private theorem maxRightLe (a b:M):b≤ₚnormMax a b := ((normMaxLe _ _ _).mp (leR _)).2

theorem localCut (L:CoreLeafOps) (leaf cap grow:PR 1)(N q j:M)
    (hq:properCore leaf q)(ht:tM q=lit 3)(hg:GrowLaw (M:=M) grow):
    localPoint leaf cap grow q j (fixedCell L N q j) (fixedCell L N q Z) := by
  have hread:properCore leaf (lM q) ∧ properCore leaf (rM q) ∧ signedValid (dM q) ∧
    ordM (lM q)=ordM (rM q) ∧ q=logicalCutM (dM q) (lM q) (rM q) := by
    cases properCoreRead leaf q hq with
    | resource t => exact False.elim (numeralNe 3 1 (by decide) (ht.symm.trans t))
    | acc t => exact False.elim (numeralNe 3 2 (by decide) (ht.symm.trans t))
    | cut _ _ _ hl hr v ord he => exact ⟨hl,hr,v,ord,he⟩
    | invert t => exact False.elim (numeralNe 3 4 (by decide) (ht.symm.trans t))
    | reduce t => exact False.elim (numeralNe 3 5 (by decide) (ht.symm.trans t))
    | elim t => exact False.elim (numeralNe 3 6 (by decide) (ht.symm.trans t))
    | source t => exact False.elim (numeralNe 3 7 (by decide) (ht.symm.trans t))
  obtain ⟨hl,hr,va,ord,he⟩:=hread
  have f:=logicalCutFields (dM q) (lM q) (rM q)
  have eend : endM q=sequentCut (dM q) (endM (lM q)) (endM (rM q)) :=
    (congrArg endM he).trans f.1
  have eord : ordM q=appendM (ordM (lM q)) (consN Z Z) :=
    (congrArg ordM he).trans f.2.1
  have ecut : cutM q=normMax (cutRank (dM q)) (normMax (cutM (lM q)) (cutM (rM q))) :=
    (congrArg cutM he).trans f.2.2.1
  have eacc : accM q=normMax (accM (lM q)) (accM (rM q)) :=
    (congrArg accM he).trans f.2.2.2
  have capeq:=capCut cap leaf q hq ht
  have capl : coreCap cap (lM q)≤ₚcoreCap cap q := by
    rw [capeq]
    exact leTrans (maxLeftLe _ _) (leTrans (maxRightLe _ _) (maxRightLe _ _))
  have capr : coreCap cap (rM q)≤ₚcoreCap cap q := by
    rw [capeq]
    exact leTrans (maxRightLe _ _) (leTrans (maxRightLe _ _) (maxRightLe _ _))
  have capA : cutResourceIndex (dM q)≤ₚcoreCap cap q := by
    rw [capeq]
    exact leTrans (maxLeftLe _ _) (maxRightLe _ _)
  let r:=cutView (dM q) j
  let r0:=cutView (dM q) Z
  let n:=cond j (lM q) (rM q)
  have rf:=ruleViewFields (lit 6:M) (dM q) Z (cond j (flipM (dM q)) (dM q))
  have tf:rtag r=lit 6:=rf.1
  have rf0:=ruleViewFields (lit 6:M) (dM q) Z (cond Z (flipM (dM q)) (dM q))
  have t0:rtag r0=lit 6:=rf0.1
  have st:stableRule r r0:=⟨tf.trans t0.symm,
    fun _ _=>rf.2.1.trans rf0.2.1.symm,
    fun h=>False.elim (numeralNe 6 4 (by decide) (tf.symm.trans h)),
    fun h=>False.elim (h.elim (fun e=>numeralNe 6 2 (by decide) (tf.symm.trans e))
      (fun e=>numeralNe 6 5 (by decide) (tf.symm.trans e)))⟩
  have sh:ruleShape q j r := (tagCutShape _ _ _ tf).mpr (by
    rw [show rprincipal r=dM q from rf.2.1,show rbranch r=cond j (flipM (dM q)) (dM q) from rf.2.2.2,ecut]
    exact ⟨va,maxLeftLe _ _,rfl⟩)
  have re:resourceRule cap q r := ⟨fun h=>False.elim (numeralNe 6 4 (by decide) (tf.symm.trans h)),
    fun _=>by rw [show rprincipal r=dM q from rf.2.1];exact capA⟩
  have hchild:properCore leaf n∧cutM n≤ₚcutM q∧accM n≤ₚaccM q∧
    unaryIntro (rbranch r) (endM q) (endM n)∧coreCap cap n≤ₚcoreCap cap q∧ordM n=ordM (lM q) := by
    rw [show rbranch r=cond j (flipM (dM q)) (dM q) from rf.2.2.2,ecut,eacc]
    by_cases z:j=Z
    · simp only [n,z,condZ]
      refine ⟨hl,leTrans (maxLeftLe _ _) (maxRightLe _ _),maxLeftLe _ _,?_,capl,True.intro⟩
      intro p h
      by_cases e:p=flipM (dM q)
      · exact (memberCons _ _ _).mpr (.inl e.symm)
      · exact memberTail _ _ _ (by rw [eend]; exact (memberCut _ _ _ _).mpr (.inl ⟨h,e⟩))
    · simp only [n,condNZ z]
      refine ⟨hr,leTrans (maxRightLe _ _) (maxRightLe _ _),maxRightLe _ _,?_,capr,ord.symm⟩
      intro p h
      by_cases e:p=dM q
      · exact (memberCons _ _ _).mpr (.inl e.symm)
      · exact memberTail _ _ _ (by rw [eend]; exact (memberCut _ _ _ _).mpr (.inr ⟨h,e⟩))
  obtain ⟨hp,ℓc,ℓa,hex,ℓcap,hnord⟩:=hchild
  have hs:ReceiptInfo (at1 identityPR (ordM q)) (ordM q) (debt r n) (receiptBound cap q j) := by
    have h:=identityInfo (ordM q) (properCoreFields _ _ hq).1
    rw [debtOrdinary _ _ (fun h=>numeralNe 6 4 (by decide) (tf.symm.trans h)),hnord,←eord]
    exact ⟨h.1,h.2.1,h.2.2.1,by change LiteralDiagonal.StepDown.baseM (identityReceipt (ordM q))≤ₚ_; rw [h.2.2.2];exact leZ _⟩
  rw [fixedCellCut L N q j ht,fixedCellCut L N q Z ht,condZ]
  change localPoint leaf cap grow q j (resultM r n (at1 identityPR (ordM q))) (resultM r0 (lM q) (at1 identityPR (ordM q)))
  apply (pointView leaf cap grow q j r n (at1 identityPR (ordM q)) r0 (lM q) (at1 identityPR (ordM q))).mpr
  exact ⟨sh,st,re,fun _=>⟨hp,ℓc,ℓa,
    (extrasOrdinary _ _ _ (fun h=>numeralNe 6 7 (by decide) (tf.symm.trans h))
      (fun h=>numeralNe 6 3 (by decide) (tf.symm.trans h))).mpr hex,
    promoteReceipt hs (receiptBoundAtLeft cap grow q j r),leTrans ℓcap (leTrans (capMaxLeft cap q j) (capAfterFloor cap grow hg q j r)),fun _=>hnord⟩⟩
#print axioms localCut
end PALogic.Spec.PA.Signed.Preproof
