import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed BeeperPA.Ordinal.Coding.Model Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA.LiteralDiagonal.StepDown (ReceiptInfo)
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
def reduceResult (A l j res res0 res1:M):M:=
  resultM (at3 rRulePR A (getRule res) j)
    (rPred A l (getRule res) (getNext res) (getNext res0) (getNext res1) j)
    (at2 rStepPR l (getReceipt res))

theorem rPrincipalStable (A r r0:M)(st:stableRule r r0):rPrincipal A r↔rPrincipal A r0 := by
  rw [rPrincipalExact,rPrincipalExact]
  have tags (t:M)(h:t=lit 2∨t=lit 4∨t=lit 5):t≠Z∧t≠lit 7:=by
    rcases h with z|z|z
    · rw [z];exact ⟨numeralNe 2 0 (by decide),numeralNe 2 7 (by decide)⟩
    · rw [z];exact ⟨numeralNe 4 0 (by decide),numeralNe 4 7 (by decide)⟩
    · rw [z];exact ⟨numeralNe 5 0 (by decide),numeralNe 5 7 (by decide)⟩
  constructor
  · rintro ⟨e,t⟩
    have ne:=tags _ t
    exact ⟨(st.2.1 ne.1 ne.2).symm.trans e,st.1 ▸ t⟩
  · rintro ⟨e,t⟩
    have t':rtag r=lit 2∨rtag r=lit 4∨rtag r=lit 5:=st.1.symm ▸ t
    have ne:=tags _ t'
    exact ⟨(st.2.1 ne.1 ne.2).trans e,t'⟩

theorem capReduceDominates (cap leaf:PR 1)(A l p:M)(h:properCore leaf (logicalReduceM A l p)):
    coreCap cap p≤ₚcoreCap cap (logicalReduceM A l p)∧coreCap cap l≤ₚcoreCap cap (logicalReduceM A l p) := by
  have f:=nodeFields (lit 5:M) (sequentCut A (endM l) (endM p)) (Aperture.PRA.LiteralDiagonal.Model.plusM (ordM l) (ordM p))
    (normMax (P (cutRank A)) (normMax (cutM l) (cutM p))) O A Z l p
  rw [←logicalReduceExact] at f
  rw [capReduce cap leaf _ h f.1]
  unfold lM rM
  rw [f.2.2.2.2.2.2.2.1,f.2.2.2.2.2.2.2.2]
  have a:=((normMaxLe _ _ _).mp (leR (normMax (resourceBound (endM (logicalReduceM A l p))) (normMax (coreCap cap l) (coreCap cap p))))).2
  have b:=((normMaxLe _ _ _).mp (leR (normMax (coreCap cap l) (coreCap cap p)))) 
  exact ⟨leTrans b.2 a,leTrans b.1 a⟩

theorem rPassShape (A l p j r:M)
    (tags:viewTag A Z=lit 2∨viewTag A Z=lit 4∨viewTag A Z=lit 5)
    (h:ruleShape p j r)(nh:¬rPrincipal A r):ruleShape (logicalReduceM A l p) j r := by
  apply ruleShapeTransport _ _ _ _ h
  · intro _ t
    apply terminalTransport _ _ _ t
    intro a m ht
    apply rRetainedPrincipal _ _ _ _ m
    intro e
    have z:viewTag A Z=Z:=by rw [←e];exact truthNoLogical _ _ ht
    rcases tags with t|t|t
    · exact numeralNe 2 0 (by decide) (t.symm.trans z)
    · exact numeralNe 4 0 (by decide) (t.symm.trans z)
    · exact numeralNe 5 0 (by decide) (t.symm.trans z)
  · intro t0 t6 t7 m
    have shape:=localLogical p j r h t0 t6 t7
    apply rRetainedPrincipal _ _ _ _ m
    intro e
    have tag:viewTag A Z=rtag r:=by rw [←e];exact shape.2.2
    have tt:rtag r=lit 2∨rtag r=lit 4∨rtag r=lit 5:=tag ▸ tags
    exact nh ((rPrincipalExact _ _).mpr ⟨e,tt⟩)
  · intro _ le
    exact leTrans le (rDegreeRight _ _ _)

theorem localRPass (leaf cap grow:PR 1)(gg:GrowLaw (M:=M) grow)
    (A l p j res res0 res1:M)(hl:properCore leaf l)(hp:properCore leaf p)
    (v:signedValid A)(degree:Z<ₚcutRank A)
    (tags:viewTag A Z=lit 2∨viewTag A Z=lit 4∨viewTag A Z=lit 5)
    (mesh:validM (appendM (ordM l) (ordM p))=O)
    (h:localPoint leaf cap grow p j res res0)(nh:¬rPrincipal A (getRule res)):
    localPoint leaf cap grow (logicalReduceM A l p) j (reduceResult A l j res res0 res1)
      (reduceResult A l Z res0 res0 res1) := by
  let r:=getRule res
  let r0:=getRule res0
  let n:=getNext res
  let n0:=getNext res0
  let s:=getReceipt res
  let q:=logicalReduceM A l p
  have nh0:¬rPrincipal A r0:=fun e=>nh ((rPrincipalStable A r r0 h.2.1).mpr e)
  change localPoint leaf cap grow q j
    (resultM (at3 rRulePR A r j) (rPred A l r n n0 (getNext res1) j) (at2 rStepPR l s))
    (resultM (at3 rRulePR A r0 Z) (rPred A l r0 n0 n0 (getNext res1) Z)
      (at2 rStepPR l (getReceipt res0)))
  rw [rRuleExact,ite_eq_right nh,rRuleExact,ite_eq_right nh0,rPredExact,ite_eq_right nh,rPredExact,ite_eq_right nh0]
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  have hq:=properReduceIntro leaf A l p hl hp v degree tags mesh
  have caple:=capReduceDominates cap leaf A l p hq
  refine ⟨rPassShape _ _ _ _ _ tags h.1 nh,h.2.1,resourceRuleMono _ _ _ _ h.2.2.1 caple.1,?_⟩
  intro t
  have d:=pointSelected leaf cap grow p j res res0 h t
  have hn:properCore leaf n:=d.1
  have nv:validM (ordM n)=O:=(properCoreFields _ _ hn).1
  have capmono:=capMaxMono cap p j q j caple.1 (capMaxRight _ _ _)
  have info:ReceiptInfo s (ordM p) (debt r n) (receiptBoundAt cap grow q j r):=
    promoteReceipt d.2.2.2.2.1 (receiptBoundAtMono cap grow gg p j r q j r capmono (fun h=>h))
  have leftBound:coreCap cap l≤ₚcapAfter cap grow q j r:=
    leTrans caple.2 (leTrans (capMaxLeft _ _ _) (capAfterFloor _ _ gg _ _ _))
  have rightBound:coreCap cap n≤ₚcapAfter cap grow q j r:=
    leTrans d.2.2.2.2.2.1 (capAfterMono cap grow gg p j r q j capmono)
  have mc:validM (appendM (ordM l) (ordM n))=O:=by
    by_cases t4:rtag r=lit 4
    · rw [debtExist _ _ t4] at info
      exact (meshChildOfStepTwo _ _ _ _ _ info mesh nv).1
    · rw [debtOrdinary _ _ t4] at info
      exact meshChildOfStep _ _ _ _ _ info mesh nv
  have hn':properCore leaf (logicalReduceM A l n):=properReduceIntro _ _ _ _ hl hn v degree tags mc
  refine ⟨hn',reduceDegreeCommute _ _ _ _ d.2.1,?_,rCommuteExtras A l p n _ d.2.2.2.1,?_,
    capLogicalReduce _ _ _ _ _ _ hn' leftBound rightBound,?_⟩
  · rw [(logicalReduceFields _ _ _).2.2.2,(logicalReduceFields _ _ _).2.2.2]
    exact leR _
  · rw [rStepExact]
    by_cases t4:rtag r=lit 4
    · rw [debtExist _ _ t4] at info ⊢
      exact rExistentialStep _ _ _ _ _ _ info mesh nv
    · rw [debtOrdinary _ _ t4] at info ⊢
      exact rUnaryStep _ _ _ _ _ _ info mesh nv
  · intro t3
    rw [(logicalReduceFields _ _ _).2.1,(logicalReduceFields _ _ _).2.1,d.2.2.2.2.2.2 t3]
#print axioms localRPass
end PALogic.Spec.PA.Signed.Preproof
