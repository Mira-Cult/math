import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed BeeperPA.Ordinal.Coding.Model
open Aperture.PRA.LiteralDiagonal.StepDown (ReceiptInfo)
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def elimResult (res res0 res1:M):M:=
  resultM (eRule (getRule res)) (ePred (getRule res) (getNext res) (getNext res0) (getNext res1))
    (eStep (getRule res) (getNext res) (getNext res0) (getReceipt res))

theorem eHighStable (r r0:M)(st:stableRule r r0):eHighCut r↔eHighCut r0 := by
  rw [eCutTestExact,eCutTestExact]
  constructor
  · rintro ⟨tag,high⟩
    have h0:rtag r≠Z:=by rw [tag];exact numeralNe 6 0 (by decide)
    have h7:rtag r≠lit 7:=by rw [tag];exact numeralNe 6 7 (by decide)
    exact ⟨st.1.symm.trans tag,fun z=>high (by rw [st.2.1 h0 h7];exact z)⟩
  · rintro ⟨tag,high⟩
    have tag':rtag r=lit 6:=st.1.trans tag
    have h0:rtag r≠Z:=by rw [tag'];exact numeralNe 6 0 (by decide)
    have h7:rtag r≠lit 7:=by rw [tag'];exact numeralNe 6 7 (by decide)
    exact ⟨tag',fun z=>high (by rw [←st.2.1 h0 h7];exact z)⟩

theorem ePassShape (p j r:M)(h:ruleShape p j r)(nh:¬eHighCut r):
    ruleShape (eliminate p) j r := by
  apply ruleShapeTransport _ _ _ _ h
  · intro _ t
    exact terminalTransport _ _ _ t (fun a m _=>by
      change member a (endM (at1 eliminatePR p));rw [(eliminateFields _).1];exact m)
  · intro _ _ _ m
    change member _ (endM (at1 eliminatePR p))
    rw [(eliminateFields _).1]
    exact m
  · intro t _
    have z:cutRank (rprincipal r)=Z:=by
      by_cases v:cutRank (rprincipal r)=Z
      · exact v
      · exact False.elim (nh ((eCutTestExact _).mpr ⟨t,v⟩))
    rw [z];exact leZ _

theorem localEPass (leaf cap grow:PR 1)(gg:GrowLaw (M:=M) grow)
    (p j res res0 res1:M)(hp:properCore leaf p)
    (h:localPoint leaf cap grow p j res res0)(nh:¬eHighCut (getRule res)):
    localPoint leaf cap grow (eliminate p) j (elimResult res res0 res1) (elimResult res0 res0 res1) := by
  let r:=getRule res
  let r0:=getRule res0
  let n:=getNext res
  let n0:=getNext res0
  let s:=getReceipt res
  let q:=eliminate p
  have nh0:¬eHighCut r0:=fun e=>nh ((eHighStable r r0 h.2.1).mpr e)
  have rs:eRule r=r:=by unfold eRule;rw [eRuleExact,ite_eq_right nh]
  have rs0:eRule r0=r0:=by unfold eRule;rw [eRuleExact,ite_eq_right nh0]
  have rn:ePred r n n0 (getNext res1)=eliminate n:=by rw [ePredExact,ite_eq_right nh]
  have rn0:ePred r0 n0 n0 (getNext res1)=eliminate n0:=by rw [ePredExact,ite_eq_right nh0]
  change localPoint leaf cap grow q j
    (resultM (eRule r) (ePred r n n0 (getNext res1)) (eStep r n n0 s))
    (resultM (eRule r0) (ePred r0 n0 n0 (getNext res1)) (eStep r0 n0 n0 (getReceipt res0)))
  rw [rs,rs0,rn,rn0]
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  have caple:=coreCapElimDominates cap leaf p hp
  refine ⟨ePassShape _ _ _ h.1 nh,h.2.1,resourceRuleMono _ _ _ _ h.2.2.1 caple,?_⟩
  intro t
  have d:=pointSelected leaf cap grow p j res res0 h t
  have hc:properCore leaf n:=d.1
  have hc':properCore leaf (eliminate n):=properEliminateIntro leaf n hc
  have bv:=properCoreFields _ _ hc
  have capmono:=capMaxMono cap p j q j caple (capMaxRight _ _ _)
  have cb:=receiptBoundAtMono cap grow gg p j r q j r capmono (fun h=>h)
  have h2:(O:M)≤ₚlit 2:=by change O≤ₚS O;exact leStep _
  have hk:O≤ₚreceiptBoundAt cap grow q j r:=leTrans h2 (receiptBoundAtTwo cap grow q j r)
  have info:ReceiptInfo s (ordM p) (debt r n) (receiptBoundAt cap grow q j r):=promoteReceipt d.2.2.2.2.1 cb
  have deg:=ePassDegree p n d.2.1
  have se:=eCommuteExtras p n (ruleExtras r) d.2.2.2.1
  have capn:=capLogicalEliminate cap leaf n _ hc' (leTrans d.2.2.2.2.2.1 (capAfterMono cap grow gg p j r q j capmono))
  refine ⟨hc',deg,?_,se,?_,capn,?_⟩
  · change accM (at1 eliminatePR n)≤ₚaccM (at1 eliminatePR p)
    rw [(eliminateFields _).2.2.2,(eliminateFields _).2.2.2];exact leR _
  · by_cases t4:rtag r=lit 4
    · rw [debtExist _ _ t4] at info ⊢
      rw [eStepExact,ite_eq_right nh,ite_eq_left t4]
      exact ePassExistentialReceipt _ _ _ _ info bv.1 (properOrdinalNZ _ _ hc) hk
    · rw [debtOrdinary _ _ t4] at info ⊢
      rw [eStepExact,ite_eq_right nh,ite_eq_right t4]
      exact ePassReceipt _ _ _ _ info bv.1 hk
  · intro t3
    change ordM (at1 eliminatePR n)=ordM (at1 eliminatePR n0)
    rw [(eliminateFields _).2.1,(eliminateFields _).2.1,d.2.2.2.2.2.2 t3]
#print axioms localEPass
end PALogic.Spec.PA.Signed.Preproof
