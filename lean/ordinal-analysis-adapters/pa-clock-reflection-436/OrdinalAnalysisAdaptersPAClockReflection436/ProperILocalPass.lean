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

def invertResult (u B res chosen:M):M:=resultM (at3 iRulePR u B (getRule res))
  (logicalInvert u B (getNext chosen)) (getReceipt chosen)

theorem iPrincipalStable (B r r0:M)(st:stableRule r r0):iPrincipal B r↔iPrincipal B r0 := by
  rw [iPrincipalExact,iPrincipalExact]
  have tags (t:M)(h:t=O∨t=lit 3∨t=lit 5):t≠Z∧t≠lit 7:=by
    rcases h with z|z|z
    · rw [z];exact ⟨Equations.nz _,numeralNe 1 7 (by decide)⟩
    · rw [z];exact ⟨numeralNe 3 0 (by decide),numeralNe 3 7 (by decide)⟩
    · rw [z];exact ⟨numeralNe 5 0 (by decide),numeralNe 5 7 (by decide)⟩
  constructor
  · rintro ⟨e,t⟩
    have ne:=tags _ t
    exact ⟨(st.2.1 ne.1 ne.2).symm.trans e,st.1 ▸ t⟩
  · rintro ⟨e,t⟩
    have t':rtag r=O∨rtag r=lit 3∨rtag r=lit 5:=st.1.symm ▸ t
    have ne:=tags _ t'
    exact ⟨(st.2.1 ne.1 ne.2).trans e,t'⟩

theorem invertTagNZ (B i:M)(tags:viewTag B i=O∨viewTag B i=lit 3∨viewTag B i=lit 5):viewTag B i≠Z := by
  rcases tags with t|t|t
  · rw [t];exact Equations.nz _
  · rw [t];exact numeralNe 3 0 (by decide)
  · rw [t];exact numeralNe 5 0 (by decide)

theorem capInvertDominates (cap leaf:PR 1)(i B p:M)(h:properCore leaf (logicalInvert i B p)):
    coreCap cap p≤ₚcoreCap cap (logicalInvert i B p) ∧ i≤ₚcoreCap cap (logicalInvert i B p) := by
  have f:=nodeFields (lit 4:M) (inversionEnd i B (endM p)) (ordM p) (cutM p) O B i p Z
  rw [←logicalInvertExact] at f
  rw [capInvert cap leaf _ h f.1]
  unfold uM lM
  rw [f.2.2.2.2.2.2.1,f.2.2.2.2.2.2.2.1]
  have a:=((normMaxLe _ _ _).mp (leR (normMax (resourceBound (endM (logicalInvert i B p))) (normMax i (coreCap cap p))))).2
  have b:=((normMaxLe _ _ _).mp (leR (normMax i (coreCap cap p))))
  exact ⟨leTrans b.2 a,leTrans b.1 a⟩

theorem iPassShape (i B p j r:M)(_v:signedValid B)
    (tags:viewTag B i=O∨viewTag B i=lit 3∨viewTag B i=lit 5)
    (h:ruleShape p j r)(nh:¬iPrincipal B r):ruleShape (logicalInvert i B p) j r := by
  apply ruleShapeTransport _ _ _ _ h
  · intro _ t
    apply terminalTransport _ _ _ t
    intro a m ht
    apply iRetainedPrincipal _ _ _ _ m
    intro e
    exact invertTagNZ _ _ tags (e ▸ truthNoLogical a i ht)
  · intro t0 t6 t7 m
    have shape:=localLogical p j r h t0 t6 t7
    apply iRetainedPrincipal _ _ _ _ m
    intro e
    have tag:viewTag B i=rtag r:=by rw [←e,viewTagInvariant _ i Z];exact shape.2.2
    have tt:rtag r=O∨rtag r=lit 3∨rtag r=lit 5:=tag ▸ tags
    exact nh ((iPrincipalExact _ _).mpr ⟨e,tt⟩)
  · intro _ le
    rw [(logicalInvertFields _ _ _).2.2.1]
    exact le

theorem localIPass (leaf cap grow:PR 1)(gg:GrowLaw (M:=M) grow)
    (i B p j res res0:M)(hp:properCore leaf p)(v:signedValid B)
    (tags:viewTag B i=O∨viewTag B i=lit 3∨viewTag B i=lit 5)
    (h:localPoint leaf cap grow p j res res0)(nh:¬iPrincipal B (getRule res)):
    localPoint leaf cap grow (logicalInvert i B p) j (invertResult i B res res) (invertResult i B res0 res0) := by
  let r:=getRule res
  let r0:=getRule res0
  let n:=getNext res
  let n0:=getNext res0
  let s:=getReceipt res
  let q:=logicalInvert i B p
  have nh0:¬iPrincipal B r0:=fun e=>nh ((iPrincipalStable B r r0 h.2.1).mpr e)
  unfold invertResult
  change localPoint leaf cap grow q j
    (resultM (at3 iRulePR i B r) (logicalInvert i B n) s)
    (resultM (at3 iRulePR i B r0) (logicalInvert i B n0) (getReceipt res0))
  rw [iRuleExact,ite_eq_right nh,iRuleExact,ite_eq_right nh0]
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  have hq:=properInvertIntro leaf i B p hp v tags
  have caple:=capInvertDominates cap leaf i B p hq
  refine ⟨iPassShape _ _ _ _ _ v tags h.1 nh,h.2.1,resourceRuleMono _ _ _ _ h.2.2.1 caple.1,?_⟩
  intro t
  have d:=pointSelected leaf cap grow p j res res0 h t
  have hc:properCore leaf n:=d.1
  have hc':properCore leaf (logicalInvert i B n):=properInvertIntro leaf i B n hc v tags
  have capmono:=capMaxMono cap p j q j caple.1 (capMaxRight _ _ _)
  have cb:=receiptBoundAtMono cap grow gg p j r q j r capmono (fun h=>h)
  have hi:i≤ₚcapAfter cap grow q j r:=leTrans caple.2 (leTrans (capMaxLeft _ _ _) (capAfterFloor _ _ gg _ _ _))
  have capn:=capLogicalInvert cap leaf i B n _ hc' hi
    (leTrans d.2.2.2.2.2.1 (capAfterMono cap grow gg p j r q j capmono)) (branchNonresource _ _ v (invertTagNZ _ _ tags))
  have info:ReceiptInfo s (ordM p) (debt r n) (receiptBoundAt cap grow q j r):=promoteReceipt d.2.2.2.2.1 cb
  refine ⟨hc',?_,?_,iCommuteExtras i B p n (ruleExtras r) d.2.2.2.1,?_,capn,?_⟩
  · rw [(logicalInvertFields _ _ _).2.2.1,(logicalInvertFields _ _ _).2.2.1]
    exact d.2.1
  · rw [(logicalInvertFields _ _ _).2.2.2,(logicalInvertFields _ _ _).2.2.2]
    exact leR _
  · by_cases t4:rtag r=lit 4
    · rw [debtExist _ _ t4] at info ⊢
      exact iReceiptTwo _ _ _ _ _ _ info
    · rw [debtOrdinary _ _ t4] at info ⊢
      exact iReceipt _ _ _ _ _ _ info
  · intro t3
    rw [(logicalInvertFields _ _ _).2.1,(logicalInvertFields _ _ _).2.1,d.2.2.2.2.2.2 t3]
#print axioms localIPass
end PALogic.Spec.PA.Signed.Preproof
