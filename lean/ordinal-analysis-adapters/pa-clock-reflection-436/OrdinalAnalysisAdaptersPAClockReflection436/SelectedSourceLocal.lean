import OrdinalAnalysisAdaptersPAClockReflection436.SelectedCoverageLaw
import OrdinalAnalysisAdaptersPAClockReflection436.SelectedCapLaw
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalTransport
import OrdinalAnalysisAdaptersPAClockReflection436.ReadySourceExecutor
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)

theorem coreRuleRead (L:CoreLeafOps)(p j:M):at2 (coreRulePR L) p j=getRule (at2 (dispatchPR L) p j):=by
  unfold coreRulePR at2;rw [oneE];rfl
theorem corePredRead (L:CoreLeafOps)(p j:M):at2 (corePredPR L) p j=getNext (at2 (dispatchPR L) p j):=by
  unfold corePredPR at2;rw [oneE,readResultNext]
theorem coreStepRead (L:CoreLeafOps)(p j:M):at2 (coreStepPR L) p j=getReceipt (at2 (dispatchPR L) p j):=by
  unfold coreStepPR at2;rw [oneE,readResultReceipt]

/-- The only remaining proof-engine premise is the *actual* local
point law for the existing proper dispatcher on checked nodes.
The selected marker logic below does not make any independent
assumptions about its branch, end-sequent or receipt. -/
def DispatcherLocalLaw (L:CoreLeafOps)(leaf leafCap grow:PR 1):Prop:=
  ∀p j:M,properCore leaf p→localPoint leaf leafCap grow p j
    (at2 (dispatchPR L) p j) (at2 (dispatchPR L) p Z)

theorem selectedSourceLocalFromLaw (L:CoreLeafOps)(leaf leafCap grow keyOf:PR 1)
    (gg:GrowLaw (M:=M) grow)(law:DispatcherLocalLaw (M:=M) L leaf leafCap grow)
    (q s B c:M)(h:MarkerStateOK leaf leafCap keyOf q s)
    (ns:at1 stateStopPR s≠O)
    (kc:stateCapM s≤ₚc)(Bc:lit 4≤ₚB)(weight:lit (formWeight goalGraph)≤ₚB)
    (ready:markerReserve B (stateCapM s)≤ₚc)(c4:lit 4≤ₚc)
    (growPay:at1 grow (stateCapM s)≤ₚc):
    let child:=at2 (stateNextPR L leafCap) s c
    let receipt:=at2 (stateReceiptPR L) s c
    MarkerStateOK leaf leafCap keyOf q child ∧
       ordM (stateProofM child)≠Z∧stateCapM child≤ₚc∧
       stepAccept receipt∧topM receipt=inflationRank (ordM (stateProofM s))∧
       bottomM receipt=inflationLimit (ordM (stateProofM child))∧baseM receipt≤ₚc :=by
  dsimp only
  let p:=stateProofM s
  let w:=stateRosterM s
  let k:=stateCapM s
  let key:=stateKeyM s
  let f:=F key
  let n:=G key
  have keyEq:pairN f n=key:=decodePair _
  let j:=selectedReply L key p w k
  let r:=selectedRule L key p w k
  let r0:=sourceView0 L p
  let i:=markerArg L key p w k
  let p':=at2 (corePredPR L) p j
  let w':=at4 (selectedRosterPR L) key p w k
  let l:=normMax (normMax (normMax k j) i) (coreCap leafCap p')
  let s':=at2 (coreStepPR L) p j
  have hcore:properCore leaf p:=h.2.1
  have cut:cutM p=Z:=h.2.2.1
  have k4:lit 4≤ₚk:=h.2.2.2.1
  have fk:f≤ₚk:=h.2.2.2.2.1
  have nk:n≤ₚk:=h.2.2.2.2.2.1
  have cap:coreCap leafCap p≤ₚk:=h.2.2.2.2.2.2.1
  have cov:at2 coveragePR (endM p) (candidateKey (pairN f n) w k (endM p))=O:=by rw [keyEq];exact h.2.2.2.2.2.2.2
  have ns':at2 successRosterPR w (successKey (pairN f n) w k)≠O:=by rw [keyEq];rwa [stateStopExact] at ns
  have local0:=law p Z hcore
  have localj:=law p j hcore
  have shape0:ruleShape p Z r0:=by unfold r0 sourceView0;rw [coreRuleRead];exact local0.1
  have sh:ruleShape p j r:=by unfold r;rw [selectedRuleExact,coreRuleRead];exact localj.1
  have st:stableRule r r0:=by unfold r r0 sourceView0;rw [selectedRuleExact,coreRuleRead,coreRuleRead];exact localj.2.1
  have rr:resourceRule leafCap p r:=by unfold r;rw [selectedRuleExact,coreRuleRead];exact localj.2.2.1
  have nz0:=ruleShapeNZ _ _ _ _ _ _ _ cov shape0
  have nz:rtag r≠Z:=fun e=>nz0 (st.1.symm.trans e)
  have H:=pointSelected _ _ _ _ _ _ _ localj (by unfold r at nz;rw [selectedRuleExact,coreRuleRead] at nz;exact nz)
  have corej:at2 (coreRulePR L) p j=r:=by unfold r;rw [selectedRuleExact]
  rw [←coreRuleRead L p j,←corePredRead L p j,←coreStepRead L p j,corej] at H
  change properCore leaf p'∧cutM p'≤ₚcutM p∧accM p'≤ₚaccM p∧
    withExtras (ruleExtras r) (endM p) (endM p')∧ReceiptInfo s' (ordM p) (debt r p') (receiptBoundAt leafCap grow p j r)∧
    coreCap leafCap p'≤ₚcapAfter leafCap grow p j r∧_ at H
  have budget:=selectedReplyBudget L f n p w k B c cov shape0 k4 Bc weight ready
  rw [keyEq] at budget
  have jBound:j≤ₚc:=budget.1
  have jPower:power3 (S j)≤ₚc:=budget.2.1
  have iBound:i≤ₚc:=selectedMarkerArgBound L leafCap _ _ _ _ _ rr cap kc c4 jBound
  have afterCap:=selectedCapAfterBound L leafCap grow f n p w k c gg cov shape0 (by rw [keyEq];exact st) cap k4 kc (by rw [keyEq];exact jBound) growPay
  rw [keyEq] at afterCap
  have capBound:coreCap leafCap p'≤ₚc:=leTrans H.2.2.2.2.2.1 afterCap
  have bounds:=capNextFields k j i c (coreCap leafCap p') kc jBound iBound capBound
  have oldBound:receiptBound leafCap p j≤ₚc:=selectedReceiptBound _ _ _ _ _ _ cap Bc ready jPower
  have baseBound:receiptBoundAt leafCap grow p j r≤ₚc:=(normMaxLe _ _ _).mpr ⟨oldBound,afterCap⟩
  have receiptInfo:ReceiptInfo s' (ordM p) (debt r p') (receiptBoundAt leafCap grow p j r):=H.2.2.2.2.1
  have nextEq:at2 (stateNextPR L leafCap) s c=sourceState p' w' l key:=stateNextExact _ _ _ _
  have receiptEq:at2 (stateReceiptPR L) s c=if rtag r=lit 4 then at2 inflatedTwoReceiptPR s' (ordM p') else at2 inflatedReceiptPR s' (ordM p'):=stateReceiptExact _ _ _
  have nextFields:=sourceStateFields p' w' l key
  rw [nextEq]
  have newCut:cutM p'=Z:=by
    have le:=H.2.1
    rw [cut] at le
    rcases casesZS (cutM p') with z|⟨a,e⟩
    · exact z
    · rw [e] at le;exact False.elim (noSuccZ _ le)
  have argLe:markerArg L (pairN f n) p w k≤ₚl:=by rw [keyEq];exact bounds.2.1
  have newCoverage:=selectedCoverage L f n p w k l p' cov ns' cut bounds.1 argLe shape0
    (by rw [keyEq];exact sh) (by rw [keyEq];exact st) (by rw [keyEq];exact H.2.2.2.1)
  rw [keyEq] at newCoverage
  have valid:validM (ordM p')=O:=(properCoreFields _ _ H.1).1
  have pos:ordM p'≠Z:=by
    have big:=largeOrdinalCode (ordM p') (properCoreFields _ _ H.1).2.1
    intro z;rw [z] at big
    exact noSuccZ _ big
  refine ⟨?_,?_,?_,?_⟩
  · unfold MarkerStateOK
    rw [nextFields.1,nextFields.2.1,nextFields.2.2.1,nextFields.2.2.2]
    exact ⟨h.1,H.1,newCut,leTrans k4 bounds.1,leTrans fk bounds.1,leTrans nk bounds.1,bounds.2.2.1,newCoverage⟩
  · rw [nextFields.1];exact pos
  · rw [nextFields.2.2.1];exact bounds.2.2.2
  · rw [nextFields.1,receiptEq]
    have hk:O≤ₚreceiptBoundAt leafCap grow p j r:=by
      have low:receiptBound leafCap p j≤ₚreceiptBoundAt leafCap grow p j r:=((normMaxLe _ _ _).mp (leR _)).1
      exact leTrans (show (O:M)≤ₚlit 2 from leStep _) (leTrans (receiptAtLeastTwo _ _ _) low)
    by_cases t4:rtag r=lit 4
    · rw [ite_eq_left t4]
      rw [debtExist _ _ t4] at receiptInfo
      have inf:=inflatedTwoReceiptInfo _ _ _ _ receiptInfo valid hk
      exact ⟨inf.1,inf.2.1,inf.2.2.1,leTrans inf.2.2.2 baseBound⟩
    · rw [ite_eq_right t4]
      rw [debtOrdinary _ _ t4] at receiptInfo
      have inf:=inflatedReceiptInfo _ _ _ _ receiptInfo valid hk
      exact ⟨inf.1,inf.2.1,inf.2.2.1,leTrans inf.2.2.2 baseBound⟩

#print axioms selectedSourceLocalFromLaw
end PALogic.Spec.PA.Signed.FalsePlan
