import OrdinalAnalysisAdaptersPAClockReflection436.MarkerCoverageStep
import OrdinalAnalysisAdaptersPAClockReflection436.ProperDispatchCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def queryKeyPR {k:Nat}(q w c a:PR k):PR k:=pair q (pair w (pair c a))
def sourceView0PR (L:CoreLeafOps):PR 4:=two (coreRulePR L) (.proj 1) .zero
def sourceMarkPR (L:CoreLeafOps):PR 4:=
  two rosterFindPR (.proj 2)
    (queryKeyPR (.proj 0) (.proj 2) (.proj 3) (one rulePrincipal (sourceView0PR L)))
def selectedReplyPR (L:CoreLeafOps):PR 4:=
  let r:=sourceView0PR L
  let tag:=one first r
  let m:=sourceMarkPR L
  eqIf tag (constant 1) (one goalMarkChoicePR m)
    (eqIf tag (constant 3) (one goalMarkChoicePR m)
      (eqIf tag (constant 4) (constant 1)
        (eqIf tag (constant 6) (one cutChoicePR (one rulePrincipal r)) .zero)))
def selectedRulePR (L:CoreLeafOps):PR 4:=two (coreRulePR L) (.proj 1) (selectedReplyPR L)
def selectedPredPR (L:CoreLeafOps):PR 4:=two (corePredPR L) (.proj 1) (selectedReplyPR L)
def selectedStepPR (L:CoreLeafOps):PR 4:=two (coreStepPR L) (.proj 1) (selectedReplyPR L)
def selectedMarkerArgPR (L:CoreLeafOps):PR 4:=
  let r:=selectedRulePR L
  let t:=one first r
  eqIf t (constant 2) (two rInversionIndexPR (one rulePrincipal r) r)
    (eqIf t (constant 4) (one ruleWitness r) (selectedReplyPR L))
def selectedRosterPR (L:CoreLeafOps):PR 4:=
  let tag:=one first (selectedRulePR L)
  let old:=PR.proj (2:Fin 4)
  let m:=two goalMarkNextPR (sourceMarkPR L) (selectedMarkerArgPR L)
  chooseZero tag old (ltIf tag (constant 6) (inc (pair m old)) old)

abbrev at4 (d:PR 4)(q p w k:M):M:=eval d (push q (push p (push w (push k Fin.elim0))))
def sourceView0 (L:CoreLeafOps)(p:M):M:=at2 (coreRulePR L) p Z
def sourceMark (L:CoreLeafOps)(q p w k:M):M:=at2 rosterFindPR w (candidateKey q w k (rprincipal (sourceView0 L p)))
def selectedReply (L:CoreLeafOps)(q p w k:M):M:=at4 (selectedReplyPR L) q p w k
def selectedRule (L:CoreLeafOps)(q p w k:M):M:=at4 (selectedRulePR L) q p w k
def markerArg (L:CoreLeafOps)(q p w k:M):M:=at4 (selectedMarkerArgPR L) q p w k

theorem sourceView0Exact (L:CoreLeafOps)(q p w k:M):at4 (sourceView0PR L) q p w k=sourceView0 L p:=by
  unfold sourceView0PR at4 sourceView0
  rw [twoE,Equations.proj,Equations.zero];rfl
theorem sourceMarkExact (L:CoreLeafOps)(q p w k:M):at4 (sourceMarkPR L) q p w k=sourceMark L q p w k:=by
  unfold sourceMarkPR at4 sourceMark queryKeyPR
  simp only [twoE,pairE,oneE,Equations.proj,rulePrincipalRead]
  change at2 rosterFindPR w (candidateKey q w k (rprincipal (at4 (sourceView0PR L) q p w k)))=_
  rw [sourceView0Exact]
theorem selectedReplyExact (L:CoreLeafOps)(q p w k:M):
    selectedReply L q p w k=
      if rtag (sourceView0 L p)=lit 1 then at1 goalMarkChoicePR (sourceMark L q p w k) else
      if rtag (sourceView0 L p)=lit 3 then at1 goalMarkChoicePR (sourceMark L q p w k) else
      if rtag (sourceView0 L p)=lit 4 then O else
      if rtag (sourceView0 L p)=lit 6 then at1 cutChoicePR (rprincipal (sourceView0 L p)) else Z:=by
  unfold selectedReply selectedReplyPR at4
  simp only [eqIfE',constE,oneE,Equations.zero,rulePrincipalRead]
  change (if rtag (at4 (sourceView0PR L) q p w k)=lit 1 then at1 goalMarkChoicePR (at4 (sourceMarkPR L) q p w k) else
    if rtag (at4 (sourceView0PR L) q p w k)=lit 3 then at1 goalMarkChoicePR (at4 (sourceMarkPR L) q p w k) else
    if rtag (at4 (sourceView0PR L) q p w k)=lit 4 then O else
    if rtag (at4 (sourceView0PR L) q p w k)=lit 6 then at1 cutChoicePR (rprincipal (at4 (sourceView0PR L) q p w k)) else Z)=_
  rw [sourceView0Exact,sourceMarkExact]
theorem selectedRuleExact (L:CoreLeafOps)(q p w k:M):selectedRule L q p w k=at2 (coreRulePR L) p (selectedReply L q p w k):=by
  unfold selectedRule selectedRulePR at4 selectedReply;rw [twoE,Equations.proj];rfl
theorem selectedPredExact (L:CoreLeafOps)(q p w k:M):at4 (selectedPredPR L) q p w k=at2 (corePredPR L) p (selectedReply L q p w k):=by
  unfold selectedPredPR at4 selectedReply;rw [twoE,Equations.proj];rfl
theorem selectedStepExact (L:CoreLeafOps)(q p w k:M):at4 (selectedStepPR L) q p w k=at2 (coreStepPR L) p (selectedReply L q p w k):=by
  unfold selectedStepPR at4 selectedReply;rw [twoE,Equations.proj];rfl
theorem markerArgExact (L:CoreLeafOps)(q p w k:M):
    markerArg L q p w k=
      if rtag (selectedRule L q p w k)=lit 2 then at2 rInversionIndexPR (rprincipal (selectedRule L q p w k)) (selectedRule L q p w k)
      else if rtag (selectedRule L q p w k)=lit 4 then rwitness (selectedRule L q p w k) else selectedReply L q p w k :=by
  unfold markerArg selectedMarkerArgPR at4
  simp only [eqIfE',constE,oneE,twoE,rulePrincipalRead,ruleWitnessRead]
  rfl
theorem selectedRosterExact (L:CoreLeafOps)(q p w k:M):
    at4 (selectedRosterPR L) q p w k=
      if rtag (selectedRule L q p w k)=Z then w else
      if rtag (selectedRule L q p w k)<ₚlit 6 then consN (at2 goalMarkNextPR (sourceMark L q p w k) (markerArg L q p w k)) w
      else w :=by
  unfold selectedRosterPR at4
  rw [chooseE]
  simp only [oneE,Equations.proj]
  change cond (rtag (selectedRule L q p w k)) w _=_
  by_cases h:rtag (selectedRule L q p w k)=Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h,ite_eq_right h]
    by_cases t:rtag (selectedRule L q p w k)<ₚlit 6
    · rw [ltIfYes _ _ _ _ _ (by rw [oneE,constE];exact t),ite_eq_left t]
      simp only [incE,pairE,twoE,Equations.proj]
      change consN (at2 goalMarkNextPR (at4 (sourceMarkPR L) q p w k) (markerArg L q p w k)) w=_
      rw [sourceMarkExact]
    · rw [ltIfNo _ _ _ _ _ (by rw [oneE,constE];exact (leOrLt _ _).resolve_right t),ite_eq_right t,Equations.proj]
      rfl

#print axioms selectedReplyExact
#print axioms markerArgExact
#print axioms selectedRosterExact
end PALogic.Spec.PA.Signed.FalsePlan
