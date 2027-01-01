import OrdinalAnalysisAdaptersPAClockReflection436.SelectedMarkerDispatch
import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptInflation
import OrdinalAnalysisAdaptersPAClockReflection436.ReadySourceCode
import OrdinalAnalysisAdaptersPAClockReflection436.ProperResourceCap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.Dynamic Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def sourceState (proof roster cap key:M):M:=pairN proof (pairN roster (pairN cap key))
def sourceStatePR {k:Nat}(p w c q:PR k):PR k:=pair p (pair w (pair c q))
def stateProof : PR 1:=first
def stateRoster : PR 1:=one first second
def stateCap : PR 1:=one first (one second second)
def stateKey : PR 1:=one second (one second second)
def stateProofM (s:M):M:=F s
def stateRosterM (s:M):M:=F (G s)
def stateCapM (s:M):M:=F (G (G s))
def stateKeyM (s:M):M:=G (G (G s))
theorem sourceStateFields (p w k q:M):
    stateProofM (sourceState p w k q)=p∧stateRosterM (sourceState p w k q)=w∧
      stateCapM (sourceState p w k q)=k∧stateKeyM (sourceState p w k q)=q :=by
  simp [sourceState,stateProofM,stateRosterM,stateCapM,stateKeyM,fstPair,sndPair]
theorem sourceStateDecode (s:M):sourceState (stateProofM s) (stateRosterM s) (stateCapM s) (stateKeyM s)=s:=by
  unfold sourceState stateProofM stateRosterM stateCapM stateKeyM
  rw [decodePair,decodePair,decodePair]
theorem sourceStatePRExact {n:Nat}(p w c q:PR n)(a:Fin n→M):
    eval (sourceStatePR p w c q) a=sourceState (eval p a) (eval w a) (eval c a) (eval q a):=by
  unfold sourceStatePR sourceState;simp only [pairE]
theorem stateProofExact (s:M):at1 stateProof s=stateProofM s:=rfl
theorem stateRosterExact (s:M):at1 stateRoster s=stateRosterM s:=by unfold stateRoster at1;rw [oneE];rfl
theorem stateCapExact (s:M):at1 stateCap s=stateCapM s:=by unfold stateCap at1;rw [oneE,oneE];rfl
theorem stateKeyExact (s:M):at1 stateKey s=stateKeyM s:=by unfold stateKey at1;rw [oneE,oneE];rfl

def stateApply (d:PR 4):PR 1:=.comp d (Fin.cases stateKey (Fin.cases stateProof (Fin.cases stateRoster (fun _=>stateCap))))
theorem stateApplyExact (d:PR 4)(s:M):at1 (stateApply d) s=at4 d (stateKeyM s) (stateProofM s) (stateRosterM s) (stateCapM s):=by
  unfold stateApply at1
  rw [Equations.comp]
  have e:(fun i:Fin 4=>eval (Fin.cases stateKey (Fin.cases stateProof (Fin.cases stateRoster (fun _=>stateCap))) i) (push s Fin.elim0))=
      push (stateKeyM s) (push (stateProofM s) (push (stateRosterM s) (push (stateCapM s) Fin.elim0))) :=by
    funext i
    refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>i.elim0) i) i) i) i
    · exact stateKeyExact s
    · exact stateProofExact s
    · exact stateRosterExact s
    · exact stateCapExact s
  rw [e]

def stateReplyPR (L:CoreLeafOps):PR 1:=stateApply (selectedReplyPR L)
def stateRulePR (L:CoreLeafOps):PR 1:=stateApply (selectedRulePR L)
def stateArgPR (L:CoreLeafOps):PR 1:=stateApply (selectedMarkerArgPR L)
def stateCapNextPR (L:CoreLeafOps)(leafCap:PR 1):PR 1:=normMaxPR (normMaxPR (normMaxPR stateCap (stateReplyPR L)) (stateArgPR L)) (one (coreCapPR leafCap) (stateApply (selectedPredPR L)))
def stateNext1PR (L:CoreLeafOps)(leafCap:PR 1):PR 1:=sourceStatePR
    (stateApply (selectedPredPR L)) (stateApply (selectedRosterPR L)) (stateCapNextPR L leafCap) stateKey
def stateNextPR (L:CoreLeafOps)(leafCap:PR 1):PR 2:=one (stateNext1PR L leafCap) (.proj 0)

def stateRankPR : PR 1:=one ordP stateProof
def stateStopPR : PR 1:=two successRosterPR stateRoster (pair stateKey (pair stateRoster stateCap))
def stateOutputPR : PR 1:=two successOutputPR stateRoster (pair stateKey (pair stateRoster stateCap))
def stateRawReceiptPR (L:CoreLeafOps):PR 1:=stateApply (selectedStepPR L)
def stateReceipt1PR (L:CoreLeafOps):PR 1:=
  let r:=stateRulePR L
  let receipt:=stateRawReceiptPR L
  let childRank:=one ordP (stateApply (selectedPredPR L))
  eqIf (one first r) (constant 4) (two inflatedTwoReceiptPR receipt childRank) (two inflatedReceiptPR receipt childRank)
def stateReceiptPR (L:CoreLeafOps):PR 2:=one (stateReceipt1PR L) (.proj 0)

theorem stateRankExact (s:M):at1 stateRankPR s=ordM (stateProofM s):=by
  unfold stateRankPR at1
  rw [oneE]
  change at1 ordP (at1 stateProof s)=_
  rw [stateProofExact];rfl
theorem stateStopExact (s:M):at1 stateStopPR s=at2 successRosterPR (stateRosterM s) (successKey (stateKeyM s) (stateRosterM s) (stateCapM s)):=by
  unfold stateStopPR at1 successKey
  simp only [twoE,pairE]
  change at2 successRosterPR (at1 stateRoster s) (pairN (at1 stateKey s) (pairN (at1 stateRoster s) (at1 stateCap s)))=_
  rw [stateRosterExact,stateKeyExact,stateCapExact]
theorem stateOutputExact (s:M):at1 stateOutputPR s=at2 successOutputPR (stateRosterM s) (successKey (stateKeyM s) (stateRosterM s) (stateCapM s)):=by
  unfold stateOutputPR at1 successKey
  simp only [twoE,pairE]
  change at2 successOutputPR (at1 stateRoster s) (pairN (at1 stateKey s) (pairN (at1 stateRoster s) (at1 stateCap s)))=_
  rw [stateRosterExact,stateKeyExact,stateCapExact]
theorem stateNextExact (L:CoreLeafOps)(leafCap:PR 1)(s c:M):
    let q:=stateKeyM s
    let p:=stateProofM s
    let w:=stateRosterM s
    let k:=stateCapM s
    let j:=selectedReply L q p w k
    let a:=markerArg L q p w k
    at2 (stateNextPR L leafCap) s c=sourceState
      (at2 (corePredPR L) p j)
      (at4 (selectedRosterPR L) q p w k)
      (normMax (normMax (normMax k j) a) (coreCap leafCap (at2 (corePredPR L) p j))) q:=by
  dsimp only
  unfold stateNextPR at2
  rw [oneE,Equations.proj]
  change at1 (stateNext1PR L leafCap) s=_
  unfold stateNext1PR at1 stateCapNextPR
  rw [sourceStatePRExact,normMaxExact,normMaxExact,normMaxExact,oneE]
  change sourceState (at1 (stateApply (selectedPredPR L)) s) (at1 (stateApply (selectedRosterPR L)) s)
    (normMax (normMax (normMax (at1 stateCap s) (at1 (stateReplyPR L) s)) (at1 (stateArgPR L) s)) (coreCap leafCap (at1 (stateApply (selectedPredPR L)) s))) (at1 stateKey s)=_
  unfold stateReplyPR stateArgPR
  simp only [stateApplyExact,stateCapExact,stateKeyExact,selectedPredExact]
  rfl
theorem stateReceiptExact (L:CoreLeafOps)(s c:M):
    let q:=stateKeyM s
    let p:=stateProofM s
    let w:=stateRosterM s
    let k:=stateCapM s
    let j:=selectedReply L q p w k
    let r:=selectedRule L q p w k
    let a:=ordM (at2 (corePredPR L) p j)
    let h:=at2 (coreStepPR L) p j
    at2 (stateReceiptPR L) s c=
       if rtag r=lit 4 then at2 inflatedTwoReceiptPR h a else at2 inflatedReceiptPR h a:=by
  dsimp only
  unfold stateReceiptPR at2
  rw [oneE,Equations.proj]
  change at1 (stateReceipt1PR L) s=_
  unfold stateReceipt1PR at1
  simp only [eqIfE',constE,oneE,twoE]
  change (if rtag (at1 (stateRulePR L) s)=lit 4 then
    at2 inflatedTwoReceiptPR (at1 (stateRawReceiptPR L) s) (ordM (at1 (stateApply (selectedPredPR L)) s))
    else at2 inflatedReceiptPR (at1 (stateRawReceiptPR L) s) (ordM (at1 (stateApply (selectedPredPR L)) s)))=_
  unfold stateRulePR stateRawReceiptPR
  rw [stateApplyExact,stateApplyExact,stateApplyExact,selectedPredExact,selectedStepExact]
  rfl

/-- Core machine specialization; actual proof-derived seed, guard,
base and weight are supplied by the fixed source family, not fabricated
from the marker invariant. -/
def markerReadyCode (L:CoreLeafOps)(leafCap:PR 1)(seed:PR 1)(guard:PR 2)(base weight:PR 1):ReadySourceCode where
  seed:=seed
  guard:=guard
  rank:=stateRankPR
  base:=base
  stop:=stateStopPR
  next:=stateNextPR L leafCap
  receipt:=stateReceiptPR L
  resource:=stateCap
  weight:=weight
#print axioms stateNextExact
#print axioms stateReceiptExact
end PALogic.Spec.PA.Signed.FalsePlan
