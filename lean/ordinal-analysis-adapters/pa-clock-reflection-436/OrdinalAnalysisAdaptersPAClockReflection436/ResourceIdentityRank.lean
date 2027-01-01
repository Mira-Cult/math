import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityLocal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.ResourceIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.NormalizedIdentity
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
local notation "oneOrd" => consN (Z:M) Z
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem identityChildRank (s i:M)(h:Valid s)(kind:nextKind s i=Z):
    NormalizedIdentity.rankM (nextPayload s i)=NormalizedIdentity.rankM (NormalizedIdentity.nextM s i):=by
  rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,j,hp,t,rfl⟩
  · rw [nextPayloadNormal,kind,ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm)]
    by_cases t:F (Identity.ruleM p i)=lit 3
    · rw [ite_eq_left t,nextNormal,ite_eq_right (by rw [t];exact litNe 3 2 (by decide)),rankNormal,rankNormal,addMarkerCount]
    · rw [ite_eq_right t]
  · rw [nextPayloadPending]

def nextRankPR :PR 2:=eqIf nextKindPR (constant 1) (one Identity.finiteOrdinalPR (constant 2))
  (one NormalizedIdentity.rankPR nextPayloadPR)
def nextRank (s i:M):M:=at2 nextRankPR s i
theorem nextRankExact (s i:M):nextRank s i=if nextKind s i=O then resourceRank else NormalizedIdentity.rankM (nextPayload s i):=by
  unfold nextRank nextRankPR at2
  simp only [eqIfE',oneE,constE];rfl

def nextEndPR :PR 2:=eqIf nextKindPR (constant 1) (one Preproof.endP nextPayloadPR)
  (one NormalizedIdentity.endPR nextPayloadPR)
def nextEnd (s i:M):M:=at2 nextEndPR s i
theorem nextEndExact (s i:M):nextEnd s i=if nextKind s i=O then Preproof.endM (nextPayload s i) else NormalizedIdentity.endM (nextPayload s i):=by
  unfold nextEnd nextEndPR at2
  simp only [eqIfE',oneE,constE];rfl

def receiptPR :PR 2:=eqIf nextKindPR (constant 1)
  (at4Expr SmallRank.receiptPR .zero (triplePR (one Identity.countPR (one originalP (.proj 0)))) .zero (constant 2))
  NormalizedIdentity.receiptPR
def receiptM (s i:M):M:=at2 receiptPR s i
theorem receiptExact (s i:M):receiptM s i=if nextKind s i=O then SmallRank.receipt Z (triple (Identity.countM (original s))) Z (lit 2)
    else NormalizedIdentity.receiptM s i:=by
  unfold receiptM receiptPR at2
  simp only [eqIfE',at4ExprExact,tripleExact,oneE,constE,Equations.proj,Equations.zero];rfl

theorem stepReceipt (s i k:M)(h:Valid s)(live:NormalizedIdentity.Live s i):
    ReceiptInfo (receiptM s i) (NormalizedIdentity.rankM s) (appendM (nextRank s i) oneOrd) k:=by
  rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,j,hp,t,rfl⟩
  · rw [receiptExact,nextRankExact]
    by_cases kind:nextKind (normalM p) i=O
    · rw [ite_eq_left kind,ite_eq_left kind,rankNormal,(normalFields p).2.1,scaledRankExact,resourceRankExact,rankFiniteSucc]
      have nz:F (Identity.ruleM p i)≠Z:=(liveNormal p i).mp live
      have lt:Identity.countM (Identity.nextM p i)<ₚIdentity.countM p:=(Identity.identityStepAdmitted p i hp nz).2
      have big:(lit 2:M)<ₚtriple (Identity.countM p):=by
        rcases casesZS (Identity.countM p) with z|⟨a,z⟩
        · rw [z] at lt;exact False.elim (noSuccZ _ lt)
        · rw [z,tripleSucc];exact leSucc (leSucc (leSucc (leZ _)))
      exact SmallRank.receiptInfo _ _ _ _ _ (.inr ⟨rfl,big⟩) (fun e=>False.elim (notLT _ e))
    · have zero:nextKind (normalM p) i=Z:=by
        rw [nextKindNormal] at kind ⊢
        by_cases t:F (Identity.ruleM p i)=lit 4∧i=Z
        · rw [ite_eq_left t] at kind;contradiction
        · rw [ite_eq_right t]
      rw [ite_eq_right kind,ite_eq_right kind,identityChildRank _ _ h zero]
      exact NormalizedIdentity.stepReceipt _ _ _ h.1 live
  · have z:=nextKindPending p j i
    have ne:nextKind (pendingM p j) i≠O:=by rw [z];exact fun e=>Equations.nz _ e.symm
    rw [receiptExact,nextRankExact,ite_eq_right ne,ite_eq_right ne,nextPayloadPending]
    exact NormalizedIdentity.stepReceipt _ _ _ h.1 live

#print axioms stepReceipt
end PALogic.Spec.PA.Signed.ResourceIdentity
