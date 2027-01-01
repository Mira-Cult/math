import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityStep
import OrdinalAnalysisAdaptersPAClockReflection436.IdentityExecution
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

def debtReceiptPR :PR 2:=
  let p:=one originalP (.proj 0)
  let n:=one Identity.countPR p
  let c:=one Identity.countPR (two Identity.nextPR p (.proj 1))
  eqIf (one first ResourceIdentity.rulePR) (constant 4)
    (at4Expr SmallRank.receiptPR .zero (triplePR n) .zero
      (eqIf nextKindPR (constant 1) (constant 3) (inc (triplePR c))))
    ResourceIdentity.receiptPR
def debtReceipt (s i:M):M:=at2 debtReceiptPR s i
theorem debtReceiptExact (s i:M):
    debtReceipt s i=if F (ResourceIdentity.ruleM s i)=lit 4 then
      SmallRank.receipt Z (triple (Identity.countM (original s))) Z
        (if nextKind s i=O then lit 3 else S (triple (Identity.countM (Identity.nextM (original s) i))))
      else ResourceIdentity.receiptM s i:=by
  unfold debtReceipt debtReceiptPR at2
  simp only [eqIfE',at4ExprExact,oneE,fE,constE,tripleExact,twoE,Equations.proj,Equations.zero,incE];rfl

theorem stepDebtReceipt (s i k:M)(h:Valid s)(live:NormalizedIdentity.Live s i):
    ReceiptInfo (debtReceipt s i) (NormalizedIdentity.rankM s)
      (if F (ResourceIdentity.ruleM s i)=lit 4 then appendM (appendM (nextRank s i) oneOrd) oneOrd
       else appendM (nextRank s i) oneOrd) k:=by
  rw [debtReceiptExact]
  by_cases tag:F (ResourceIdentity.ruleM s i)=lit 4
  · rw [ite_eq_left tag,ite_eq_left tag]
    rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,j,hp,t,rfl⟩
    · have nz:F (Identity.ruleM p i)≠Z:=(liveNormal p i).mp live
      have next:=Identity.identityStepAdmitted p i hp nz
      have lt:=next.2
      rw [(normalFields p).2.1,rankNormal,scaledRankExact,nextRankExact]
      rcases kindCases _ _ h with zero|one
      · have ne:nextKind (normalM p) i≠O:=by rw [zero];exact fun e=>Equations.nz _ e.symm
        rw [ite_eq_right ne,ite_eq_right ne,identityChildRank _ _ h zero,nextNormal]
        have t:F (Identity.ruleM p i)=lit 4:=by
          rw [ruleExact,ite_eq_right ne,NormalizedIdentity.ruleNormal,viewM,fstPair] at tag;exact tag
        rw [ite_eq_right (by rw [t];exact litNe 4 2 (by decide)),rankNormal,scaledRankExact,rankFiniteSucc,rankFiniteSucc]
        exact SmallRank.receiptInfo _ _ _ _ _ (.inr ⟨rfl,tripleRoom lt⟩) (fun e=>False.elim (notLT _ e))
      · rw [ite_eq_left one,ite_eq_left one,resourceRankExact,rankFiniteSucc,rankFiniteSucc]
        have pos:=Identity.identityCountPositive _ next.1
        have big:(lit 3:M)<ₚtriple (Identity.countM p):=by
          have mid: (O:M)≤ₚIdentity.countM (Identity.nextM p i):=by
            rcases casesZS (Identity.countM (Identity.nextM p i)) with z|⟨a,z⟩
            · contradiction
            · rw [z];exact leSucc (leZ _)
          have a: (lit 2:M)≤ₚIdentity.countM p:=leTrans (leSucc mid) lt
          have b:=tripleMono a
          have calc2:triple (lit 2:M)=lit 6:=by change triple (S (S Z))=_;rw [tripleSucc,tripleSucc];unfold triple;rw [addZ,addZ];rfl
          rw [calc2] at b
          exact leTrans (leStep _) (leTrans (leStep _) b)
        exact SmallRank.receiptInfo _ _ _ _ _ (.inr ⟨rfl,big⟩) (fun e=>False.elim (notLT _ e))
    · have nz:nextKind (pendingM p j) i≠O:=by rw [nextKindPending];exact fun e=>Equations.nz _ e.symm
      rw [ruleExact,ite_eq_right nz,NormalizedIdentity.rulePending,viewM,fstPair] at tag
      exact False.elim (litNe 2 4 (by decide) tag)
  · rw [ite_eq_right tag,ite_eq_right tag];exact stepReceipt _ _ _ h live

#print axioms stepDebtReceipt
end PALogic.Spec.PA.Signed.ResourceIdentity
