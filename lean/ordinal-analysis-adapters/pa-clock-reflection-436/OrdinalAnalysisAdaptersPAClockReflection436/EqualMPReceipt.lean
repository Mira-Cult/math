import OrdinalAnalysisAdaptersPAClockReflection436.EqualMPBounds
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceMembers
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.NormalizedMP.Equal
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.NormalizedMP
open PALogic.Spec.PA.Signed.Preproof PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
local notation "oneOrd"=>consN (Z:M) Z

def equalStepPR:PR 2:=
  let p:PR 2:=.proj 0
  NormalizedIdentity.at4Expr SmallRank.receiptPR (one coeffPR p) (triplePR (one countPR p)) (one targetCoeffPR p) targetTailPR
def equalStep (p d:M):M:=at2 equalStepPR p d
theorem equalStepExact (p d:M):equalStep p d=
    SmallRank.receipt (coeff p) (triple (count p)) (targetCoeff p) (targetTail p d) := by
  unfold equalStep equalStepPR at2
  rw [NormalizedIdentity.at4ExprExact,oneE,Equations.proj,tripleExact,oneE,Equations.proj,oneE,Equations.proj]
  rfl

theorem equalStepPaid (p i d c:M)(h:Guard p d)(live:MP.modeM p<ₚlit 3)(paid:crossBudget d≤ₚc):
    ReceiptInfo (equalStep p d) (rankM p) (appendM (rank (targetCoeff p) (targetTail p d)) oneOrd) c := by
  rw [equalStepExact,rankExact,scaledRankExact,rankFiniteSucc]
  apply receiptInfo
  · exact (childCoord p i d h live).2.2
  · intro lt
    rw [targetTailExact]
    by_cases z:MP.modeM p=lit 2
    · have vv:coeff p=Z:=by
        have e:pairN (lit 2) (MP.payloadM p)=p:=by rw [←z];exact decodePair _
        rw [←e,coeff2]
      rw [targetCoeffExact,vv,predZ] at lt
      exact False.elim (notLT _ lt)
    · rw [ite_eq_right z];exact paid

/-- Existing actual proper child is padded to the common sibling rank.
The original finite source budget is paid by an actual retained
absence marker in that child's own sequent. No additional member or
absence is introduced by padding (Acc index zero). -/
theorem equalChild (leaf:PR 1)(p i d child:M)(h:Guard p d)(live:MP.modeM p<ₚlit 3)
    (proper:properCore leaf child)
    (ord:ordM child=rankM (GroundedMP.nextM p i))
    (marker:member (pairN (lit 3) (crossBudget d)) (endM child)):
    let q:=SmallPadding.padM child (targetCoeff p) (targetTail p d)
      (coeff (GroundedMP.nextM p i)) (triple (count (GroundedMP.nextM p i)))
    properCore leaf q∧ordM q=rank (targetCoeff p) (targetTail p d)∧
      endM q=endM child∧cutM q=cutM child∧accM q=accM child := by
  dsimp only
  rw [rankExact,scaledRankExact] at ord
  have coords:=childCoord p i d h live
  apply SmallPadding.padProper leaf child _ _ _ _ proper ord coords.1
  intro lt
  have bound:crossBudget d≤ₚresourceBound (endM child):=resourceMemberBound _ _ marker
  have guard:resourceBound (endM child)≤ₚguardBase (endM child) (accM child):=by
    rw [guardBaseExact]
    split
    · exact leR _
    · exact leTrans (leStep _) (leTrans (leStep _) (power3Growth _))
  rcases coords.2.1 with z|b
  · have vv:coeff p=Z:=by
      have e:pairN (lit 2) (MP.payloadM p)=p:=by rw [←z];exact decodePair _
      rw [←e,coeff2]
    rw [targetCoeffExact,vv,predZ] at lt
    exact False.elim (noSuccZ _ lt)
  · exact leTrans b (leTrans bound guard)

#print axioms equalStepPaid
#print axioms equalChild
end PALogic.Spec.PA.Signed.NormalizedMP.Equal
