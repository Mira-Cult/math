import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedMPGuard
import OrdinalAnalysisAdaptersPAClockReflection436.SignedCutRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]

/-- The inherited cut degree is bounded by the original finite proof
syntax, independently of the actual numeral substitutions. -/
theorem mpGroundCutBound (s d:M)(h:VProof (MP.proofM s) (MP.formM s))
    (tag:F (G (MP.proofM s))=Z)(bound:G (MP.proofM s)≤ₚd):
    cutRank (rawNeg (GroundedMP.implication s))≤ₚsyntaxBudget d ∧
    cutRank (rawNeg (GroundedMP.pRaw s))≤ₚsyntaxBudget d := by
  have b:=mpConjBudget s d h tag bound
  rw [cutRankNeg,cutRankNeg,GroundedMP.implicationExact]
  change P (at1 logicalSizePR (pairN (lit 3) (pairN (GroundedMP.pRaw s) (GroundedMP.qRaw s))))≤ₚsyntaxBudget d ∧ _
  rw [logicalSizeImp,predS,GroundedMP.groundPSize _ h tag,GroundedMP.groundQSize _ h tag]
  unfold MP.conjCount MP.twice at b
  let a:=at1 logicalSizePR (MP.pRaw s)
  let q:=at1 logicalSizePR (MP.qRaw s)
  have sum:a⊕ₚq≤ₚsyntaxBudget d:=leTrans (leTrans (leParts _ _) (leTrans (leStep _) (leStep _))) b
  have pl:P a≤ₚa:=by
    rcases casesZS a with z|⟨u,e⟩
    · rw [z,predZ];exact leR _
    · rw [e,predS];exact leStep _
  exact ⟨sum,leTrans (leTrans pl (leParts a q)) sum⟩

#print axioms mpGroundCutBound
end PALogic.Spec.PA.Signed.Preproof
