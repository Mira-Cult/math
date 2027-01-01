import OrdinalAnalysisAdaptersPAClockReflection436.InductionPrefixCode
import OrdinalAnalysisAdaptersPAClockReflection436.SourceMPCutBound
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Induction.ProperPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Induction PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.NumericSyntax.Model PALogic.Spec.PA.NumericSyntax
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]

/-- Literal source induction body complexity is invariant under the
actual masked grounding, and is bounded by its original proof code. -/
theorem bodyBudget (s d:M)(h:VProof (MP.proofM s) (MP.formM s))
    (tag:F (G (MP.proofM s))=lit 18)(bound:G (MP.proofM s)≤ₚd):
    at1 logicalSizePR (a s)≤ₚS d:=by
  have hread:=acceptedInductionMachine _ _ h tag
  dsimp only at hread
  have hv:at1 formHeightPR (G (sourceField 1 (MP.proofM s)))≠Z:=((vFormIff _).mp hread.1).2
  unfold a
  rw [groundExceptSize _ _ _ hv]
  exact leTrans (sourceFieldLogicalBound 1 _ hread.1) (leSucc bound)

theorem bodyCutBound (s d n:M)(h:VProof (MP.proofM s) (MP.formM s))
    (tag:F (G (MP.proofM s))=lit 18)(bound:G (MP.proofM s)≤ₚd):
    cutRank (rawNeg (instRaw (x s) (a s) n))≤ₚS d := by
  have hv:at1 formHeightPR (a s)≠Z:=(acceptedInductionGrounded _ _ _ h tag).1
  rw [cutRankNeg]
  unfold instRaw
  rw [logicalSizeSub _ _ _ hv]
  have b:=bodyBudget s d h tag bound
  rcases casesZS (at1 logicalSizePR (a s)) with z|⟨u,e⟩
  · rw [z,predZ];exact leZ _
  · rw [e,predS];exact leTrans (leStep _) (e ▸ b)

/-- Explicit finite-tail bound at the quantified induction handoff.
The model arithmetic uses the actual loop state and original static
source syntax, including its real resource-tail reserve. -/
theorem loopTailBound (p i d:M)(h:VProof (MP.proofM (frame p)) (MP.formM (frame p)))
    (tag:F (G (MP.proofM (frame p)))=lit 18)(bound:G (MP.proofM (frame p))≤ₚd):
    triple (ResourceRank.count (nextLoop p i))≤ₚ
      triple (S (S (S (S ((S d⊕ₚS d)⊕ₚi))))⊕ₚtriple i) := by
  rw [nextLoopExact,ResourceRank.countExact,ResourceRank.reserveLoop]
  have fields:=Induction.nodeFields (Z:M) (x (frame p)) (a (frame p)) i (consN (pairN (lit 3) i) (end4M (frame p)))
  rw [Induction.countExact,fields.1,fields.2.2.1,fields.2.2.2.1,ite_eq_left rfl]
  apply tripleMono
  apply leAddRight
  unfold doubleSize
  have b:=bodyBudget (frame p) d h tag bound
  have bb:=leTrans (leAddRight b _) (leAddLeft _ b)
  have bb':S (S (S (S (at1 logicalSizePR (a (frame p))⊕ₚat1 logicalSizePR (a (frame p))))))≤ₚS (S (S (S (S d⊕ₚS d)))):=leSucc (leSucc (leSucc (leSucc bb)))
  have q:=leAddRight bb' i
  rw [show S (S (S (S (S d⊕ₚS d))))⊕ₚi=S (S (S (S ((S d⊕ₚS d)⊕ₚi)))) by simp only [addSucc]] at q
  exact q

#print axioms bodyBudget
#print axioms bodyCutBound
#print axioms loopTailBound
end PALogic.Spec.PA.Signed.Induction.ProperPrefix
