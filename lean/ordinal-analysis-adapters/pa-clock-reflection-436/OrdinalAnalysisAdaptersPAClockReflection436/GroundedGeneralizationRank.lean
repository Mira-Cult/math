import OrdinalAnalysisAdaptersPAClockReflection436.SourceGeneralizationPrinter
import OrdinalAnalysisAdaptersPAClockReflection436.MPSourceRank
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Signed
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

theorem groundedGenOrdinalStep (d f e w i:M)(h:VProof d f)
    (tag:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G d)=lit 1):
    lessM (at1 MP.sourceOrdPR (at2 groundedGenNextPR (groundedFrame d f e w) i))
      (at1 MP.sourceOrdPR (groundedFrame d f e w))=O:=by
  obtain ⟨_,_,hh,_,_,_⟩:=acceptedGenGrounded d f e i h tag
  rw [groundedGenNextExact,MP.sourceOrdExact,MP.sourceOrdExact]
  unfold MP.sourceOrd
  change lessM (MP.omegaRank (S (MP.twice (Aperture.PRA.Packed.F (MP.proofM (MP.frameM (sourceChild 2 d) (sourceField 1 d) (setDyn (sourceField 0 d) i e) w)))))) (MP.omegaRank (S (MP.twice (Aperture.PRA.Packed.F (MP.proofM (MP.frameM d f e w))))))=O
  rw [(MP.frameFields _ _ _ _).1,(MP.frameFields _ _ _ _).1]
  apply MP.omegaRankStrict
  exact leTrans (MP.twiceHeight _ _ (show Aperture.PRA.Packed.F (sourceChild 2 d)<ₚAperture.PRA.Packed.F d from by rw [hh]; exact leR _)) (leStep _)

#print axioms groundedGenOrdinalStep
end PALogic.Spec.PA.Signed
