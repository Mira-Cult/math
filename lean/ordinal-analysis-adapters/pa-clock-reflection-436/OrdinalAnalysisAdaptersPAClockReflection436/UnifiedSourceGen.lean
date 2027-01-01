import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceAdmission
import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceCapRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.UnifiedSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open OrdinalProperties.Goodstein.Model BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
local notation "oneOrd"=>consN (Z:M) Z

theorem frameEnd (s d:M):endM (leafM Z s d)=GroundedMP.frameEnd s:=by
  rw [(fields Z s d).2.1];unfold endOf;rw [ite_eq_left rfl]
theorem frameOrdinal (s d:M):ordM (leafM Z s d)=NormalizedGen.rankM s:=by
  rw [(fields Z s d).2.2.1];unfold ordOf;rw [ite_eq_left rfl,SourceLeaf.frameRankExact,NormalizedGen.rankExact,NormalizedGen.coeffExact]
theorem genGuard (s i d:M)(h:Guard0 s d)(tag:F (G (MP.proofM s))=lit 1):Guard0 (NormalizedGen.nextM s i) d:=by
  have e:=NormalizedGen.sourceStep s i d Z h.1 tag h.2.1
  exact ⟨e.1,e.2.1,SourceLeaf.genMarkerRetained s i _ h.1 tag h.2.2.1,SourceLeaf.genMarkerRetained s i _ h.1 tag h.2.2.2⟩

theorem genChild (s i d c:M)(h:Guard0 s d)(tag:F (G (MP.proofM s))=lit 1):
  let p:=leafM Z s d
  let q:=leafM Z (NormalizedGen.nextM s i) d
  properCore leafCheckPR q ∧
  ReceiptInfo (NormalizedGen.receiptM s i) (ordM p) (appendM (ordM q) oneOrd) c ∧
  cutM q=cutM p ∧ accM q=accM p:=by
  dsimp only
  refine ⟨leafProper Z _ _ (.inl ⟨rfl,genGuard s i d h tag⟩),?_,?_,?_⟩
  · rw [frameOrdinal,frameOrdinal];exact (NormalizedGen.sourceStep s i d c h.1 tag h.2.1).2.2
  · rw [(fields Z _ d).2.2.2.1,(fields Z s d).2.2.2.1]
  · rw [(fields Z _ d).2.2.2.2.1,(fields Z s d).2.2.2.2.1]

theorem genCap (s i d N:M)(h:Guard0 s d)(tag:F (G (MP.proofM s))=lit 1)
    (bound:leafCap (leafM Z s d)≤ₚN)(hi:i≤ₚN):
    leafCap (leafM Z (NormalizedGen.nextM s i) d)≤ₚN:=by
  have old:=(capBound Z s d N).mp bound
  apply (capBound Z _ d N).mpr
  refine ⟨old.1,?_,?_⟩
  · unfold endOf at old ⊢
    rw [ite_eq_left rfl] at old ⊢
    rw [(NormalizedGen.localRule s i h.1 tag).2.2,resourceCons]
    rw [rawPos,fstPair,ite_eq_right (show (Z:M)≠lit 3 from fun e=>Equations.nz _ e.symm)]
    rw [resourceCons,fstPair,sndPair,ite_eq_left rfl]
    exact (normMaxLe _ _ _).mpr ⟨hi,old.2.1⟩
  · unfold ownCap at old ⊢
    rw [ite_eq_left rfl] at old ⊢
    rw [NormalizedGen.nextExact,(MP.frameFields _ _ _ _).2.2.1]
    exact leTrans (SourceLeaf.envMaxUpdate _ _ _) ((normMaxLe _ _ _).mpr ⟨hi,old.2.2⟩)

#print axioms genChild
#print axioms genCap
end PALogic.Spec.PA.Signed.Preproof.UnifiedSource
