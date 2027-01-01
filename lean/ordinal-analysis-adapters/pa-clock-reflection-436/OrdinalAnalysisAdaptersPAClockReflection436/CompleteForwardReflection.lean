import OrdinalAnalysisAdaptersPAClockReflection436.ProperForwardGlue
import OrdinalAnalysisAdaptersPAClockReflection436.InitialCompleteSourceRoot
import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourceOldPoint
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Signed.Preproof.InitialSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open OrdinalAnalysis.PAReflection

theorem completeRootLaw (d:FamilySourceData)(hd:d.Valid):
    InitialRootLaw CompleteSource.leafCheckPR CompleteSource.leafCapPR d (fullExtraPR d .zero):=by
  intro M _ _ f c s n hs hf hc
  exact completeRootFromAccepted d .zero hd f c s n hs hf hc

theorem completeForwardReflectionOfLocal
    (source:∀(M:Type)[Ops M][Model M],
      SourceLeafLocal (M:=M) CompleteSource.ops CompleteSource.leafCheckPR CompleteSource.leafCapPR quadraticGrowPR):
    Aperture.PRA.Quantified.Derives [] (.imp clockFormula literalReflection):=by
  obtain ⟨d,hd⟩:=familySourceDataExists
  exact properForwardReflection CompleteSource.ops CompleteSource.leafCheckPR CompleteSource.leafCapPR d
    (fullExtraPR d .zero) source (completeRootLaw d hd)
/-- The same construction also gives the three executable PR codes,
with their literal forward matrix rather than a totality oracle. -/
theorem completeForwardDataOfLocal
    (source:∀(M:Type)[Ops M][Model M],
      SourceLeafLocal (M:=M) CompleteSource.ops CompleteSource.leafCheckPR CompleteSource.leafCapPR quadraticGrowPR):
    ∃ challenge:PR 1, ∃ witness receipt:PR 2, ForwardNumerical challenge witness receipt:=by
  obtain ⟨d,hd⟩:=familySourceDataExists
  exact ⟨_,_,_,properForwardNumerical CompleteSource.ops CompleteSource.leafCheckPR CompleteSource.leafCapPR d
    (fullExtraPR d .zero) source (completeRootLaw d hd)⟩
#print axioms completeRootLaw
#print axioms completeForwardReflectionOfLocal
#print axioms completeForwardDataOfLocal
end PALogic.Spec.PA.Signed.Preproof.InitialSource
