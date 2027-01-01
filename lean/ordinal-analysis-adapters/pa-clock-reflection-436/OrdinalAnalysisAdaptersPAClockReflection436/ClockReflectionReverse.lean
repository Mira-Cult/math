import OrdinalAnalysisAdaptersPAClockReflection436.ClockFinalRightOffset
import OrdinalAnalysisAdaptersPAClockReflection436.ClockMacroFinalOffset
import OrdinalAnalysisAdaptersPAClockReflection436.ClockProofAtFinal

/-! The actual primitive-recursive certificate family for the finite
ordinal cuts of the original authored stack, and its literal quantified
PRA reverse reflection reduction. No semantic reflection/WF premise. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalAnalysis.PAReflection.Source
open Aperture.PRA Aperture.PRA.Object Aperture.PRA.Quantified
open Aperture.Bridge
open OrdinalAnalysis.PAReflection.Source.At
open OrdinalAnalysis.PAReflection.Reverse
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt
variable {M:Type} [Ops M] [Model M]

def actualFinalOffsets : At.FinalOffsets := ⟨finalLeftOffset,finalRightOffset⟩
theorem actualFinalParity : At.FinalParity actualFinalOffsets M where
  missing n := missingOnlyZero n
  finalTag n := finalImpTag n
  finalLeft n := finalLeftAtParity n
  finalRight n := finalRightAtParity n

/-- Executable PR syntax printer from three explicit finite source
proof certificates. It is not a proof search. -/
def clockProofIndexWith (d:Templates) : PR 1 :=
  At.acceptedClockProof d actualLocalOffsets actualFinalOffsets

theorem clockProofIndexAcceptedWith (d:Templates) (n:M):
    VProof (at1 (clockProofIndexWith d) n) (at1 sentencePR (at1 bodyProgramB n)) :=
  At.acceptedClockModel d actualLocalOffsets actualFinalOffsets actualLocalParity actualFinalParity n

/-- The mathematically fixed default finite source certificates may be
chosen noncomputably at elaboration time; the resulting code is PR. -/
noncomputable def clockProofIndex : PR 1 := clockProofIndexWith defaultTemplates

theorem clockProofIndexAccepted (n:M):
    VProof (at1 clockProofIndex n) (at1 sentencePR (at1 bodyProgramB n)) :=
  clockProofIndexAcceptedWith defaultTemplates n

theorem reverseReductionWith (d:Templates) : Aperture.PRA.Quantified.Derives [] (.imp literalReflection clockFormula) :=
  At.reverseFromParity d actualLocalOffsets actualFinalOffsets (fun _ _ _=>actualLocalParity) (fun _ _ _=>actualFinalParity)

theorem reverseReduction : Aperture.PRA.Quantified.Derives [] (.imp literalReflection clockFormula) :=
  reverseReductionWith defaultTemplates

#print axioms clockProofIndexAcceptedWith
#print axioms reverseReductionWith
#print axioms clockProofIndexAccepted
#print axioms reverseReduction
end OrdinalAnalysis.PAReflection.Source
