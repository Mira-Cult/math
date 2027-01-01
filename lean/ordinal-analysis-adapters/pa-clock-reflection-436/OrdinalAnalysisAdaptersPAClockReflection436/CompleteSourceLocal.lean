import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourceCasePoints
import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourceInductionPoint
import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourceAdmissionCases
import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourceTags
import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourcePairedPoint
import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourcePrefixPoint
import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourcePairEntry
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceLoopPoint
import OrdinalAnalysisAdaptersPAClockReflection436.QuadraticSourceGrow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof.CompleteSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix PALogic.Spec.PA.Signed.FalsePlan
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]

theorem framePoint (s i d:M)(h:UnifiedSource.Guard0 s d):
    Point quadraticGrowPR (UnifiedSource.leafM Z s d) i:=by
  rcases sourceTagFamily s h.1 with t|t|⟨m,t⟩|t|t|t
  · exact frameMP _ quadraticGrowLaw s i d h t
  · exact frameGen _ s i d h t
  · exact frameMacro _ quadraticGrowLaw m s i d h t
  · exact frameArithmetic _ quadraticGrowLaw s i d h t
  · exact framePairPoint s i d h t
  · exact frameInduction _ quadraticGrowLaw s i d h t

theorem unifiedPoint (t s i d:M)(h:UnifiedSource.Guard t s d):
    Point quadraticGrowPR (UnifiedSource.leafM t s d) i:=by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact framePoint s i d h
  · exact mpLeafPoint _ quadraticGrowLaw s i d h
  · exact identityPoint _ quadraticGrowLaw s i d h
  · exact inductionPrefixPoint _ quadraticGrowLaw s i d h
  · apply oldSourcePoint quadraticGrowPR (lit 4) s d i (.inr (.inr (.inr (.inr ⟨rfl,h⟩)))) (.inr (.inr (.inr rfl)))
    · intro eq;exact False.elim (Equations.nz _ eq)
    · exact FullSource.loopPoint _ quadraticGrowLaw s i d h

/-- Local source laws for the literal finite numerical dispatcher, in
every PRA model. The guard admits exactly the original source ingress,
normalized finite source families, and the two paired families. -/
theorem sourceLeafLocal : SourceLeafLocal (M:=M) ops leafCheckPR leafCapPR quadraticGrowPR:=by
  intro q j _ _ h
  change Point quadraticGrowPR q j
  rcases admittedCases q h with old|⟨e,v⟩|⟨e,v⟩
  · rcases FullSource.admittedCases q old with ⟨e,v⟩|⟨m,e,v⟩|⟨e,v⟩
    · rw [e];exact unifiedPoint _ _ _ _ v
    · rw [e];exact macroPoint _ quadraticGrowLaw m _ _ _ v
    · rw [e];exact arithmeticPoint _ quadraticGrowLaw _ _ _ v
  · rw [e];exact pairedPoint _ quadraticGrowLaw _ _ _ v
  · rw [e];exact prefixPoint _ quadraticGrowLaw _ _ _ v

#print axioms sourceLeafLocal
end PALogic.Spec.PA.Signed.Preproof.CompleteSource
