import OrdinalAnalysisAdaptersPAClockReflection436.CompleteForwardReflection
import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourceLocal
import OrdinalAnalysisAdaptersPAClockReflection436.ReflectionCapabilities
import OrdinalAnalysis.Adapters

/-! The original PA diagonal clock and uniform Σ₁ reflection are literally
interderivable in quantified PRA. The forward direction uses the complete
actual source dispatcher, including the finite induction loop and both
paired substitution cases; the reverse direction uses the explicit
primitive-recursive indexed proof printer. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalAnalysis.PAReflection.FullReflection
open Aperture.PRA Aperture.PRA.Quantified
open Aperture.Bridge
open OrdinalAnalysis OrdinalAnalysis.Adapters
open OrdinalAnalysis.PAReflection.Capabilities
open OrdinalAnalysisAdaptersPRA436.QuantifiedCertificates
open PALogic.Spec.PA.Signed.Preproof

theorem forward : Derives [] (.imp clockFormula literalReflection) :=
  InitialSource.completeForwardReflectionOfLocal
    (fun _ _ _ => CompleteSource.sourceLeafLocal)

theorem backward : Derives [] (.imp literalReflection clockFormula) :=
  Source.reverseReduction

theorem forwardPrograms : ∃ challenge : PR 1, ∃ witness receipt : PR 2,
    ForwardNumerical challenge witness receipt :=
  InitialSource.completeForwardDataOfLocal
    (fun _ _ _ => CompleteSource.sourceLeafLocal)

noncomputable def objectReflection :
    Capability.Justification.ObjectReflectionCalibration base provable fragment trueInstances clockTotal
      baseTruth clockFormula literalReflection :=
  objectReflectionOfForward forward

theorem reflection :
    Capability.Strength.ReflectionCalibration provable fragment trueInstances clockTotal :=
  reflectionOfForward forward

def profile : Profile ⟨"PA", "literal diagonal ε₀ stack / uniform Σ₁ reflection", some "PRA"⟩ Unit :=
  ⟨()⟩

abbrev ObjectReflectionDictionary (_ : Unit) :=
  Capability.Justification.ObjectReflectionCalibration base provable fragment trueInstances clockTotal
    baseTruth clockFormula literalReflection

abbrev ReflectionDictionary (_ : Unit) :=
  Capability.Strength.ReflectionCalibration provable fragment trueInstances clockTotal

noncomputable instance providesObjectReflection : Provides profile ObjectReflectionDictionary :=
  provide _ _ objectReflection

instance providesReflection : Provides profile ReflectionDictionary :=
  provide _ _ reflection

noncomputable example : Provides profile ObjectReflectionDictionary := inferInstance
example : Provides profile ReflectionDictionary := inferInstance

#print axioms forward
#print axioms backward
#print axioms forwardPrograms
#print axioms objectReflection
#print axioms reflection
#print axioms providesObjectReflection
#print axioms providesReflection
end OrdinalAnalysis.PAReflection.FullReflection
