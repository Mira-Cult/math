import OrdinalAnalysisAdaptersGuardedStockTransport436.Transport
import OrdinalAnalysis.Adapters

/-! The two existing source-transport capabilities on the exact
raw-to-guarded translation. Instances are scoped to the specified
finite-order numerical-equation source, not all of Stock. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.GuardedStockTransport
open OrdinalAnalysis Capability.Reduction
open GuardedTerminal (target machine)

def key (k : Nat) : Adapters.AdapterKey where
  theory := s!"Z_{k} closed numerical-equation fragment (guard-extended normal certificates)"
  analysis := "Literal guarded Board terminal transport"
  base := none

def profile {k : Nat} (h : 1<k) :
    Adapters.Profile (key k) (SourceTranslation (source k h)) :=
  ⟨translation h⟩

abbrev liftContract {k : Nat} (h : 1<k) (F : SourceTranslation (source k h)) :=
  SourceTerminalLift (source k h) (target h) (machine k) F

abbrev reflectionContract {k : Nat} (h : 1<k) (F : SourceTranslation (source k h)) :=
  SourceNormalizationReflected (source k h) (target h) F

scoped instance liftProvides {k : Nat} (h : 1<k) :
    Adapters.Provides (profile h) (liftContract h) :=
  Adapters.provide _ _ (terminalLift h)

scoped instance reflectionProvides {k : Nat} (h : 1<k) :
    Adapters.Provides (profile h) (reflectionContract h) :=
  Adapters.provide _ _ (normalizationReflected h)

#print axioms liftProvides
#print axioms reflectionProvides
end OrdinalAnalysisAdapters.GuardedStockTransport
