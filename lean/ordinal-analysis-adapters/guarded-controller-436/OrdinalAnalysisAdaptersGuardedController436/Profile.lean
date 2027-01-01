import OrdinalAnalysisAdaptersGuardedController436.GuardedTerminal
import OrdinalAnalysis.Adapters

/-! Typed, opt-in dictionary instances for the actual ordinary controller.
The profile identifies a finite arithmetic grade and does not choose or
claim a weak-base numerical presentation. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.GuardedTerminal
open OrdinalAnalysis Operational Adapters
open QuietTerminal

def profileKey (k : Nat) : AdapterKey :=
  ⟨s!"Z_{k}", "guarded paid ordinary controller", none⟩

abbrev ControllerTarget (k : Nat) :=
  Target (signature (controller k)) × Machine (signature (controller k))

def profile {k : Nat} (h : 1 < k) : Profile (profileKey k) (ControllerTarget k) :=
  ⟨target h,machine k⟩

abbrev terminalContract {k : Nat} (T : ControllerTarget k) :=
  Capability.Reduction.TerminalNormalization T.1 T.2

abbrev compilationContract {k : Nat} (T : ControllerTarget k) :=
  CompilationSpec T.1 T.2

abbrev certificateContract {k : Nat} (T : ControllerTarget k) :=
  CertificateSpec T.1 T.2

abbrev correspondenceContract {k : Nat} (T : ControllerTarget k) :=
  CorrespondenceSpec T.1 T.2

scoped instance terminalProvides {k : Nat} (h : 1 < k) :
    Provides (profile h) terminalContract :=
  provide (profile h) terminalContract (actualTerminalNormalization h)

scoped instance compilationProvides {k : Nat} (h : 1 < k) :
    Provides (profile h) compilationContract :=
  provide (profile h) compilationContract (actualCompilation h)

scoped instance certificateProvides {k : Nat} (h : 1 < k) :
    Provides (profile h) certificateContract :=
  provide (profile h) certificateContract (actualCertificate h)

scoped instance correspondenceProvides {k : Nat} (h : 1 < k) :
    Provides (profile h) correspondenceContract :=
  provide (profile h) correspondenceContract (actualCorrespondence h)

#print axioms terminalProvides
#print axioms compilationProvides
#print axioms certificateProvides
#print axioms correspondenceProvides
end OrdinalAnalysisAdapters.GuardedTerminal
