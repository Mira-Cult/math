import OrdinalAnalysis.Scoped
import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalReaderProfiles
import OrdinalAnalysisAdaptersRCA0WKL0436.Certificates

/-! Exact scope registry for the complete ground proof compiler. The
family is all accepted certificates for literal PR well-ordering
comparisons, not every formula of the subsystem. Fresh and paid rank
measurements have separate fixed requests; no object weak-base claim
is installed. -/
set_option autoImplicit false
namespace Ground.Elementary.Functional.ReaderScopes
open OrdinalAnalysis OrdinalAnalysis.Scoped
open OrdinalAnalysisAdaptersRCA0WKL0436.Certificates (presentation theoryName)
open scoped Ordinal

def extract (wkl : Bool) : Extract := if wkl then actualWKLExtract else actualRCAExtract
theorem extractorSound (wkl : Bool) : Sound wkl (extract wkl) := by
  cases wkl
  · exact actualRCAExtract_sound
  · exact actualWKLExtract_sound
theorem extractorCovers (wkl : Bool) : Covers wkl (extract wkl) := by
  cases wkl
  · exact actualRCAExtract_covers
  · exact actualWKLExtract_covers

def key (wkl : Bool) : Adapters.AdapterKey :=
  ⟨theoryName wkl,"all literal PR well-ordering certificates: functional ground compiler",none⟩

def target (wkl : Bool) :
    Adapters.CompilationTarget Ground.Source.Input (fun _=>Ground.Source.Program) :=
  ReaderProfiles.sourceTarget wkl
structure CompilerSubject where
  compile : Ground.Source.Input→Option Ground.Source.Program
  valid : Ground.Source.Input→Ground.Source.Program→Prop

abbrev StaticScope := Scope CompilerSubject (Ground.Source.Input→Prop) Unmeasured

def scope (wkl : Bool) : StaticScope :=
  ⟨.component (presentation wkl),⟨compile wkl (extract wkl),Ground.Source.valid wkl⟩,
    Ground.Source.accepted wkl,.unmeasured,.host,none⟩

abbrev Exact (s : StaticScope) := Capability.Reduction.CompilerExactDomain s.admitted s.presentation.compile
abbrev OutputSound (s : StaticScope) := Capability.Reduction.CompilerOutputSound s.presentation.valid s.presentation.compile

instance exactDomain (wkl : Bool) : At (scope wkl) (key wkl) (Fixed (scope wkl) Exact) :=
  Scoped.install _ _ _ ((domain_iff wkl (extract wkl)).mpr (extractorCovers wkl))
instance soundOutput (wkl : Bool) : At (scope wkl) (key wkl) (Fixed (scope wkl) OutputSound) :=
  Scoped.install _ _ _ (output wkl (extract wkl) (extractorSound wkl))

theorem selectedDomain (wkl : Bool) :
    Capability.Reduction.CompilerExactDomain (Ground.Source.accepted wkl) (compile wkl (extract wkl)) :=
  Scoped.read (scope wkl) (key wkl) Exact
theorem selectedSound (wkl : Bool) :
    Capability.Reduction.CompilerOutputSound (Ground.Source.valid wkl) (compile wkl (extract wkl)) :=
  Scoped.read (scope wkl) (key wkl) OutputSound

noncomputable section
abbrev Family (wkl : Bool) := Installed wkl (extract wkl)

def freshKey (wkl : Bool) : Adapters.AdapterKey :=
  ⟨theoryName wkl,"all accepted original WO certificates, fresh successful-image rank",none⟩
def paidKey (wkl : Bool) : Adapters.AdapterKey :=
  ⟨theoryName wkl,"all accepted original WO certificates, paid successful-image rank",none⟩

def freshScope (wkl : Bool) :
    Scope CompilerSubject Type (Measurement (Family wkl) Ordinal.{0}) :=
  Scope.measured (.component (presentation wkl)) (scope wkl).presentation
    ⟨(·≤·),Installed.fresh,ω^ω⟩ .host none

def paidScope (wkl : Bool) (startup : Family wkl→Nat) :
    Scope CompilerSubject Type (Measurement (Family wkl) Ordinal.{0}) :=
  Scope.measured (.component (presentation wkl)) (scope wkl).presentation
    ⟨(·≤·),fun i=>Ground.Scheduled.Ranks.counted i.board (startup i),ω^ω⟩ .host none

instance freshCalibration (wkl : Bool) :
    At (freshScope wkl) (freshKey wkl) (Fixed (freshScope wkl) Supremum) :=
  Scoped.install _ _ _ (installedFreshCalibration (extractorSound wkl)
    (tupleCovered (extractorCovers wkl) (extractorSound wkl)))
instance freshUpper (wkl : Bool) :
    At (freshScope wkl) (freshKey wkl) (Fixed (freshScope wkl) Upper) :=
  Scoped.upper (freshScope wkl) (freshKey wkl) (show (ω^ω : Ordinal.{0})≤ω^ω from le_rfl)
instance freshLeast (wkl : Bool) :
    At (freshScope wkl) (freshKey wkl) (Fixed (freshScope wkl) Least) :=
  Scoped.least (freshScope wkl) (freshKey wkl)

instance paidCalibration (wkl : Bool) (startup : Family wkl→Nat) :
    At (paidScope wkl startup) (paidKey wkl) (Fixed (paidScope wkl startup) Supremum) :=
  Scoped.install _ _ _ (installedPaidCalibration (extractorSound wkl)
    (tupleCovered (extractorCovers wkl) (extractorSound wkl)) startup)
instance paidUpper (wkl : Bool) (startup : Family wkl→Nat) :
    At (paidScope wkl startup) (paidKey wkl) (Fixed (paidScope wkl startup) Upper) :=
  Scoped.upper (paidScope wkl startup) (paidKey wkl) (show (ω^ω : Ordinal.{0})≤ω^ω from le_rfl)
instance paidLeast (wkl : Bool) (startup : Family wkl→Nat) :
    At (paidScope wkl startup) (paidKey wkl) (Fixed (paidScope wkl startup) Least) :=
  Scoped.least (paidScope wkl startup) (paidKey wkl)

theorem selectedFresh (wkl : Bool) : Supremum (freshScope wkl) :=
  Scoped.read (freshScope wkl) (freshKey wkl) Supremum
theorem selectedFreshUpper (wkl : Bool) : Upper (freshScope wkl) :=
  Scoped.read (freshScope wkl) (freshKey wkl) Upper
theorem selectedFreshLeast (wkl : Bool) : Least (freshScope wkl) :=
  Scoped.read (freshScope wkl) (freshKey wkl) Least
theorem selectedPaid (wkl : Bool) (startup : Family wkl→Nat) : Supremum (paidScope wkl startup) :=
  Scoped.read (paidScope wkl startup) (paidKey wkl) Supremum
theorem selectedPaidUpper (wkl : Bool) (startup : Family wkl→Nat) : Upper (paidScope wkl startup) :=
  Scoped.read (paidScope wkl startup) (paidKey wkl) Upper
theorem selectedPaidLeast (wkl : Bool) (startup : Family wkl→Nat) : Least (paidScope wkl startup) :=
  Scoped.read (paidScope wkl startup) (paidKey wkl) Least

example : At (scope false) (key false) (Fixed (scope false) Exact) := inferInstance
example : At (scope true) (key true) (Fixed (scope true) OutputSound) := inferInstance
example : At (freshScope false) (freshKey false) (Fixed (freshScope false) Upper) := inferInstance
example (startup : Family true→Nat) :
    At (paidScope true startup) (paidKey true) (Fixed (paidScope true startup) Least) := inferInstance

#print axioms selectedDomain
#print axioms selectedSound
#print axioms selectedFresh
#print axioms selectedFreshUpper
#print axioms selectedFreshLeast
#print axioms selectedPaid
#print axioms selectedPaidUpper
#print axioms selectedPaidLeast
end
end Ground.Elementary.Functional.ReaderScopes
