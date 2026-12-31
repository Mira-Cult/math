import L2Logic.ACA0Certificate
import OrdinalAnalysis.Adapters

/-! Exact ACA0 source-proof checker, independently represented source
derivability, and soundness in coded standard-number omega-models.
No ordinal calibration or literal arithmetic-code realization is
claimed by these source contracts. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersACA0436.Certificates
open OrdinalAnalysis OrdinalAnalysis.Adapters
open L2Logic L2Logic.L2 L2Logic.ACA0 L2Logic.CodedOmega

def noExtra (_ : L2.Form) : Prop := False
def noExtraCheck (_ : L2.Form) : Bool := false
theorem noExtraExact (p : L2.Form) : noExtraCheck p=true ↔ noExtra p := by
  simp [noExtraCheck,noExtra]

def calculus : Calculus where
  name := "Classical Hilbert ACA0"
  Formula := L2.Form
  Judgment := L2.Form
  Proof := Certificate
  closed := id
  checks := Certificate.check noExtraCheck
  accepts := Certificate.Accepts noExtra

def presentation : JudgmentPresentation where
  name := calculus.name
  Formula := L2.Form
  Judgment := L2.Form
  closed := id
  derives := Derives noExtra

theorem checkerAccepts : Capability.Derivation.CheckerAccepts calculus :=
  fun c p h => (Certificate.checkExact noExtraExact c p).mp h

theorem checkerRecognizes : Capability.Derivation.CheckerRecognizes calculus :=
  fun c p h => (Certificate.checkExact noExtraExact c p).mpr h

theorem checkerExact : Capability.Derivation.CheckerExact calculus :=
  ⟨checkerAccepts,checkerRecognizes⟩

theorem derivationSound : Capability.Derivation.DerivationSound calculus (Derives noExtra) :=
  fun _ _ h=>Certificate.acceptsSound noExtraExact h

theorem materializationSound : Capability.Derivation.MaterializationSound calculus (Derives noExtra) :=
  derivationSound

theorem hostCompleteness : Capability.Derivation.HostCompleteness calculus (Derives noExtra) :=
  fun _ h=>Certificate.acceptsComplete noExtraExact h

theorem materializationComplete : Capability.Derivation.MaterializationComplete calculus (Derives noExtra) :=
  hostCompleteness

theorem checkerHostSound : Capability.Derivation.CheckerHostSound calculus (Derives noExtra) :=
  Capability.Derivation.checkerSound_of_exact checkerAccepts derivationSound

theorem literalProofExists (p : L2.Form) (h : Derives noExtra p) :
    Capability.Derivation.LiteralProofExists calculus p :=
  Capability.Derivation.host_exists_literalProof checkerRecognizes hostCompleteness p h

noncomputable def hostReification : Capability.Derivation.HostReification calculus (Derives noExtra) :=
  Capability.Derivation.HostReification.ofCompleteness hostCompleteness

structure CodedModelValuation where
  roster : Real
  truth : Real
  compositional : Compositional roster truth
  comprehension : ModelArithmeticComprehension truth
  nums : Assignment
  sets : Assignment

def semantics : CalculusSemantics calculus where
  Model := CodedModelValuation
  formula m p := Sat m.truth m.nums m.sets p
  judgment m p := Sat m.truth m.nums m.sets p

theorem formulaMeaning : Capability.Derivation.ClosedFormulaMeaning calculus semantics (fun _=>True) :=
  fun _ _ _=>Iff.rfl

theorem implicitObjectSoundness :
    Capability.Derivation.ImplicitObjectSoundness presentation
      (fun p => ∀ m : CodedModelValuation, Sat m.truth m.nums m.sets p) := by
  intro p h m
  exact codedSound m.compositional m.comprehension (fun _ he=>False.elim he) h m.nums m.sets

theorem semanticSoundness :
    Capability.Derivation.SemanticSoundness calculus semantics (fun _=>True) :=
  fun _ p h m _=>implicitObjectSoundness p (derivationSound _ _ h) m

theorem fixedModelSoundness (m : CodedModelValuation) :
    Capability.Derivation.FixedModelSoundness calculus semantics m :=
  fun _ p h=>implicitObjectSoundness p (derivationSound _ _ h) m

def profile : Profile ⟨"ACA0","Arithmetic-comprehension Hilbert certificate calculus",none⟩ Calculus :=
  ⟨calculus⟩

instance providesExact : Provides profile Capability.Derivation.CheckerExact :=
  provide _ _ checkerExact

def hostProfile : Profile ⟨"ACA0","Hilbert derivation materialization",none⟩ Unit := ⟨()⟩
abbrev HostDictionary (_ : Unit) := Capability.Derivation.HostReification calculus (Derives noExtra)
noncomputable instance providesHost : Provides hostProfile HostDictionary :=
  provide _ _ hostReification

example : Provides profile Capability.Derivation.CheckerExact := inferInstance
noncomputable example : Provides hostProfile HostDictionary := inferInstance

example : Certificate.check noExtraCheck (.ax (.eqRefl .zero)) (.eq .zero .zero)=true := by decide
example : Certificate.check noExtraCheck (.ax (.eqRefl .zero)) L2.Form.bot=false := by decide

#print axioms checkerExact
#print axioms materializationSound
#print axioms materializationComplete
#print axioms checkerHostSound
#print axioms literalProofExists
#print axioms hostReification
#print axioms semanticSoundness
#print axioms fixedModelSoundness
#print axioms providesExact
#print axioms providesHost
end OrdinalAnalysisAdaptersACA0436.Certificates
