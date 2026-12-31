import PALogic.ProofCertificate
import PALogic.Soundness
import OrdinalAnalysis.Adapters

/-! An actual independently checked finite PA proof presentation. The
underlying object judgment is the existing Hilbert PA `Derives`.
The Boolean checker accepts literal certificate trees, not proof
existence or standard truth. Here semantic soundness concerns all
valuations of the standard arithmetic model, not arbitrary PA models. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersPA436.Certificates
open OrdinalAnalysis OrdinalAnalysis.Adapters
open PALogic.Spec.PA

def calculus : Calculus where
  name := "Classical Hilbert PA"
  Formula := Form
  Judgment := Form
  Proof := Certificate
  closed := id
  checks := Certificate.check
  accepts := Certificate.Accepts

def presentation : JudgmentPresentation where
  name := calculus.name
  Formula := Form
  Judgment := Form
  closed := id
  derives := Derives

theorem checkerAccepts : Capability.Derivation.CheckerAccepts calculus :=
  fun c p h => (Certificate.check_exact c p).mp h

theorem checkerRecognizes : Capability.Derivation.CheckerRecognizes calculus :=
  fun c p h => (Certificate.check_exact c p).mpr h

theorem checkerExact : Capability.Derivation.CheckerExact calculus :=
  ⟨checkerAccepts,checkerRecognizes⟩

theorem derivationSound : Capability.Derivation.DerivationSound calculus Derives :=
  fun _ _ h => Certificate.accepts_sound h

theorem materializationSound : Capability.Derivation.MaterializationSound calculus Derives :=
  derivationSound

theorem hostCompleteness : Capability.Derivation.HostCompleteness calculus Derives :=
  fun _ h => Certificate.complete h

theorem materializationComplete : Capability.Derivation.MaterializationComplete calculus Derives :=
  hostCompleteness

theorem checkerHostSound : Capability.Derivation.CheckerHostSound calculus Derives :=
  Capability.Derivation.checkerSound_of_exact checkerAccepts derivationSound

theorem literalProofExists (p : Form) (h : Derives p) :
    Capability.Derivation.LiteralProofExists calculus p :=
  Capability.Derivation.host_exists_literalProof checkerRecognizes hostCompleteness p h

noncomputable def hostReification : Capability.Derivation.HostReification calculus Derives :=
  Capability.Derivation.HostReification.ofCompleteness hostCompleteness

theorem implicitObjectSoundness :
    Capability.Derivation.ImplicitObjectSoundness presentation SentenceTrue :=
  fun _ h => PALogic.pa_sound h

def semantics : CalculusSemantics calculus where
  Model := Env
  formula env p := p.holds env
  judgment env p := p.holds env

theorem closedFormulaMeaning :
    Capability.Derivation.ClosedFormulaMeaning calculus semantics (fun _ => True) :=
  fun _ _ _ => Iff.rfl

theorem semanticSoundness :
    Capability.Derivation.SemanticSoundness calculus semantics (fun _ => True) :=
  fun _ _ h env _ => PALogic.pa_sound (derivationSound _ _ h) env

theorem fixedModelSoundness (env : Env) :
    Capability.Derivation.FixedModelSoundness calculus semantics env :=
  fun _ _ h => PALogic.pa_sound (derivationSound _ _ h) env

def profile : Profile ⟨"PA", "Classical Hilbert certificate calculus", none⟩ Calculus := ⟨calculus⟩

instance providesExact : Provides profile Capability.Derivation.CheckerExact :=
  provide _ _ checkerExact


-- The selected profile fixes the literal presentation; the dictionary
-- does not need a type equality test, or a global typeclass over PA.
def hostProfile : Profile ⟨"PA", "Hilbert derivation materialization", none⟩ Unit := ⟨()⟩
abbrev HostDictionary (_ : Unit) := Capability.Derivation.HostReification calculus Derives
noncomputable instance providesHost : Provides hostProfile HostDictionary :=
  provide _ _ hostReification

example : Provides profile Capability.Derivation.CheckerExact := inferInstance
noncomputable example : Provides hostProfile HostDictionary := inferInstance

-- Both examples use the actual executable checker, not proof search.
example : Certificate.check (.eqRefl .zero) (.eq .zero .zero) = true := by decide
example : Certificate.check (.eqRefl .zero) Form.bot = false := by decide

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
end OrdinalAnalysisAdaptersPA436.Certificates
