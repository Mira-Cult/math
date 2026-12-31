import L2Logic.CodedRCA0
import OrdinalAnalysis.Adapters

/-! Two actual source calculi, with shared finite proof-tree certificates,
rather than a notation-only benchmark. The model interpretation refers
to coded standard-number rosters, not arbitrary nonstandard models. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersRCA0WKL0436.Certificates
open OrdinalAnalysis OrdinalAnalysis.Adapters
open L2Logic L2Logic.L2 L2Logic.RCA0 L2Logic.CodedOmega
open L2Logic.ACA0 (Certificate)

def theoryName (wkl : Bool) : String := if wkl then "WKL0" else "RCA0"

def calculus (wkl : Bool) : Calculus where
  name := "Classical Hilbert " ++ theoryName wkl
  Formula := Form
  Judgment := Form
  Proof := Certificate
  closed := id
  checks := check wkl
  accepts := Accepts wkl

def presentation (wkl : Bool) : JudgmentPresentation where
  name := (calculus wkl).name
  Formula := Form
  Judgment := Form
  closed := id
  derives := Derives wkl

theorem checkerAccepts (wkl : Bool) : Capability.Derivation.CheckerAccepts (calculus wkl) :=
  fun c p h => (checkExact wkl c p).mp h

theorem checkerRecognizes (wkl : Bool) : Capability.Derivation.CheckerRecognizes (calculus wkl) :=
  fun c p h => (checkExact wkl c p).mpr h

theorem checkerExact (wkl : Bool) : Capability.Derivation.CheckerExact (calculus wkl) :=
  ⟨checkerAccepts wkl,checkerRecognizes wkl⟩

theorem derivationSound (wkl : Bool) :
    Capability.Derivation.DerivationSound (calculus wkl) (Derives wkl) :=
  fun _ _ h=>acceptsSound h

theorem materializationSound (wkl : Bool) :
    Capability.Derivation.MaterializationSound (calculus wkl) (Derives wkl) :=
  derivationSound wkl

theorem hostCompleteness (wkl : Bool) :
    Capability.Derivation.HostCompleteness (calculus wkl) (Derives wkl) :=
  fun _ h=>acceptsComplete h

theorem materializationComplete (wkl : Bool) :
    Capability.Derivation.MaterializationComplete (calculus wkl) (Derives wkl) :=
  hostCompleteness wkl

theorem checkerHostSound (wkl : Bool) :
    Capability.Derivation.CheckerHostSound (calculus wkl) (Derives wkl) :=
  Capability.Derivation.checkerSound_of_exact (checkerAccepts wkl) (derivationSound wkl)

theorem literalProofExists (wkl : Bool) (p : Form) (h : Derives wkl p) :
    Capability.Derivation.LiteralProofExists (calculus wkl) p :=
  Capability.Derivation.host_exists_literalProof (checkerRecognizes wkl) (hostCompleteness wkl) p h

noncomputable def hostReification (wkl : Bool) :
    Capability.Derivation.HostReification (calculus wkl) (Derives wkl) :=
  Capability.Derivation.HostReification.ofCompleteness (hostCompleteness wkl)

structure CodedModelValuation (wkl : Bool) where
  roster : Real
  truth : Real
  compositional : Compositional roster truth
  model : RCA0.Model wkl roster
  nums : Assignment
  sets : Assignment

def semantics (wkl : Bool) : CalculusSemantics (calculus wkl) where
  Model := CodedModelValuation wkl
  formula m p := Sat m.truth m.nums m.sets p
  judgment m p := Sat m.truth m.nums m.sets p

theorem formulaMeaning (wkl : Bool) :
    Capability.Derivation.ClosedFormulaMeaning (calculus wkl) (semantics wkl) (fun _=>True) :=
  fun _ _ _=>Iff.rfl

theorem implicitObjectSoundness (wkl : Bool) :
    Capability.Derivation.ImplicitObjectSoundness (presentation wkl)
      (fun p => ∀ m : CodedModelValuation wkl, Sat m.truth m.nums m.sets p) := by
  intro p h m
  exact codedSound m.compositional m.model h m.nums m.sets

theorem semanticSoundness (wkl : Bool) :
    Capability.Derivation.SemanticSoundness (calculus wkl) (semantics wkl) (fun _=>True) :=
  fun _ p h m _=>implicitObjectSoundness wkl p (derivationSound wkl _ _ h) m

theorem fixedModelSoundness (wkl : Bool) (m : CodedModelValuation wkl) :
    Capability.Derivation.FixedModelSoundness (calculus wkl) (semantics wkl) m :=
  fun _ p h=>implicitObjectSoundness wkl p (derivationSound wkl _ _ h) m

def profile (wkl : Bool) : Profile ⟨theoryName wkl,"Restricted Hilbert certificate calculus",none⟩ Calculus :=
  ⟨calculus wkl⟩

instance providesExact (wkl : Bool) : Provides (profile wkl) Capability.Derivation.CheckerExact :=
  provide _ _ (checkerExact wkl)

def hostProfile (wkl : Bool) : Profile ⟨theoryName wkl,"Restricted Hilbert derivation materialization",none⟩ Bool :=
  ⟨wkl⟩

abbrev HostDictionary (wkl : Bool) := Capability.Derivation.HostReification (calculus wkl) (Derives wkl)

noncomputable instance providesHost (wkl : Bool) : Provides (hostProfile wkl) HostDictionary :=
  provide _ _ (hostReification wkl)

example : check false (.ax (.eqRefl .zero)) (.eq .zero .zero)=true := by decide
example : check false (.extra WKL0.sentence) WKL0.sentence=false := by decide
example : check true (.extra WKL0.sentence) WKL0.sentence=true := by decide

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
end OrdinalAnalysisAdaptersRCA0WKL0436.Certificates
