import L2Logic.ACA0CertificateCode
import OrdinalAnalysis.Adapters

/-! Common adapter for an independently specified axiom extension of
the arithmetical-induction Hilbert calculus. Certificates, numerical
codecs, structural proof admission and model soundness are inherited
from the single L2 source implementation. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersAnalytical436
open OrdinalAnalysis OrdinalAnalysis.Adapters
open L2Logic L2Logic.L2 L2Logic.CodedOmega L2Logic.ACA0

structure Spec where
  name : String
  extra : Form→Prop
  test : Form→Bool
  exactTest : ∀ p, test p=true ↔ extra p
  model : Real→Real→Prop
  arithmetic : ∀ R S, model R S→ModelArithmeticComprehension S
  extraSound : ∀ R S, Compositional R S→model R S→∀ p, extra p→∀ a b, Sat S a b p

def calculus (T : Spec) : Calculus where
  name := "Classical Hilbert " ++ T.name
  Formula := Form
  Judgment := Form
  Proof := Certificate
  closed := id
  checks := Certificate.check T.test
  accepts := Certificate.Accepts T.extra

def presentation (T : Spec) : JudgmentPresentation where
  name := (calculus T).name
  Formula := Form
  Judgment := Form
  closed := id
  derives := Derives T.extra

theorem checkerAccepts (T : Spec) : Capability.Derivation.CheckerAccepts (calculus T) :=
  fun c p h=> (Certificate.checkExact T.exactTest c p).mp h

theorem checkerRecognizes (T : Spec) : Capability.Derivation.CheckerRecognizes (calculus T) :=
  fun c p h=> (Certificate.checkExact T.exactTest c p).mpr h

theorem checkerExact (T : Spec) : Capability.Derivation.CheckerExact (calculus T) :=
  ⟨checkerAccepts T,checkerRecognizes T⟩

theorem derivationSound (T : Spec) :
    Capability.Derivation.DerivationSound (calculus T) (Derives T.extra) :=
  fun _ _ h=>Certificate.acceptsSound T.exactTest h

theorem materializationSound (T : Spec) :
    Capability.Derivation.MaterializationSound (calculus T) (Derives T.extra) :=
  derivationSound T

theorem hostCompleteness (T : Spec) :
    Capability.Derivation.HostCompleteness (calculus T) (Derives T.extra) :=
  fun _ h=>Certificate.acceptsComplete T.exactTest h

theorem materializationComplete (T : Spec) :
    Capability.Derivation.MaterializationComplete (calculus T) (Derives T.extra) :=
  hostCompleteness T

theorem checkerHostSound (T : Spec) :
    Capability.Derivation.CheckerHostSound (calculus T) (Derives T.extra) :=
  Capability.Derivation.checkerSound_of_exact (checkerAccepts T) (derivationSound T)

theorem literalProofExists (T : Spec) (p : Form) (h : Derives T.extra p) :
    Capability.Derivation.LiteralProofExists (calculus T) p :=
  Capability.Derivation.host_exists_literalProof (checkerRecognizes T) (hostCompleteness T) p h

noncomputable def hostReification (T : Spec) :
    Capability.Derivation.HostReification (calculus T) (Derives T.extra) :=
  Capability.Derivation.HostReification.ofCompleteness (hostCompleteness T)

structure CodedModelValuation (T : Spec) where
  roster : Real
  truth : Real
  compositional : Compositional roster truth
  model : T.model roster truth
  nums : Assignment
  sets : Assignment

def semantics (T : Spec) : CalculusSemantics (calculus T) where
  Model := CodedModelValuation T
  formula m p := Sat m.truth m.nums m.sets p
  judgment m p := Sat m.truth m.nums m.sets p

theorem formulaMeaning (T : Spec) :
    Capability.Derivation.ClosedFormulaMeaning (calculus T) (semantics T) (fun _=>True) :=
  fun _ _ _=>Iff.rfl

theorem implicitObjectSoundness (T : Spec) :
    Capability.Derivation.ImplicitObjectSoundness (presentation T)
      (fun p=>∀ m : CodedModelValuation T, Sat m.truth m.nums m.sets p) := by
  intro p h m
  exact codedSound m.compositional (T.arithmetic _ _ m.model)
    (T.extraSound _ _ m.compositional m.model) h m.nums m.sets

theorem semanticSoundness (T : Spec) :
    Capability.Derivation.SemanticSoundness (calculus T) (semantics T) (fun _=>True) :=
  fun _ p h m _=>implicitObjectSoundness T p (derivationSound T _ _ h) m

theorem fixedModelSoundness (T : Spec) (m : CodedModelValuation T) :
    Capability.Derivation.FixedModelSoundness (calculus T) (semantics T) m :=
  fun _ p h=>implicitObjectSoundness T p (derivationSound T _ _ h) m

def profile (T : Spec) : Profile ⟨T.name,"Hilbert certificate extension",none⟩ Calculus :=
  ⟨calculus T⟩

instance providesExact (T : Spec) : Provides (profile T) Capability.Derivation.CheckerExact :=
  provide _ _ (checkerExact T)

def hostProfile (T : Spec) : Profile ⟨T.name,"Hilbert derivation materialization",none⟩ Spec :=
  ⟨T⟩

abbrev HostDictionary (T : Spec) := Capability.Derivation.HostReification (calculus T) (Derives T.extra)

noncomputable instance providesHost (T : Spec) : Provides (hostProfile T) HostDictionary :=
  provide _ _ (hostReification T)

def proofCodec (T : Spec) : Capability.Realization.ProofCodec (calculus T) where
  encode := Certificate.encode
  decode := Certificate.decode
  decodeEncode := Certificate.decode_encode
  canonical := fun _ _ h=>Certificate.encode_of_decode h

def formulaCodec (T : Spec) : Capability.Realization.FormulaCodec (calculus T) where
  encode := encodeFormula
  decode := decodeFormula
  decodeEncode := decodeFormula_encode
  canonical := fun _ _ h=>encodeFormula_of_decode h

def judgmentCodec (T : Spec) : Capability.Realization.JudgmentCodec (calculus T) := formulaCodec T

def rawCheck (T : Spec) (p j : Nat) : Bool :=
  match (proofCodec T).decode p,(judgmentCodec T).decode j with
  | some c,some f => (calculus T).checks c f
  | _,_ => false

theorem rawCheckExact (T : Spec) (p j : Nat) :
    rawCheck T p j=true ↔ (calculus T).RawAccepted (proofCodec T) (judgmentCodec T) p j := by
  unfold rawCheck Calculus.RawAccepted
  cases hp : (proofCodec T).decode p <;> cases hj : (judgmentCodec T).decode j <;> simp [hp,hj] at *
  rename_i c f
  exact ⟨checkerAccepts T c f,checkerRecognizes T c f⟩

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
#print axioms proofCodec
#print axioms formulaCodec
#print axioms rawCheckExact
end OrdinalAnalysisAdaptersAnalytical436
