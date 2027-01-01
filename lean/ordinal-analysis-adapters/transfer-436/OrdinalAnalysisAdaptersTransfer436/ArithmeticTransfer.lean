import L2Logic.ArithmeticCertificates
import OrdinalAnalysis.CertificateCompilation
import OrdinalAnalysisAdaptersPA436.Certificates
import OrdinalAnalysisAdaptersACA0436.Certificates

/-! Search terms · PA inclusion into ACA₀ | proof data | positive arithmetic reflection

A static proof compiler between the two published certificate calculi.
The reverse direction concerns closed well-scoped positive formulas and
gives existence only. No cofinality or numerical index is involved. -/
set_option autoImplicit false
namespace OrdinalAnalysis.ArithmeticTransfer
open PALogic.Spec L2Logic L2Logic.L2 Adapters
open Capability.Derivation
open OrdinalAnalysisAdaptersACA0436.Certificates (noExtra)

abbrev pa := OrdinalAnalysisAdaptersPA436.Certificates.calculus
abbrev aca := OrdinalAnalysisAdaptersACA0436.Certificates.calculus

theorem closed : ClosedTranslation pa aca ofPA ofPA := fun _ => rfl

def translation : SyntacticProofTranslation pa aca ofPA :=
  ⟨fun c _ => ACA0.Certificate.ofPACert c,
   fun c p => (ACA0.Certificate.accepts_ofPACert noExtra c p).mpr⟩

def profile : Profile ⟨"PA", "Hilbert certificate into ACA0", none⟩ TranslationTarget :=
  ⟨⟨pa, aca, ofPA⟩⟩

instance providesTranslation : Provides profile TranslationDictionary :=
  provide _ _ translation

theorem preserved : SyntacticPreservation pa aca ofPA := translation.preservation

def transformation (p : PA.Form) :
    Capability.Derivation.ProofTransformation pa.Proof aca.Proof
      (fun c => pa.accepts c p) (fun d => aca.accepts d (ofPA p)) :=
  translation.transformation p

abbrev compiler :=
  translation.checkedCompiler OrdinalAnalysisAdaptersPA436.Certificates.checkerExact

theorem domain : Capability.Reduction.CompilerExactDomain
    (fun x : PA.Certificate × PA.Form => pa.accepts x.1 x.2) compiler.compile :=
  compiler.exact

theorem output : Capability.Reduction.CompilerOutputSound
    (fun (x : PA.Certificate × PA.Form) d => aca.accepts d (ofPA x.2)) compiler.compile :=
  compiler.sound

/-- Arbitrary number and set valuations in the full standard model.
This differs from the separate coded ω-model adapter. -/
def full : CalculusSemantics aca where
  Model := PA.Env × SetEnv
  formula m p := p.holds m.1 m.2
  judgment m p := p.holds m.1 m.2

theorem fullSound : SemanticSoundness aca full (fun _ => True) :=
  fun c p h m _ => (OrdinalAnalysisAdaptersACA0436.Certificates.derivationSound c p h).fullSound
    (fun _ he => False.elim he) m.1 m.2

abbrev standard := OrdinalAnalysisAdaptersPA436.Certificates.semantics

variable (b : SetEnv)

theorem judgmentPreserved : JudgmentSemanticPreservation standard full (fun a => (a,b)) ofPA :=
  fun a p => (ofPA_holds_iff p a b).mpr

theorem judgmentReflected : JudgmentSemanticReflection standard full (fun a => (a,b)) ofPA :=
  fun a p => (ofPA_holds_iff p a b).mp

theorem formulaPreserved : FormulaSemanticPreservation standard full (fun a => (a,b)) ofPA :=
  judgmentPreserved b

theorem formulaReflected : FormulaSemanticReflection standard full (fun a => (a,b)) ofPA :=
  judgmentReflected b

theorem conservation : FragmentConservation pa aca ofPA ACA0.closedPositive := by
  intro p hp h
  obtain ⟨c,hc⟩ := h
  have d := OrdinalAnalysisAdaptersACA0436.Certificates.derivationSound c (ofPA p) hc
  exact OrdinalAnalysisAdaptersPA436.Certificates.hostCompleteness _
    (d.positiveConservation (fun _ he => False.elim he) hp)

/-- Concrete families for the published primitive-recursive graph formulas,
with all input numerals and the correct output numeral. -/
def numeralGraph {n : Nat} (r : Aperture.Bridge.PR n) (xs : Fin n → Nat) : PA.Form :=
  PALogic.PRRepresentation.compile r (fun i => .num (xs i)) (.num (r.eval xs))

theorem paNumeral {n : Nat} (r : Aperture.Bridge.PR n) :
    Capability.Derivation.ProofFamily pa.accepts (numeralGraph r) :=
  ⟨fun xs => OrdinalAnalysisAdaptersPA436.Certificates.hostCompleteness _
    (PALogic.PRRepresentation.numeralDerives r xs)⟩

theorem acaNumeral {n : Nat} (r : Aperture.Bridge.PR n) :
    Capability.Derivation.ProofFamily aca.accepts (ofPA ∘ numeralGraph r) :=
  ⟨fun xs => preserved _ ((paNumeral r).existsProof xs)⟩

-- Both the data path through typeclass selection and rejection of
-- an instance with a free variable violating the vacuity guard.
example : translate profile (.eqRefl .zero) (.eq .zero .zero) =
    ACA0.Certificate.ax (.eqRefl .zero) := rfl

example : compiler.compile (.allVacuous 0 (.eq (.var 0) .zero),
    .imp (.eq (.var 0) .zero) (.all 0 (.eq (.var 0) .zero))) = none := by decide

end OrdinalAnalysis.ArithmeticTransfer
