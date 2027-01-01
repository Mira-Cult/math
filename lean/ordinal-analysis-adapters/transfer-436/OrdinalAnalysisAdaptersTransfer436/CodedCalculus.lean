import OrdinalAnalysisAdaptersTransfer436.HilbertWitnesses
import OrdinalAnalysis.CodedCertificates

/-! Search terms · PA certificate serialization | typed and raw syntax |
reflection of derivability | preservation under coding

Each route stays within the same theory. Its serialized target uses the
published two-input checker with the original theory-specific side tests.
Conservation concerns the change of representation only. -/
set_option autoImplicit false
namespace ArithmeticWitnesses.Encoding
open OrdinalAnalysis Capability.Derivation OrdinalAnalysisAdaptersAnalytical436

inductive System
  | pa | rca | wkl | aca | atr0 | pi11ca

namespace System

def typed : System → Calculus
  | .pa => OrdinalAnalysisAdaptersPA436.Certificates.calculus
  | .rca => OrdinalAnalysisAdaptersRCA0WKL0436.Certificates.calculus false
  | .wkl => OrdinalAnalysisAdaptersRCA0WKL0436.Certificates.calculus true
  | .aca => OrdinalAnalysisAdaptersACA0436.Certificates.calculus
  | .atr0 => calculus atr
  | .pi11ca => calculus pi11

def codec : (s : System) → RawCertificates s.typed
  | .pa => FirstOrder.raw
  | .rca => Restricted.raw false
  | .wkl => Restricted.raw true
  | .aca => Comprehension.raw
  | .atr0 => Analytical.raw atr
  | .pi11ca => Analytical.raw pi11

def formulas : (s : System) → Capability.Realization.FormulaCodec s.typed
  | .pa => OrdinalAnalysisAdaptersPA436.Certificates.formulaCodec
  | .rca => OrdinalAnalysisAdaptersRCA0WKL0436.Certificates.formulaCodec false
  | .wkl => OrdinalAnalysisAdaptersRCA0WKL0436.Certificates.formulaCodec true
  | .aca => OrdinalAnalysisAdaptersACA0436.Certificates.formulaCodec
  | .atr0 => formulaCodec atr
  | .pi11ca => formulaCodec pi11

variable (s : System)

theorem closed : ClosedTranslation s.typed s.codec.coded
    s.formulas.encode s.codec.judgment.encode := by
  cases s <;> exact fun _ => rfl

def translation : SyntacticProofTranslation s.typed s.codec.coded s.codec.judgment.encode :=
  s.codec.encodeProof

theorem preserves : SyntacticPreservation s.typed s.codec.coded s.codec.judgment.encode :=
  s.translation.preservation

theorem reflects : SyntacticReflection s.typed s.codec.coded s.codec.judgment.encode :=
  s.codec.reflectProof

theorem conservation (fragment : s.typed.Judgment → Prop) :
    FragmentConservation s.typed s.codec.coded s.codec.judgment.encode fragment :=
  fun j _ => s.reflects j

def transform (j : s.typed.Judgment) :
    Capability.Derivation.ProofTransformation s.typed.Proof Nat
      (fun p => s.typed.accepts p j) (fun n => s.codec.coded.accepts n (s.codec.judgment.encode j)) :=
  s.translation.transformation j

theorem existence :
    Capability.Derivation.ProofExistence (s.typed.Proof × s.typed.Judgment) Nat
      (fun x => s.typed.accepts x.1 x.2)
      (fun x n => s.codec.coded.accepts n (s.codec.judgment.encode x.2)) :=
  s.translation.proofExists

theorem domain : Capability.Reduction.CompilerExactDomain
    (fun n : Nat × Nat => s.codec.coded.accepts n.1 n.2) s.codec.decodeProof.compile :=
  s.codec.decodeProof.exact

theorem output : Capability.Reduction.CompilerOutputSound
    (fun (n : Nat × Nat) (z : s.typed.Proof × s.typed.Judgment) =>
      s.codec.proof.encode z.1 = n.1 ∧ s.codec.judgment.encode z.2 = n.2 ∧ s.typed.accepts z.1 z.2)
    s.codec.decodeProof.compile := s.codec.decodeProof.sound

end System

namespace Roster
open OrdinalAnalysisAdaptersRCA0WKL0436.Certificates
open L2Logic.CodedOmega

/-- Evaluate the literal formula code in the given coded ω-model.
Malformed numbers fail at decoding. -/
def decoded (w : Bool) : CalculusSemantics (Restricted.raw w).coded where
  Model := CodedModelValuation w
  formula m n := ∃ f, (formulaCodec w).decode n = some f ∧ Sat m.truth m.nums m.sets f
  judgment m n := ∃ f, (judgmentCodec w).decode n = some f ∧ Sat m.truth m.nums m.sets f

theorem encoded (w : Bool) (m : CodedModelValuation w) (f : (calculus w).Formula) :
    (decoded w).formula m ((formulaCodec w).encode f) ↔ (semantics w).formula m f := by
  simp [decoded, (formulaCodec w).decodeEncode, OrdinalAnalysisAdaptersRCA0WKL0436.Certificates.semantics]
  exact ⟨fun ⟨_,e,h⟩ => e.symm ▸ h, fun h => ⟨f,rfl,h⟩⟩

theorem formulaForward (w : Bool) :
    FormulaSemanticPreservation (semantics w) (decoded w) id (formulaCodec w).encode :=
  fun m f => (encoded w m f).mpr

theorem formulaBackward (w : Bool) :
    FormulaSemanticReflection (semantics w) (decoded w) id (formulaCodec w).encode :=
  fun m f => (encoded w m f).mp

theorem judgmentForward (w : Bool) :
    JudgmentSemanticPreservation (semantics w) (decoded w) id (judgmentCodec w).encode :=
  formulaForward w

theorem judgmentBackward (w : Bool) :
    JudgmentSemanticReflection (semantics w) (decoded w) id (judgmentCodec w).encode :=
  formulaBackward w

end Roster

open PALogic.Spec.PA
/-- Uniform on all terms. Includes open variables and compound terms. -/
def paReflexivity : UniformProofFamily FirstOrder.raw.coded.accepts
    (fun t : Term => FirstOrder.raw.judgment.encode (.eq t t)) where
  produce t := FirstOrder.raw.proof.encode (.eqRefl t)
  accepted t := FirstOrder.raw.encodeProof.sound (.eqRefl t) (.eq t t) ⟨trivial, rfl⟩

end ArithmeticWitnesses.Encoding
