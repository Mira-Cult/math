import OrdinalAnalysisAdaptersACA0436.Certificates
import L2Logic.ACA0CertificateCode

/-! Actual numerical proof and formula codecs. These are executable
Lean functions with exact canonical roundtrip. No primitive-recursive
numerical ABI realization is asserted. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersACA0436.Certificates
open OrdinalAnalysis OrdinalAnalysis.Adapters
open L2Logic L2Logic.ACA0 L2Logic.CodedOmega

def proofCodec : Capability.Realization.ProofCodec calculus where
  encode := Certificate.encode
  decode := Certificate.decode
  decodeEncode := Certificate.decode_encode
  canonical := fun _ _ h=>Certificate.encode_of_decode h

def formulaCodec : Capability.Realization.FormulaCodec calculus where
  encode := encodeFormula
  decode := decodeFormula
  decodeEncode := decodeFormula_encode
  canonical := fun _ _ h=>encodeFormula_of_decode h

def judgmentCodec : Capability.Realization.JudgmentCodec calculus := formulaCodec

def rawCheck (p j : Nat) : Bool :=
  match proofCodec.decode p,judgmentCodec.decode j with
  | some c,some f => calculus.checks c f
  | _,_ => false

theorem rawCheckExact (p j : Nat) :
    rawCheck p j=true ↔ calculus.RawAccepted proofCodec judgmentCodec p j := by
  unfold rawCheck Calculus.RawAccepted
  cases hp : proofCodec.decode p <;> cases hj : judgmentCodec.decode j <;> simp [hp,hj] at *
  rename_i c f
  exact ⟨checkerAccepts c f,checkerRecognizes c f⟩

example (c : Certificate) : proofCodec.decode (proofCodec.encode c)=some c :=
  proofCodec.decodeEncode c

#print axioms proofCodec
#print axioms formulaCodec
#print axioms rawCheckExact
end OrdinalAnalysisAdaptersACA0436.Certificates
