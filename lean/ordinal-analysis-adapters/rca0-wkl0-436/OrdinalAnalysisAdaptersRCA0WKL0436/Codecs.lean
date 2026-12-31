import OrdinalAnalysisAdaptersRCA0WKL0436.Certificates
import L2Logic.ACA0CertificateCode

/-! The restriction changes the admission test, not the proof or
formula datatype. Reuse their existing executable canonical codecs.
No primitive-recursive realization of the restricted checker is claimed. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersRCA0WKL0436.Certificates
open OrdinalAnalysis OrdinalAnalysis.Adapters
open L2Logic
open L2Logic.ACA0 (Certificate)
open L2Logic.CodedOmega

def proofCodec (wkl : Bool) : Capability.Realization.ProofCodec (calculus wkl) where
  encode := Certificate.encode
  decode := Certificate.decode
  decodeEncode := Certificate.decode_encode
  canonical := fun _ _ h=>Certificate.encode_of_decode h

def formulaCodec (wkl : Bool) : Capability.Realization.FormulaCodec (calculus wkl) where
  encode := encodeFormula
  decode := decodeFormula
  decodeEncode := decodeFormula_encode
  canonical := fun _ _ h=>encodeFormula_of_decode h

def judgmentCodec (wkl : Bool) : Capability.Realization.JudgmentCodec (calculus wkl) := formulaCodec wkl

def rawCheck (wkl : Bool) (p j : Nat) : Bool :=
  match (proofCodec wkl).decode p,(judgmentCodec wkl).decode j with
  | some c,some f => (calculus wkl).checks c f
  | _,_ => false

theorem rawCheckExact (wkl : Bool) (p j : Nat) :
    rawCheck wkl p j=true ↔ (calculus wkl).RawAccepted (proofCodec wkl) (judgmentCodec wkl) p j := by
  unfold rawCheck Calculus.RawAccepted
  cases hp : (proofCodec wkl).decode p <;> cases hj : (judgmentCodec wkl).decode j <;> simp [hp,hj] at *
  rename_i c f
  exact ⟨checkerAccepts wkl c f,checkerRecognizes wkl c f⟩

#print axioms proofCodec
#print axioms formulaCodec
#print axioms rawCheckExact
end OrdinalAnalysisAdaptersRCA0WKL0436.Certificates
