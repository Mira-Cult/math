import PALogic.NumericCheck.PACertificateRaw
import OrdinalAnalysisAdaptersPA436.Codecs

set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Certificate.NumericalCheck
open NumericSyntax Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
attribute [local irreducible] checkedPR

/-- Exact agreement with the existing public PA numeric proof checker,
for every natural input including malformed/noncanonical codes. -/
theorem agreesRawCheck (p f : Nat) : test checkedPR p f=1 ↔ OrdinalAnalysisAdaptersPA436.Certificates.rawCheck p f=true := by
  rw [checkedExactRaw]
  change _ ↔ (match Certificate.decode p,decodeFormula f with
    | some c,some q => c.check q
    | _,_ => false)=true
  constructor
  · rintro ⟨c,q,rfl,rfl,h⟩
    rw [Certificate.decode_encode,decodeFormula_encode]
    exact (Certificate.check_exact _ _).mpr h
  · intro h
    cases hp : Certificate.decode p with
    | none => simp [hp] at h
    | some c =>
      cases hq : decodeFormula f with
      | none => simp [hp,hq] at h
      | some q =>
        simp [hp,hq] at h
        exact ⟨c,q,Certificate.encode_of_decode hp,encodeFormula_of_decode hq,h⟩

#print axioms agreesRawCheck
end PALogic.Spec.PA.Certificate.NumericalCheck
