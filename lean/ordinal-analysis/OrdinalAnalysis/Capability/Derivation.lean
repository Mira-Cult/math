import OrdinalAnalysis.Derivations

set_option autoImplicit false
namespace OrdinalAnalysis

open Operational
universe u v w

/-! Canonical derivation capability contracts. The individual obligations are independently instantiable. -/

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Derivation.ProofTransformation := @OrdinalAnalysis.ProofTransformation

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Derivation.ProofExistence := @OrdinalAnalysis.ProofExistence

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Derivation.ObjectProof := @OrdinalAnalysis.ObjectProof

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Derivation.ProofFamily := @OrdinalAnalysis.ProofFamily

abbrev Capability.Derivation.SourceAdmissionExact {S : Signature} (T : Target S) (check : S.Source → Bool) : Prop :=
  ∀ p, check p = true ↔ T.source p

theorem Capability.Derivation.admission_ofSourceSpec {S : Signature} {T : Target S} (H : SourceSpec T) : Capability.Derivation.SourceAdmissionExact T H.check :=
  H.exactCheck

end OrdinalAnalysis
