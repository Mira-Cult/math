import GuardedSequent.Semantics.Valid
import GuardedSequent.Automation.SourceDerivationPlan

/-! Proof-only soundness of the actual checked source derivation. -/
namespace RichGentzen
open Z3Source
open Z3Source.OpenWf

declare_guarded_source_derivation proof valid

#print axioms valid
end RichGentzen
