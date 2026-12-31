import OrdinalAnalysis.Derivations
import OrdinalAnalysis.Operators

set_option autoImplicit false
namespace OrdinalAnalysis

open Operational
universe u v w

/-! Canonical justification capability contracts. The individual obligations are independently instantiable. -/

abbrev Capability.Justification.ObjectCheckerSound (B : NamedBase) (truth : B.presentation.Formula → Prop) : Prop :=
  ∀ p f, B.presentation.checks p f = true → truth f

theorem Capability.Justification.sound_ofBaseSoundness {B : NamedBase} {truth : B.presentation.Formula → Prop} (S : Capability.Justification.BaseSoundness B truth) : Capability.Justification.ObjectCheckerSound B truth :=
  S.sound

abbrev Capability.Justification.ImplicationSemantics (B : NamedBase) (truth : B.presentation.Formula → Prop) : Prop :=
  ∀ p q, truth (B.implies p q) ↔ (truth p → truth q)

theorem Capability.Justification.implication_ofBaseSoundness {B : NamedBase} {truth : B.presentation.Formula → Prop} (S : Capability.Justification.BaseSoundness B truth) : Capability.Justification.ImplicationSemantics B truth :=
  S.implication

end OrdinalAnalysis
