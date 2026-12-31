import OrdinalAnalysis.Spec

set_option autoImplicit false
namespace OrdinalAnalysis

universe u v w

/-! Canonical strength capability contracts. The individual obligations are independently instantiable. -/

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Strength.WitnessBound := @OrdinalAnalysis.WitnessBound

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Strength.IndependenceSpec := @OrdinalAnalysis.IndependenceSpec

end OrdinalAnalysis
