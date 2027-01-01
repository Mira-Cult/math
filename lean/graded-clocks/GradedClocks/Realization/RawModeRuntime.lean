import GradedClocks.Realization.RawRuntime
import GradedClocks.Realization.ParametricBuild
import GradedClocks.Internal.ApertureTierBudget
namespace Aperture.Graded.ParametricRealize
open Aperture.Graded.Raw
set_option autoImplicit false

theorem showsRaw {g d : Nat} {b : Body g d} {s : Config g d} {t : Tree Nat} :
    Shows (rawModeRuntime b).toRuntime s t ↔ Realize.Shows b s t := Iff.rfl

/-- The original raw adequacy is the raw-runtime specialization of the
generic mode-aware realization theorem, through the legacy API. -/
theorem originalAdequacy {m : Pure.T} {d : Nat} (D : Tier.Deriv [] m .ground)
    (le : Tier.guardFor D≤d) {t : Tree Nat} (obs : Pure.Sees m t) :
    let ok := Tier.admits D le
    Clean (Raw.rules (Raw.annotate (Tier.Factor.program D) ok)) start ∧
      Raw.runTree (Tier.Factor.program D) ok false=t :=
  Tier.realizes D le obs

#print axioms originalAdequacy
end Aperture.Graded.ParametricRealize
