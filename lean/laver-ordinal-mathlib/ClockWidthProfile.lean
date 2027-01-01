import ClockSmallExact
import ClockWideLower
set_option autoImplicit false
namespace NativeQuery.ClockWidthProfile
open Aperture.Graded NativeQuery.TreeOrdinalInterpretation
open NativeQuery.ClockSmallInvariant NativeQuery.ClockGatePaths
open Ordinal
noncomputable section

/-- The two rows concern the actual all-legal tree of the published clock,
for every largest available grade and either full or prompt-only accounting. -/
theorem rankWidthProfile (g d : Nat) (full : Bool) :
    (d≤3 → rank (cap g d full)=Ordinal.omega0) ∧
    (4≤d → Ordinal.omega0 ^ (Ordinal.omega0 : Ordinal.{0})≤rank (cap g d full)) :=
  ⟨fun h=>widthAtMostThreeExact g d h full,
   fun h=>omegaPowOmega_le_cap g d h full⟩

#print axioms rankWidthProfile
end
end NativeQuery.ClockWidthProfile
