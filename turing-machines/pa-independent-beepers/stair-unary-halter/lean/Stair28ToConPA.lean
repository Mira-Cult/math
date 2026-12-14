import Stair28ToHardy.TotalToHardy
import PAKit.HardyToConPA

/-!
# End-to-End PA-Internal Proof: `Stair28.SeededUnaryPA.total → StairCore.ObjectCon.ConPA`

Composes:
1. `Stair28ToHardy.TotalToHardy.total_implies_hardy` (Half A, machine-specific):
   inside `BeeperPA.Spec.PA`, totality of the exact original 6-state, 6-symbol, 30-arm
   guarded unary Turing machine `Stair28.SeededUnaryEntry.guard` implies the shared
   Hardy termination sentence `PAKit.CNF.H_Hardy`.
2. `PAKit.HardyToConPA.hardy_implies_ConPA` (Half B, reusable PA proof theory with zero
   dependence on `Stair28`): inside `BeeperPA.Spec.PA`, `PAKit.CNF.H_Hardy` implies
   object-level consistency `StairCore.ObjectCon.ConPA`.
-/

namespace Stair28ToConPA

open BeeperPA.Spec.PA
open PAKit.ND

set_option autoImplicit false

/-- Headline theorem: inside `BeeperPA.Spec.PA`, totality of the exact original
    6-state, 6-symbol, 30-arm guarded unary Turing machine `Stair28.SeededUnaryEntry.guard`
    implies object-level consistency `StairCore.ObjectCon.ConPA`. -/
theorem original_stair_unary_total_implies_ConPA :
    BeeperPA.Spec.PA.Derives (.imp Stair28.SeededUnaryPA.total StairCore.ObjectCon.ConPA) :=
  impI (Γ := []) (impE (ofDerives PAKit.HardyToConPA.hardy_implies_ConPA)
    (impE (ofDerives Stair28ToHardy.TotalToHardy.total_implies_hardy) assumeHead))

#print axioms original_stair_unary_total_implies_ConPA

end Stair28ToConPA
