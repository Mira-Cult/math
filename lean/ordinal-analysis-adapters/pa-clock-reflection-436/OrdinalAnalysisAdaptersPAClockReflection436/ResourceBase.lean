import OrdinalAnalysisAdaptersPAClockReflection436.ResourceMembers
import OrdinalAnalysisAdaptersPAClockReflection436.PowerThree
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

theorem guardReduction (A l r:M)(h:F A≠lit 3)(h':F (flipM A)≠lit 3):
    guardBase (endM r) (accM r)≤ₚguardBase (endM (logicalReduceM A l r)) (accM (logicalReduceM A l r)) := by
  rw [(logicalReduceFields _ _ _).2.2.2]
  exact guardBasePromote _ _ _ (resourceRRight _ _ _ h h')
theorem guardInversion (i B p:M)(h:F B≠lit 3):
    guardBase (endM p) (accM p)≤ₚguardBase (endM (logicalInvert i B p)) (accM (logicalInvert i B p)) := by
  rw [(logicalInvertFields _ _ _).1,(logicalInvertFields _ _ _).2.2.2]
  exact guardBasePromote _ _ _ (resourceInversion _ _ _ h)
theorem guardElimination (p:M):
    guardBase (endM p) (accM p)≤ₚguardBase (endM (at1 eliminatePR p)) (accM (at1 eliminatePR p)) := by
  rw [(eliminateFields _).1,(eliminateFields _).2.2.2]
  exact guardBasePromote _ _ _ (leR _)
#print axioms guardReduction
#print axioms guardInversion
#print axioms guardElimination
end PALogic.Spec.PA.Signed.Preproof
