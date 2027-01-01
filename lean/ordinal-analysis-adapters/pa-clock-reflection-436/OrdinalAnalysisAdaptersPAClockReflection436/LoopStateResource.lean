import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceLoop
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceMembers
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
open Induction in
theorem loopStateResource (p d:M)(h:ProperLoop.SourceGuard p d):
    resourceBound (wM p)≤ₚresourceBound (Induction.endM p):=by
  rw [Induction.endExact]
  by_cases z:modeM p=Z
  · rw [ite_eq_left z];exact resourcePrependMono _ _
  · rw [ite_eq_right z,ite_eq_right (fun eq=>notLT _ (eq ▸ h.1.2.1))];exact leR _

#print axioms loopStateResource
end PALogic.Spec.PA.Signed.Preproof.FullSource
