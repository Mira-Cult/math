import OrdinalAnalysisAdaptersPAClockReflection436.SelectedReadyLocal
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalSheet
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M][Model M]

/-- Proper core structural reduction is discharged by the exact
arbitrary-model sheet theorem. Only the literal original source leaves
and actual proof-derived seed remain, not an arbitrary reduction law. -/
theorem dispatcherFromSource (L:CoreLeafOps)(leaf cap:PR 1)
    (source:SourceLeafLocal (M:=M) L leaf cap quadraticGrowPR):
    DispatcherLocalLaw (M:=M) L leaf cap quadraticGrowPR:=
  fun p j hp=>actualCoreRawLocal L leaf cap quadraticGrowPR quadraticGrowLaw source p j hp

theorem properSourceReady (L:CoreLeafOps)(leaf cap keyOf seed base:PR 1)(q:M)
    (source:SourceLeafLocal (M:=M) L leaf cap quadraticGrowPR)
    (seedGuard:MarkerStateOK leaf cap keyOf q (at1 seed q))
    (seedRank:validM (inflationRank (at1 stateRankPR (at1 seed q)))=O):
    ReadySourceLocal (actualMarkerCode L leaf cap keyOf seed base fixedGoalWeightPR) q:=
  actualMarkerLocalFixed _ _ _ _ _ _ _ (dispatcherFromSource _ _ _ source) seedGuard seedRank

#print axioms dispatcherFromSource
#print axioms properSourceReady
end PALogic.Spec.PA.Signed.FalsePlan
