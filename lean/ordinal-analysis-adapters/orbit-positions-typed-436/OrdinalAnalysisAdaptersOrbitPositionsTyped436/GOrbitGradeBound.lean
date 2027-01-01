import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GOrbitDialogue
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GradeZeroRawBridge
import NativeHistoricalRankTransport
import NativeHistoricalRuntimeTransfer
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.FinitePlan.Numeric HistoricalQuietGraph
open NativeLazyReceipt NativeConcreteOrdinal NativeCalibration Aperture.Levels
open NativeLongAsk.OrderSemantic.OrbitPosition
open Ordinal
noncomputable section
theorem gOrbitRankStrict : (⨆ n, (hostIteration n).height) < gradeNorm 2 := by
  obtain ⟨q,hq,hr⟩:=gOrbitRankSup
  let p := forgetProgress q
  have ht : GradeRoot 2 p := ⟨gOrbitDialogue,CN,gradeZeroRaw gOrbitDialogueTyped,
    gtypedScoped gOrbitDialogueTyped,silentLiteralTrace hq⟩
  rw [←hr,←forgetRank]
  exact (sourceLeRoot source p).trans_lt (gradeRootNormStrict (by decide) p ht)

#print axioms gOrbitRankStrict
end
end NativeLongAsk.IterativeCollapseTerms
