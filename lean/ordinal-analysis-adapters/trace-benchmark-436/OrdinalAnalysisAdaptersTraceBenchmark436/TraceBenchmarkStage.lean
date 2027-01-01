import OrdinalAnalysisAdaptersTraceBenchmark436.TraceBenchmark
import OrdinalAnalysisAdaptersTraceBenchmark436.ClockChosenStage
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open ClassicalBuchholz Aperture.Tier.Source

/-- An executable natural-number budget of the actual trace-indexed notation,
not of a separate classical alphabet. The search only locates accepted finite
certificates and finite typed expressions; it never compares ordinal values. -/
def benchmarkTraceStage : Nat := chosenTraceStage 0 (Target.budget benchmarkInput).2

theorem benchmarkTraceStageStrict :
    Full.fullBenchmark < ordinaryStageType 0 (chosenTraceStage 0 (Target.budget benchmarkInput).2) :=
  lt_of_lt_of_le benchmarkClockHistoryStrict (chosenClockIntoTrace 0 (Target.budget benchmarkInput).2)

theorem traceStageAboveOmegaBoundary :
    unionBenchmark < ordinaryStageType 0 (chosenTraceStage 0 (Target.budget benchmarkInput).2) :=
  lt_trans Full.omegaBoundary_strict benchmarkTraceStageStrict

#print axioms benchmarkTraceStage
#print axioms benchmarkTraceStageStrict
#print axioms traceStageAboveOmegaBoundary
end NativeLongAsk.OrderSemantic.OpenAggregate
