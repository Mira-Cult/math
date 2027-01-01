import OpenAggregateCalibration
import OrdinalAnalysisAdaptersTraceBenchmark436.ClockWidthBound
import NativeCertificateSearch
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FullCalibration
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open Ordinal NativeLongAsk.HistoricalQuietGraph
open ClassicalBuchholz
open NativeQuery.NativeCertificateSearch Aperture Aperture.Tier.Source

theorem traceStageAboveFullBenchmark : ∃ n, Full.fullBenchmark < ordinaryStageType 0 n := by
  by_contra h
  push Not at h
  have e : (⨆ n, ordinaryStageType 0 n) ≤ Full.fullBenchmark := Ordinal.iSup_le fun n => h n
  exact (not_lt_of_ge (le_trans (ordinaryCofinalLower 0) e)) FullObject.fullBenchmark_lt_Z2

def benchmarkInput : Target.Input 2 := search 2 FullNumeric.paddedCompare FullObject.omegaIndexStock

def benchmarkWidth : Nat := (Target.budget benchmarkInput).2

theorem benchmarkInputCode : benchmarkInput.code=FullObject.exactPresent.code :=
  searchCode 2 FullNumeric.paddedCompare FullObject.omegaIndexStock

theorem benchmarkClockHistoryStrict : Full.fullBenchmark < Ordinal.type (Graded.Code.historyOrder 0 (Target.budget benchmarkInput).2).lt :=
  lt_of_eq_of_lt FullObject.exactPresentType.symm
    (clockHistoryStrictForSameComparator benchmarkInput FullObject.exactPresent benchmarkInputCode)

#print axioms traceStageAboveFullBenchmark
#print axioms benchmarkClockHistoryStrict
end NativeLongAsk.OrderSemantic.OpenAggregate
