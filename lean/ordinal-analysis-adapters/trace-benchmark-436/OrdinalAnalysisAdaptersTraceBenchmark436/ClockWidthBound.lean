import AggregateCalibration
import PhysicalChartCalibration
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeQuery.TreeOrdinalInterpretation NativeQuery.PhysicalChartCalibration
open NativeLongAsk.HistoricalQuietGraph Aperture Aperture.Levels Aperture.Tier.Source
open Ordinal

theorem clockUpperForSameComparator (i : Target.Input 2) (j : Present 2) (hcode : i.code=j.code) :
    Ordinal.type (presentRelation j) ≤ rank (Graded.cap 0 (Target.budget i).2 true) := by
  have hr : Represents i.code (order j) := hcode.symm ▸ represents j
  have h := (Zero.upper i (order j) hr true).2
  have e := mono h
  rw [descentRank] at e
  exact e

theorem clockHistoryStrictForSameComparator (i : Target.Input 2) (j : Present 2) (hcode : i.code=j.code) :
    Ordinal.type (presentRelation j) < Ordinal.type (Graded.Code.historyOrder 0 (Target.budget i).2).lt := by
  have h := rankEarlier (Graded.Code.historyStrict 0 (Target.budget i).2).2
  rw [descentRank] at h
  exact lt_of_le_of_lt (clockUpperForSameComparator i j hcode) h

#print axioms clockUpperForSameComparator
#print axioms clockHistoryStrictForSameComparator
end NativeLongAsk.OrderSemantic.OpenAggregate
