import NativeReaderClock.RawDerivationCompiler
import NativeReaderClockRank
import PhysicalChartCalibration
set_option autoImplicit false
namespace NativeQuery.NativeReaderClock
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk.HistoricalQuietGraph
open NativeLongAsk (Term)
open NativeConcreteOrdinal NativeQuery.TreeOrdinalInterpretation
open NativeQuery.PhysicalChartCalibration
open Aperture Ordinal

/-- Direct actual source rank bound with width computed from the finite
original derivation data. No accepted arithmetic proof or receipt-order
well-foundedness is used. -/
theorem rawDerivationClockBound {g : Nat} {t : Term} {a : RTy}
    (d : RawDerivation (g+2) (fun _=>0) [] t a) :
    ∃ q : State, NativeLazyReceipt.Silent t q.val ∧
      sourceOrdinalRank source q≤rank (Graded.cap g d.width true) :=
  actualNativeClockBound d.root

/-- Every original closed finite-ladder typed root, not only outputs
of the proof-to-reader compiler, has the actual same-grade all-legal
clock bound. The root scope assumption is not needed by this stronger
rank statement. -/
theorem everyRawTypedClockBound {g : Nat} {t : Term} {a : RTy}
    (h : RawTypedFwd (g+2) (fun _=>0) [] t a) :
    ∃ d : RawDerivation (g+2) (fun _=>0) [] t a,
      ∃ q : State, NativeLazyReceipt.Silent t q.val ∧
        sourceOrdinalRank source q≤rank (Graded.cap g d.width true) := by
  obtain ⟨d⟩:=derivationExists h
  exact ⟨d,rawDerivationClockBound d⟩

/-- Alternative upper half of exact reader calibration: the strict
fixed-width bound in the original grade now applies directly to native
reader rank. The comparison did not go via the native receipt proof. -/
theorem everyRawTypedNormStrictViaClock {g : Nat} {t : Term} {a : RTy}
    (h : RawTypedFwd (g+2) (fun _=>0) [] t a) :
    ∃ q : State, NativeLazyReceipt.Silent t q.val ∧ sourceOrdinalRank source q<gradeNorm (g+2) := by
  obtain ⟨d,q,hq,hb⟩:=everyRawTypedClockBound h
  have hc := physicalSourceStrict g d.width
  rw [graphRank] at hc
  exact ⟨q,hq,lt_of_le_of_lt hb hc⟩

#print axioms rawDerivationClockBound
#print axioms everyRawTypedClockBound
#print axioms everyRawTypedNormStrictViaClock
end NativeQuery.NativeReaderClock
