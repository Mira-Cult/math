import NativeSourceCalibration
import NativeProofReaderRuntime

/-! Exact native source and chart rank calibrations at every finite
arithmetic ceiling and their union. Both directions use the actual
accepted original Stock proofs and native source/marker computation;
no graded-clock rank comparison is assumed. -/
namespace NativeLongAsk.HistoricalQuietGraph
open NativeCalibration NativeConcreteOrdinal
open NativeQuery.NativeProofReaderRuntime
open Aperture.Levels Ordinal
noncomputable section

theorem exactNativeReader {k : Nat} (i : Present k) :
    ∃ q : State, GradeRoot k q ∧ TerminalFailure actualObserver (presentRelation i) q := by
  apply gradeRootOfRuntime i
  intro r
  obtain ⟨j,u,h,hF⟩ := proofReaderFailure i.toInput r
  exact ⟨j,u,hF,u,h,rfl⟩

theorem nativeChartGradeNorm {k : Nat} (hk : 2≤k) :
    (⨆ q : {q : State // GradeRoot k q}, rootRank source q.val) = gradeNorm k :=
  gradeCalibrationOfCompiler hk exactNativeReader

theorem nativeSourceGradeNorm {k : Nat} (hk : 2≤k) :
    (⨆ q : {q : State // GradeRoot k q}, sourceOrdinalRank source q.val) = gradeNorm k :=
  sourceGradeCalibrationOfCompiler hk exactNativeReader

theorem nativeChartUnionNorm :
    (⨆ q : {q : State // ∃ g : Nat, GradeRoot (g+2) q}, rootRank source q.val) =
      ⨆ g : Nat, gradeNorm (g+2) :=
  allGradesCalibration source (fun g=>GradeRoot (g+2)) (fun g=>gradeNorm (g+2))
    (fun g=>nativeChartGradeNorm (by omega))

theorem nativeSourceUnionNorm :
    (⨆ q : {q : State // ∃ g : Nat, GradeRoot (g+2) q}, sourceOrdinalRank source q.val) =
      ⨆ g : Nat, gradeNorm (g+2) :=
  sourceAllGradesCalibrationOfCompiler (fun _ _=>exactNativeReader)

#print axioms exactNativeReader
#print axioms nativeChartGradeNorm
#print axioms nativeSourceGradeNorm
#print axioms nativeChartUnionNorm
#print axioms nativeSourceUnionNorm
end
end NativeLongAsk.HistoricalQuietGraph
