import NativeExactGradeCalibration
import NativeExactReaderRank
import OrdinalAnalysis.Adapters
import OrdinalAnalysis.Capability.Calibration

/-! Concrete host-ordinal calibration dictionaries for the independent
native selected-query and left-distributive chart analyses. The index
domains are exactly the typed roots in the underlying calibration
theorems, not a separate enumeration of proofs. -/
namespace OrdinalAnalysisAdapters.LaverConcrete
open OrdinalAnalysis OrdinalAnalysis.Adapters
open NativeLongAsk.HistoricalQuietGraph NativeCalibration NativeConcreteOrdinal
open Ordinal
noncomputable section

abbrev GradeRoots (k : Nat) := {q : State // GradeRoot k q}
abbrev UnionRoots := {q : State // ∃ g : Nat, GradeRoot (g+2) q}
def gradeSourceRanks (k : Nat) (q : GradeRoots k) := sourceOrdinalRank source q.val
def gradeChartRanks (k : Nat) (q : GradeRoots k) := rootRank source q.val
def unionSourceRanks (q : UnionRoots) := sourceOrdinalRank source q.val
def unionChartRanks (q : UnionRoots) := rootRank source q.val
def unionCeiling : Ordinal.{0} := ⨆ g : Nat, gradeNorm (g+2)

private theorem exactOfSup {I : Type} (f : I → Ordinal.{0}) (a : Ordinal.{0})
    (h : (⨆ i, f i)=a) :
    Capability.Calibration.SupremumCalibration (·≤·) f a := by
  constructor
  intro upper
  rw [←h]
  exact ⟨fun h i=>le_trans (Ordinal.le_iSup f i) h, Ordinal.iSup_le⟩

theorem nativeSourceCalibration (k : Nat) (hk : 2≤k) :
    Capability.Calibration.SupremumCalibration (·≤·) (gradeSourceRanks k) (gradeNorm k) :=
  exactOfSup _ _ (nativeSourceGradeNorm hk)
theorem nativeChartCalibration (k : Nat) (hk : 2≤k) :
    Capability.Calibration.SupremumCalibration (·≤·) (gradeChartRanks k) (gradeNorm k) :=
  exactOfSup _ _ (nativeChartGradeNorm hk)
theorem nativeSourceUnionCalibration :
    Capability.Calibration.SupremumCalibration (·≤·) unionSourceRanks unionCeiling :=
  exactOfSup _ _ nativeSourceUnionNorm
theorem nativeChartUnionCalibration :
    Capability.Calibration.SupremumCalibration (·≤·) unionChartRanks unionCeiling :=
  exactOfSup _ _ nativeChartUnionNorm

theorem nativeSourceUpper (k : Nat) (hk : 2≤k) :
    Capability.Calibration.SupremumUpperBound (·≤·) (gradeSourceRanks k) (gradeNorm k) :=
  Capability.Calibration.upper_ofSupremumCalibration (nativeSourceCalibration k hk) le_rfl
theorem nativeChartUpper (k : Nat) (hk : 2≤k) :
    Capability.Calibration.SupremumUpperBound (·≤·) (gradeChartRanks k) (gradeNorm k) :=
  Capability.Calibration.upper_ofSupremumCalibration (nativeChartCalibration k hk) le_rfl
theorem nativeSourceLeast (k : Nat) (hk : 2≤k) :
    Capability.Calibration.SupremumLeast (·≤·) (gradeSourceRanks k) (gradeNorm k) :=
  Capability.Calibration.least_ofSupremumCalibration (nativeSourceCalibration k hk)
theorem nativeChartLeast (k : Nat) (hk : 2≤k) :
    Capability.Calibration.SupremumLeast (·≤·) (gradeChartRanks k) (gradeNorm k) :=
  Capability.Calibration.least_ofSupremumCalibration (nativeChartCalibration k hk)
theorem nativeSourceUnionUpper :
    Capability.Calibration.SupremumUpperBound (·≤·) unionSourceRanks unionCeiling :=
  Capability.Calibration.upper_ofSupremumCalibration nativeSourceUnionCalibration le_rfl
theorem nativeChartUnionUpper :
    Capability.Calibration.SupremumUpperBound (·≤·) unionChartRanks unionCeiling :=
  Capability.Calibration.upper_ofSupremumCalibration nativeChartUnionCalibration le_rfl
theorem nativeSourceUnionLeast :
    Capability.Calibration.SupremumLeast (·≤·) unionSourceRanks unionCeiling :=
  Capability.Calibration.least_ofSupremumCalibration nativeSourceUnionCalibration
theorem nativeChartUnionLeast :
    Capability.Calibration.SupremumLeast (·≤·) unionChartRanks unionCeiling :=
  Capability.Calibration.least_ofSupremumCalibration nativeChartUnionCalibration

def sourceProfile (g : Nat) : Profile ⟨s!"Z_{g+2}", "native selected-query rank", none⟩ Nat :=
  ⟨g+2⟩
def chartProfile (g : Nat) : Profile ⟨s!"Z_{g+2}", "native left-distributive chart rank", none⟩ Nat :=
  ⟨g+2⟩
def sourceUnionProfile : Profile ⟨"Z_omega", "native selected-query rank", none⟩ Unit := ⟨()⟩
def chartUnionProfile : Profile ⟨"Z_omega", "native left-distributive chart rank", none⟩ Unit := ⟨()⟩

abbrev SourceCalibrationDictionary (k : Nat) :=
  Capability.Calibration.SupremumCalibration (·≤·) (gradeSourceRanks k) (gradeNorm k)
abbrev ChartCalibrationDictionary (k : Nat) :=
  Capability.Calibration.SupremumCalibration (·≤·) (gradeChartRanks k) (gradeNorm k)
abbrev SourceUnionCalibrationDictionary (_ : Unit) :=
  Capability.Calibration.SupremumCalibration (·≤·) unionSourceRanks unionCeiling
abbrev ChartUnionCalibrationDictionary (_ : Unit) :=
  Capability.Calibration.SupremumCalibration (·≤·) unionChartRanks unionCeiling

instance sourceProvidesCalibration (g : Nat) :
    Provides (sourceProfile g) SourceCalibrationDictionary :=
  provide _ _ (nativeSourceCalibration (g+2) (by omega))
instance chartProvidesCalibration (g : Nat) :
    Provides (chartProfile g) ChartCalibrationDictionary :=
  provide _ _ (nativeChartCalibration (g+2) (by omega))
instance sourceUnionProvidesCalibration :
    Provides sourceUnionProfile SourceUnionCalibrationDictionary :=
  provide _ _ nativeSourceUnionCalibration
instance chartUnionProvidesCalibration :
    Provides chartUnionProfile ChartUnionCalibrationDictionary :=
  provide _ _ nativeChartUnionCalibration

example (g : Nat) : Provides (sourceProfile g) SourceCalibrationDictionary := inferInstance
example (g : Nat) : Provides (chartProfile g) ChartCalibrationDictionary := inferInstance
example : Provides sourceUnionProfile SourceUnionCalibrationDictionary := inferInstance
example : Provides chartUnionProfile ChartUnionCalibrationDictionary := inferInstance

#print axioms nativeSourceCalibration
#print axioms nativeChartCalibration
#print axioms nativeSourceUnionCalibration
#print axioms nativeChartUnionCalibration
#print axioms nativeSourceUpper
#print axioms nativeChartUpper
#print axioms nativeSourceLeast
#print axioms nativeChartLeast
#print axioms nativeSourceUnionUpper
#print axioms nativeChartUnionUpper
#print axioms nativeSourceUnionLeast
#print axioms nativeChartUnionLeast
#print axioms sourceProvidesCalibration
#print axioms chartProvidesCalibration
#print axioms sourceUnionProvidesCalibration
#print axioms chartUnionProvidesCalibration
end
end OrdinalAnalysisAdapters.LaverConcrete
