import PhysicalChartCalibration
import NativeGradeCalibrationCapabilities

/-! Physical chart calibration dictionaries. Unlike the native typed
chart result these transport ranks through the physical clock source. -/
namespace OrdinalAnalysisAdapters.LaverConcrete.Physical
open OrdinalAnalysis OrdinalAnalysis.Adapters
open NativeConcreteOrdinal NativeCalibration NativeLongAsk.HistoricalQuietGraph
open NativeQuery.PhysicalChartCalibration
open Aperture Ordinal
noncomputable section

def gradeRanks (g d : Nat) : Ordinal :=
  rootRank NativeGraphSource.source (Graded.cap g d true)

def unionRanks (p : Nat × Nat) : Ordinal := gradeRanks p.1 p.2

theorem gradeSup (g : Nat) : (⨆ d, gradeRanks g d)=gradeNorm (g+2) :=
  physicalChartGradeNorm g

theorem unionSup : (⨆ p, unionRanks p)=unionCeiling := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro p
    have a : gradeRanks p.1 p.2 ≤ gradeNorm (p.1+2) := by
      rw [←gradeSup]
      exact Ordinal.le_iSup _ _
    exact le_trans a (Ordinal.le_iSup _ p.1)
  · apply Ordinal.iSup_le
    intro g
    rw [←gradeSup]
    apply Ordinal.iSup_le
    intro d
    exact Ordinal.le_iSup unionRanks (g,d)

private theorem exactOfSup {I : Type} (f : I → Ordinal.{0}) (a : Ordinal.{0})
    (h : (⨆ i, f i)=a) :
    Capability.Calibration.SupremumCalibration (·≤·) f a := by
  constructor
  intro upper
  rw [←h]
  exact ⟨fun h i=>le_trans (Ordinal.le_iSup f i) h, Ordinal.iSup_le⟩

theorem gradeCalibration (g : Nat) :
    Capability.Calibration.SupremumCalibration (·≤·) (gradeRanks g) (gradeNorm (g+2)) :=
  exactOfSup _ _ (gradeSup g)

theorem unionCalibration :
    Capability.Calibration.SupremumCalibration (·≤·) unionRanks unionCeiling :=
  exactOfSup _ _ unionSup

theorem gradeUpper (g : Nat) :
    Capability.Calibration.SupremumUpperBound (·≤·) (gradeRanks g) (gradeNorm (g+2)) :=
  Capability.Calibration.upper_ofSupremumCalibration (gradeCalibration g) le_rfl

theorem gradeLeast (g : Nat) :
    Capability.Calibration.SupremumLeast (·≤·) (gradeRanks g) (gradeNorm (g+2)) :=
  Capability.Calibration.least_ofSupremumCalibration (gradeCalibration g)

theorem unionUpper :
    Capability.Calibration.SupremumUpperBound (·≤·) unionRanks unionCeiling :=
  Capability.Calibration.upper_ofSupremumCalibration unionCalibration le_rfl

theorem unionLeast :
    Capability.Calibration.SupremumLeast (·≤·) unionRanks unionCeiling :=
  Capability.Calibration.least_ofSupremumCalibration unionCalibration

def gradeProfile (g : Nat) : Profile ⟨s!"Z_{g+2}", "physical left-distributive chart", none⟩ Nat :=
  ⟨g⟩
def unionProfile : Profile ⟨"Z_omega", "physical left-distributive chart", none⟩ Unit :=
  ⟨()⟩

abbrev GradeDictionary (g : Nat) :=
  Capability.Calibration.SupremumCalibration (·≤·) (gradeRanks g) (gradeNorm (g+2))
abbrev UnionDictionary (_ : Unit) :=
  Capability.Calibration.SupremumCalibration (·≤·) unionRanks unionCeiling

instance gradeProvides (g : Nat) : Provides (gradeProfile g) GradeDictionary :=
  provide _ _ (gradeCalibration g)
instance unionProvides : Provides unionProfile UnionDictionary :=
  provide _ _ unionCalibration

#print axioms gradeCalibration
#print axioms unionCalibration
#print axioms gradeUpper
#print axioms gradeLeast
#print axioms unionUpper
#print axioms unionLeast
#print axioms gradeProvides
#print axioms unionProvides
end
end OrdinalAnalysisAdapters.LaverConcrete.Physical
