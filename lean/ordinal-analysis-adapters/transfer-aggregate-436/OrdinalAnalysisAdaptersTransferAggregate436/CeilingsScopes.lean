import OrdinalAnalysisAdaptersTransfer436.StrengthScopes
import PhysicalChartCapabilities
import AggregateCapabilities
import NumericAggregateCapabilities

/-!
# Selecting the rank families calibrated against Stock comparison norms

Search terms · native selected queries | physical chart | grade versus union |
Stock supremum | successful synthesis | padded cut | aggregate order type

The rank of a designated quiet root and the order type of a synthesized
stage are separate measurements. Agreement of their least upper bounds
does not identify the families. All entries concern components of the
indicated calculus. The numerical trace stages have only the lower law.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysisAdapters.Ceilings
open OrdinalAnalysis OrdinalAnalysis.Scoped
open NativeLongAsk.HistoricalQuietGraph LaverConcrete
open NativeLongAsk.OrderSemantic.AggregateCalibration

def key : Adapters.AdapterKey := ⟨"Stock", "Suprema of designated families", none⟩

/-- The grade parameter g throughout corresponds to Stock ceiling g + 2. -/
inductive Analysis where
  | query (g : Nat) | chart (g : Nat) | physical (g : Nat)
  | stage (g : Nat) | segment (g : Nat) | padded (g : Nat)
  | queries | charts | clocks | stages | orders

namespace Analysis
def input : Analysis → Type
  | .query g | .chart g => GradeRoots (g+2)
  | .physical _ | .segment _ | .padded _ | .orders => Nat
  | .stage g => Stage g
  | .queries | .charts => UnionRoots
  | .clocks => Nat × Nat
  | .stages => Σ g, Stage g

def rank : (p : Analysis) → p.input → Ordinal.{0}
  | .query g => gradeSourceRanks (g+2)
  | .chart g => gradeChartRanks (g+2)
  | .physical g => Physical.gradeRanks g
  | .stage g => stageType (g:=g)
  | .segment g => prefixRanks g
  | .padded g => fun n => @Ordinal.type Nat (CutLT g n) (cutWO g n)
  | .queries => unionSourceRanks
  | .charts => unionChartRanks
  | .clocks => Physical.unionRanks
  | .stages => fun i => stageType i.2
  | .orders => fullRanks

def grade : Analysis → Option Nat
  | .query g | .chart g | .physical g | .stage g | .segment g | .padded g => some g
  | .queries | .charts | .clocks | .stages | .orders => none
end Analysis

def objectAt : Option Nat → JudgmentPresentation
  | some g => .ofCalculus (Stock.stock (g+2))
  | none => StrengthSelection.omegaStock

def normAt : Option Nat → Ordinal.{0}
  | some g => gradeNorm (g+2)
  | none => unionCeiling

def site (p : Analysis) : Scope Analysis Type (Measurement p.input Ordinal.{0}) :=
  Scope.measured (.component (objectAt p.grade)) p
    ⟨(· ≤ ·), p.rank, normAt p.grade⟩ .host none

theorem calibrated (p : Analysis) : Supremum (site p) := by
  cases p with
  | query g => exact nativeSourceCalibration (g+2) (Nat.le_add_left 2 g)
  | chart g => exact nativeChartCalibration (g+2) (Nat.le_add_left 2 g)
  | physical g => exact Physical.gradeCalibration g
  | stage g => exact aggregateStageCalibration g
  | segment g => exact aggregateFullPrefixCalibration g
  | padded g => exact aggregatePaddedPrefixCalibration g
  | queries => exact nativeSourceUnionCalibration
  | charts => exact nativeChartUnionCalibration
  | clocks => exact Physical.unionCalibration
  | stages => exact aggregateStageUnionCalibration
  | orders => exact aggregateFullUnionCalibration

instance exactLaw (p : Analysis) : At (site p) key (Fixed (site p) Supremum) :=
  install _ _ _ (calibrated p)

instance upperLaw (p : Analysis) : At (site p) key (Fixed (site p) Upper) :=
  Scoped.upper _ _ le_rfl

instance leastLaw (p : Analysis) : At (site p) key (Fixed (site p) Least) :=
  Scoped.least _ _

/-- The same typed roots and ceiling do not license exchanging source
and chart ranks in an already fixed calibration request. -/
theorem noExchange (g : Nat) :
    ¬ Nonempty (At (site (.chart g)) key (Fixed (site (.query g)) Supremum)) := by
  apply no_relabel
  intro h
  have e : Analysis.query g = .chart g := congrArg Scope.presentation h
  cases e

open NativeLongAsk.OrderSemantic.OpenAggregate

/-- Numerical trace notation. Even at a fixed grade, this is a different
stage family from the successful syntheses or padded cuts. -/
def trace (g : Nat) :=
  Scope.measured (.component (.ofCalculus (Stock.stock (g+2)))) (numericNotation g)
    ⟨(· ≤ ·), numericStageType g, gradeNorm (g+2)⟩ .host none

instance cofinalLaw (g : Nat) : At (trace g) key (Fixed (trace g) Least) :=
  install _ _ _ (numericSupremumLeast g)

end OrdinalAnalysisAdapters.Ceilings
