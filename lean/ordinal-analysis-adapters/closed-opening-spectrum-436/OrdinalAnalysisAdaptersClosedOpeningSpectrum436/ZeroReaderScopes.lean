import OrdinalAnalysisAdaptersClosedOpeningSpectrum436.ZeroReaderSpectrum
import OrdinalAnalysisAdaptersClosedOpeningSpectrum436.OriginalReaderScopes

/-! The actual original level-zero parameter-free readers, with arbitrary
finite arrow types and numerical recursion. These are not physical-board
rank or literal ACA₀ well-ordering dictionaries. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersClosedOpeningSpectrum436.OriginalReaderScopes
open OrdinalAnalysis OrdinalAnalysis.Adapters OrdinalAnalysis.Scoped
open ParameterFreeReaders ParameterFreeReaders.PhysicalPlacement ParameterFreeReaders.ZeroReader
open scoped Ordinal
noncomputable section

def zeroLevel (o : Observation) :=
  Scope.measured .benchmark ((0 : Nat),o)
    ⟨(· ≤ ·), o.rank 0, Ordinal.epsilon 0⟩ .host none

theorem zeroLevelExact (o : Observation) :
    (⨆ r : LevelReader 0, o.rank 0 r) = Ordinal.epsilon 0 := by
  cases o with
  | query => exact zeroReaderQuerySpectrum
  | full => exact zeroReaderFullSpectrum
  | paddedOrder => exact zeroReaderHistorySpectrum

instance zeroLevelSupremum (o : Observation) :
    At (zeroLevel o) key (Fixed (zeroLevel o) Supremum) := by
  apply install
  refine ⟨fun a => ?_⟩
  change Ordinal.epsilon 0 ≤ a ↔ ∀ r : LevelReader 0, o.rank 0 r ≤ a
  rw [←zeroLevelExact o]
  exact ⟨fun h r => (Ordinal.le_iSup _ r).trans h, Ordinal.iSup_le⟩

instance zeroLevelUpper (o : Observation) :
    At (zeroLevel o) key (Fixed (zeroLevel o) Upper) :=
  Scoped.upper (zeroLevel o) key le_rfl

instance zeroLevelLeast (o : Observation) :
    At (zeroLevel o) key (Fixed (zeroLevel o) Least) :=
  Scoped.least (zeroLevel o) key

theorem zeroStrictBound (o : Observation) (r : LevelReader 0) :
    o.rank 0 r < Ordinal.epsilon 0 := by
  cases o with
  | query => exact zeroQueryStrict r.level _
  | full => exact zeroFullStrict r.level _
  | paddedOrder => exact zeroHistoryStrict r.level _

#print axioms zeroLevelSupremum
#print axioms zeroLevelUpper
#print axioms zeroLevelLeast
#print axioms zeroStrictBound
end
end OrdinalAnalysisAdaptersClosedOpeningSpectrum436.OriginalReaderScopes
