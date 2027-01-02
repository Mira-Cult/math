import OrdinalAnalysisAdaptersClosedOpeningSpectrum436.OriginalReaderSpectrum
import OrdinalAnalysis.Scoped

/-! Original parameter-free reader spectra. Unlike a physical-board
width family, the index is the actual LevelReader including its literal
primitive-recursive dispatcher and typing derivation. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersClosedOpeningSpectrum436.OriginalReaderScopes
open OrdinalAnalysis OrdinalAnalysis.Adapters OrdinalAnalysis.Scoped
open ParameterFreeReaders ParameterFreeReaders.PhysicalPlacement ParameterFreeReaders.Buchholz
noncomputable section

def key : AdapterKey := ⟨"benchmark", "original-parameter-free-reader", none⟩

inductive Observation where
  | query
  | full
  | paddedOrder

def Observation.rank (o : Observation) (m : Nat) : LevelReader m → Ordinal.{0} :=
  match o with
  | .query => LevelReader.queryRank
  | .full => LevelReader.fullRank
  | .paddedOrder => LevelReader.historyType

def level (m : {n : Nat // 0<n}) (o : Observation) :=
  Scope.measured .benchmark (m,o)
    ⟨(· ≤ ·), o.rank m.val, finiteLevelOrdinal m.val⟩ .host none

theorem levelExact (m : {n : Nat // 0<n}) (o : Observation) :
    (⨆ r : LevelReader m.val, o.rank m.val r) = finiteLevelOrdinal m.val := by
  cases o with
  | query => exact sourceQueryExact m.val m.property
  | full => exact sourceFullExact m.val m.property
  | paddedOrder => exact sourceHistoryExact m.val m.property

instance levelSupremum (m : {n : Nat // 0<n}) (o : Observation) :
    At (level m o) key (Fixed (level m o) Supremum) := by
  apply install
  refine ⟨fun a => ?_⟩
  change finiteLevelOrdinal m.val ≤ a ↔ ∀ r : LevelReader m.val, o.rank m.val r ≤ a
  rw [←levelExact m o]
  exact ⟨fun h r => (Ordinal.le_iSup _ r).trans h, Ordinal.iSup_le⟩

instance levelUpper (m : {n : Nat // 0<n}) (o : Observation) :
    At (level m o) key (Fixed (level m o) Upper) :=
  Scoped.upper (level m o) key le_rfl

instance levelLeast (m : {n : Nat // 0<n}) (o : Observation) :
    At (level m o) key (Fixed (level m o) Least) :=
  Scoped.least (level m o) key

theorem strictBound (m : {n : Nat // 0<n}) (o : Observation) (r : LevelReader m.val) :
    o.rank m.val r < finiteLevelOrdinal m.val := by
  cases o with
  | query => exact sourceQueryStrict m.property r.dispatch r.level
  | full => exact sourceFullStrict m.property r.dispatch r.level
  | paddedOrder => exact sourceHistoryStrict m.property r.dispatch r.level

#print axioms levelSupremum
#print axioms levelUpper
#print axioms levelLeast
#print axioms strictBound
end
end OrdinalAnalysisAdaptersClosedOpeningSpectrum436.OriginalReaderScopes
