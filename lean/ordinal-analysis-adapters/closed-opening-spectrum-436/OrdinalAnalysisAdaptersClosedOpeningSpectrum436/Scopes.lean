import OrdinalAnalysisAdaptersClosedOpeningSpectrum436.Spectrum
import OrdinalAnalysis.Scoped

/-! These scopes measure the actual closed-opening board, not a whole
finite-order arithmetic theory. The order scope uses the actual padded
numerical KB presentation, not the rank of an individual board. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersClosedOpeningSpectrum436.Scopes
open OrdinalAnalysis OrdinalAnalysis.Adapters OrdinalAnalysis.Scoped
open ParameterFreeReaders.PhysicalPlacement ParameterFreeReaders.Buchholz
open Aperture.Graded.Port.Numerical
noncomputable section

def key : AdapterKey := ⟨"benchmark", "closed-opening-board", none⟩

inductive Observation where
  | visible
  | full
  | paddedOrder

def Observation.rank : Observation → Nat → Nat → Ordinal.{0}
  | .visible => fun m d => allBoardRank m d false
  | .full => fun m d => allBoardRank m d true
  | .paddedOrder => fun m d => Ordinal.type (K m d).lt

def levelCeiling (m : Nat) : Ordinal.{0} :=
  ClassicalBuchholz.Full.psi (some 0) (ClassicalBuchholz.marker (m+1))

def unionCeiling : Ordinal.{0} :=
  ClassicalBuchholz.Full.psi (some 0) ClassicalBuchholz.Full.omegaMarker

def level (m : {n : Nat // 0<n}) (o : Observation) :=
  Scope.measured .benchmark (m,o)
    ⟨(· ≤ ·), o.rank m.val, levelCeiling m.val⟩ .host none

def positiveUnion (o : Observation) :=
  Scope.measured .benchmark o
    ⟨(· ≤ ·), fun p : {n : Nat // 0<n} × Nat => o.rank p.1.val p.2,
      unionCeiling⟩ .host none

theorem levelExact (m : {n : Nat // 0<n}) (o : Observation) :
    (⨆ d, o.rank m.val d) = levelCeiling m.val := by
  cases o with
  | visible => exact allBoardLevelSupPsi m.val m.property false
  | full => exact allBoardLevelSupPsi m.val m.property true
  | paddedOrder => exact allBoardOrderLevelSupPsi m.val m.property

theorem unionExact (o : Observation) :
    (⨆ m : {n : Nat // 0<n}, ⨆ d, o.rank m.val d) = unionCeiling := by
  cases o with
  | visible => exact allBoardUnionSupPsi false
  | full => exact allBoardUnionSupPsi true
  | paddedOrder => exact allBoardOrderUnionSupPsi

instance levelSupremum (m : {n : Nat // 0<n}) (o : Observation) :
    At (level m o) key (Fixed (level m o) Supremum) := by
  apply install
  refine ⟨fun a => ?_⟩
  change levelCeiling m.val ≤ a ↔ ∀ d, o.rank m.val d ≤ a
  rw [←levelExact m o]
  constructor
  · intro h d
    exact (Ordinal.le_iSup (fun j => o.rank m.val j) d).trans h
  · exact Ordinal.iSup_le

instance unionSupremum (o : Observation) :
    At (positiveUnion o) key (Fixed (positiveUnion o) Supremum) := by
  apply install
  refine ⟨fun a => ?_⟩
  change unionCeiling ≤ a ↔ ∀ p : {n : Nat // 0<n} × Nat, o.rank p.1.val p.2 ≤ a
  rw [←unionExact o]
  constructor
  · intro h p
    exact ((Ordinal.le_iSup (fun d => o.rank p.1.val d) p.2).trans
      (Ordinal.le_iSup (fun m : {n : Nat // 0<n} => ⨆ d, o.rank m.val d) p.1)).trans h
  · intro h
    exact Ordinal.iSup_le fun m => Ordinal.iSup_le fun d => h (m,d)

instance levelUpper (m : {n : Nat // 0<n}) (o : Observation) :
    At (level m o) key (Fixed (level m o) Upper) :=
  Scoped.upper (level m o) key le_rfl

instance levelLeast (m : {n : Nat // 0<n}) (o : Observation) :
    At (level m o) key (Fixed (level m o) Least) :=
  Scoped.least (level m o) key

instance unionUpper (o : Observation) :
    At (positiveUnion o) key (Fixed (positiveUnion o) Upper) :=
  Scoped.upper (positiveUnion o) key le_rfl

instance unionLeast (o : Observation) :
    At (positiveUnion o) key (Fixed (positiveUnion o) Least) :=
  Scoped.least (positiveUnion o) key

#print axioms levelSupremum
#print axioms unionSupremum
#print axioms levelUpper
#print axioms levelLeast
#print axioms unionUpper
#print axioms unionLeast
end
end OrdinalAnalysisAdaptersClosedOpeningSpectrum436.Scopes
