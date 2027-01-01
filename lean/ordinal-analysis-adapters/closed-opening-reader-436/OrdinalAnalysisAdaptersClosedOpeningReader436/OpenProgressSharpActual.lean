import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSharpLayerDomain
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 200000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Aperture.Bridge Aperture.PRA UniformHenkin PRSource
open L2Logic.ACA0.DefinableSets
open Aperture.Graded Aperture.Graded.Port Aperture.Graded.Port.Numerical
open Aperture.Batch Aperture.KB Aperture.Tree
open Ordinal ParameterFreeReaders.Buchholz
open scoped Ordinal
noncomputable section
variable (n d : Nat)
local notation "bank" => nativeBank n d n
local notation "rel" => topRelation n d
local notation "base" => sharpTruth n d
local notation "parity" => sharpParity n d

/-- Both domain fields are actual arithmetical definability evidence.
The branch witness may depend on all declared rows, but no unbound
row names enter its literal formula. -/
theorem actualLayerDomain (ss : Seed bank (thresholdTruth rel base 1)) : LayerDomain n d parity ss :=
  nativeLayerDomain (R:=rel) n d parity ss (nativeAtoms (R:=rel) (B:=bank) (topPR n d) ss)

/-- The sharp finite positive-level bound for the *actual* padded
all-natural order. The uniform ordinary source bank has exactly n
operators; no norm premise, proof-search oracle or auxiliary
accessibility row is used. -/
theorem actualUniformSource (positive : 0<n) :
    Nonempty (UniformProgressSource rel base 0 1 0 bank) :=
  sharpUniformSource n d (fun s=>
    nativeMinimumFromDomain n d parity s (actualLayerDomain n d s) positive)

theorem actualHistoryTypeSharpFinite (positive : 0<n) :
    Ordinal.type (K n d).lt<finiteLevelOrdinal n :=
  sharpFromModels n d positive (fun s=>
    nativeMinimumFromDomain n d parity s (actualLayerDomain n d s) positive)

theorem actualHistoryTypeSharpPsi (positive : 0<n) :
    Ordinal.type (K n d).lt<ClassicalBuchholz.Full.psi (some 0) (ClassicalBuchholz.marker (n+1)) :=
  finiteLevelOrdinaryPsi n positive ▸ actualHistoryTypeSharpFinite n d positive

theorem actualHistorySharpRank (positive : 0<n) (full : Bool) :
    NativeQuery.TreeOrdinalInterpretation.rank (histories n d full [])<finiteLevelOrdinal n := by
  have e := NativeQuery.TreeOrdinalInterpretation.mono (historyPosition n d full [])
  rw [NativeQuery.TreeOrdinalInterpretation.positionRank] at e
  exact e.trans_lt ((Ordinal.typein_lt_type (K n d).lt (pack [])).trans (actualHistoryTypeSharpFinite n d positive))

theorem actualBoardSharpRank (positive : 0<n) (full : Bool) :
    NativeQuery.TreeOrdinalInterpretation.rank
      (branch (fun op=>full || boardPrompt op) start (accessible (boardStops n d))) <
      finiteLevelOrdinal n :=
  sharpBoardBoundOfOrder n d positive full (actualHistoryTypeSharpFinite n d positive)

theorem actualBoardSharpPsi (positive : 0<n) (full : Bool) :
    NativeQuery.TreeOrdinalInterpretation.rank
      (branch (fun op=>full || boardPrompt op) start (accessible (boardStops n d))) <
      ClassicalBuchholz.Full.psi (some 0) (ClassicalBuchholz.marker (n+1)) :=
  finiteLevelOrdinaryPsi n positive ▸ actualBoardSharpRank n d positive full

#print axioms actualUniformSource
#print axioms actualLayerDomain
#print axioms actualHistoryTypeSharpFinite
#print axioms actualHistoryTypeSharpPsi
#print axioms actualHistorySharpRank
#print axioms actualBoardSharpPsi
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
