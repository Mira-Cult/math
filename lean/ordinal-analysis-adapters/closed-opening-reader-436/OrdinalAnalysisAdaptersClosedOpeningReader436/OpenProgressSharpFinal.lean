import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSharpProgress
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressCompleteSource
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressPackedEnv
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressNativeAtoms
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressDSetForward
import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardHistoryType
import GradedClocks.ClosedOpening.Numerical.Ranks
import ParameterFreeReadersCoding.PRGraphEquations
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 200000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Aperture.Bridge Aperture.Code Aperture.PRA UniformHenkin PRSource
open Aperture.Graded Aperture.Graded.Port Aperture.Graded.Port.Numerical
open Aperture.Batch Aperture.KB Aperture.Tree
open Aperture.PRA.Packed
open Ordinal
noncomputable section

variable (n d : Nat)
local notation "bank" => nativeBank n d n
local notation "rel" => topRelation n d
local notation "base" => sharpTruth n d
local notation "parity" => sharpParity n d
local notation "ES" => eqGraphSymbol
local notation "HE" => eqGraphParity (R:=rel) parity
set_option linter.style.haveILetI false in
theorem sharpUniformSource
    (hmin : ∀ s : Seed bank (thresholdTruth rel base 1),
      letI := modelOps parity s
      letI := modelPRA parity s
      (∃ a : ModelNumber parity s,¬thresholdPred parity s (S a)) →
        ∃ a : ModelNumber parity s,¬thresholdPred parity s (S a) ∧
          ∀ b : ModelNumber parity s,¬thresholdPred parity s (S b)→
            at2 (orderPR n d) b a≠Aperture.PRA.O) :
    Nonempty (UniformProgressSource rel base 0 1 0 bank) := by
  exact UniformInitial.progressFromModels (R:=rel) (baseTruth:=base) (r:=0) (p:=1) (b:=0)
    (nativeBankScoped n d n) ES HE (fun s=>by
      letI := modelOps parity s
      letI := modelPRA parity s
      exact modelProgress (topPR n d) (orderPR n d) parity s (nativeZeroRead (topPR n d) s) (topPRZero n d) (topPRSucc n d) (hmin s))

theorem sharpFromModels (positive : 0<n)
    (hmin : ∀ s : Seed bank (thresholdTruth rel base 1),
      letI := modelOps parity s
      letI := modelPRA parity s
      (∃ a : ModelNumber parity s,¬thresholdPred parity s (S a)) →
        ∃ a : ModelNumber parity s,¬thresholdPred parity s (S a) ∧
          ∀ b : ModelNumber parity s,¬thresholdPred parity s (S b)→
            at2 (orderPR n d) b a≠Aperture.PRA.O) :
    Ordinal.type (K n d).lt < ParameterFreeReaders.Buchholz.finiteLevelOrdinal n := by
  have hs := sharpUniformSource n d hmin
  obtain ⟨q⟩:=hs
  have hb := progressSourceBound rel base 0 1 0 (by decide) (sharpTruthExact n d) bank
    (nativeBankScoped n d n) (by rw [nativeBankLength];exact positive) (topGreatest n d) q
  let emb : (K n d).lt ↪r rel := {
    toFun := Nat.succ
    inj' := Nat.succ_injective
    map_rel_iff' := by intro x y; simp [topRelation] }
  exact emb.ordinal_type_le.trans_lt (by rwa [nativeBankLength] at hb)

/-- The existing exact physical/tree interface counts all accepted
moves and uses the genuine padded numerical K, not the source proof. -/
theorem sharpHistoryBoundOfOrder
    (h : Ordinal.type (K n d).lt<ParameterFreeReaders.Buchholz.finiteLevelOrdinal n) :
    NativeQuery.TreeOrdinalInterpretation.rank (histories n d true []) <
      ParameterFreeReaders.Buchholz.finiteLevelOrdinal n := by
  have e := NativeQuery.TreeOrdinalInterpretation.mono (historyPosition n d true [])
  rw [NativeQuery.TreeOrdinalInterpretation.positionRank] at e
  exact e.trans_lt ((Ordinal.typein_lt_type (K n d).lt (pack [])).trans h)

theorem sharpBoardBoundOfOrder (positive : 0<n) (full : Bool)
    (h : Ordinal.type (K n d).lt<ParameterFreeReaders.Buchholz.finiteLevelOrdinal n) :
    NativeQuery.TreeOrdinalInterpretation.rank
      (Aperture.Graded.branch (fun op=>full || boardPrompt op) start (accessible (boardStops n d))) <
      ParameterFreeReaders.Buchholz.finiteLevelOrdinal n := by
  have e := NativeQuery.TreeOrdinalInterpretation.mono (boardPosition positive d full)
  rw [NativeQuery.TreeOrdinalInterpretation.positionRank] at e
  exact e.trans_lt ((Ordinal.typein_lt_type (K n d).lt (pack [])).trans h)

#print axioms modelProgress
#print axioms sharpUniformSource
#print axioms sharpFromModels
#print axioms topWellOrder
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
