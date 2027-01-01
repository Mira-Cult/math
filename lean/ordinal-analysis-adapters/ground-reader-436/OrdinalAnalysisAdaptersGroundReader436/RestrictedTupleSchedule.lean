import OrdinalAnalysisAdaptersGroundReader436.RestrictedTupleImage
import OrdinalAnalysisAdaptersGroundReader436.ScheduledRanks
/-! Rank calibration of the actual scheduled boards installed by the
checked tuple compiler, not boards with supplied source-pass coverage. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Ground.Tuple
open Aperture.Bridge Ordinal OrdinalAnalysis
open scoped Ordinal
open Ground.Scheduled Ground.Scheduled.Ranks
open OrdinalAnalysisMathlib.ReadingRanks

def Compiled.board {wkl : Bool} (c : Compiled wkl) :=
  launch c.output.1 c.output.2

theorem Compiled.boardShape {wkl : Bool} (c : Compiled wkl) :
    c.board=tupleBoard c.dimension := by
  unfold Compiled.board tupleBoard
  rw [c.outputShape]

theorem Compiled.solves {wkl : Bool} (c : Compiled wkl) :
    Solves (before c.dimension) c.board.tree := by
  rw [c.boardShape]
  exact tupleSolves _

theorem Compiled.covers (wkl : Bool) :
    ∀ n,∃ c : Compiled wkl,Solves (before n) c.board.tree := by
  intro n
  obtain ⟨c,h⟩:=Compiled.realizes wkl n
  exact ⟨c,h▸c.solves⟩

noncomputable def Compiled.freshRank {wkl : Bool} (c : Compiled wkl) : Ordinal.{0} :=
  let r := Cache.edge (test c.output.1)
  strategyRank r (policy r c.board.tree) []

theorem Compiled.freshExact {wkl : Bool} (c : Compiled wkl) : c.freshRank=c.rank := by
  unfold Compiled.freshRank Compiled.rank
  rw [c.boardShape,c.outputShape]
  change tupleFresh c.dimension=recordedRank c.dimension
  rw [tupleFresh_eq,recordedRank_eq]

theorem Compiled.scheduledBounds {wkl : Bool} (c : Compiled wkl) (startup : Nat) :
    c.freshRank≤prompt c.board ∧ prompt c.board≤counted c.board startup ∧
      counted c.board startup<ω^ω := by
  refine ⟨?_,prompt_counted _ _,counted_lt _ _⟩
  unfold Compiled.freshRank
  rw [c.outputShape]
  exact upper _ _ c.solves

theorem compiledFreshCalibration (wkl : Bool) :
    Capability.Calibration.SupremumCalibration (·≤·) (fun c : Compiled wkl=>c.freshRank) (ω^ω) where
  exact a := by
    rw [(compiledCalibration wkl).exact a]
    constructor
    · exact fun h c=>c.freshExact.symm ▸ h c
    · exact fun h c=>c.freshExact ▸ h c

theorem compiledPromptCalibration (wkl : Bool) :
    Capability.Calibration.SupremumCalibration (·≤·) (fun c : Compiled wkl=>prompt c.board) (ω^ω) :=
  promptCalibration Compiled.board (Compiled.covers wkl)

theorem compiledCountdownCalibration (wkl : Bool) (startup : Compiled wkl→Nat) :
    Capability.Calibration.SupremumCalibration (·≤·)
      (fun c=>counted c.board (startup c)) (ω^ω) :=
  countedCalibration Compiled.board (Compiled.covers wkl) startup

#print axioms Compiled.freshExact
#print axioms Compiled.scheduledBounds
#print axioms compiledPromptCalibration
#print axioms compiledCountdownCalibration
end Ground.Tuple
