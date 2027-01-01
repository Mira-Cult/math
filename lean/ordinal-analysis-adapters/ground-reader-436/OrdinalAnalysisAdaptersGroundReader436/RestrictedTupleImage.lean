import OrdinalAnalysisAdaptersGroundReader436.RestrictedTupleGrammar
/-! Exact rank of every actual successful tuple compiler output and
cofinality of the entire checked compiler image. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Ground.Tuple
open Aperture.Bridge Ordinal OrdinalAnalysis
open scoped Ordinal
structure Compiled (wkl : Bool) where
  input : Source.Input
  output : Source.Program
  success : compileTuple wkl input=some output

def Compiled.dimension {wkl : Bool} (c : Compiled wkl) : Nat :=
  (parseTuple c.input.1).getD 0

theorem Compiled.outputShape {wkl : Bool} (c : Compiled wkl) :
    c.output=(predicate c.dimension,reader c.dimension) := by
  have h:=c.success
  cases e : parseTuple c.input.1 with
  | none=>simp [compileTuple,e] at h
  | some n=>
    have h' : install wkl n c.input.2=some c.output := by simpa [compileTuple,e] using h
    unfold install at h'
    split at h'
    · have eq := Option.some.inj h'
      simpa [Compiled.dimension,e] using eq.symm
    · contradiction

noncomputable def Compiled.rank {wkl : Bool} (c : Compiled wkl) : Ordinal.{0} :=
  recordedRank c.dimension

/-- This is the actual chronological query-tree rank of the successful
output, not merely a label attached to the parsed grammar index. -/
theorem Compiled.readRank {wkl : Bool} (c : Compiled wkl) :
    ∃ h : WellFounded (Cache.queryStep (test c.output.1) c.output.2),
      @WellFounded.rank _ _ h [] = c.rank := by
  rw [c.outputShape]
  exact ⟨output_wf c.dimension _ (total c.dimension),rfl⟩

theorem Compiled.realizes (wkl : Bool) (n : Nat) :
    ∃ c : Compiled wkl,c.dimension=n := by
  obtain ⟨pf,ok⟩:=allCheckedInstall n
  let c : Compiled wkl := ⟨(predicate n,pf),(predicate n,reader n),by
    simpa [compileTuple,parseTupleExact] using (ok wkl).2.1⟩
  exact ⟨c,by simp [c,Compiled.dimension,parseTupleExact]⟩

theorem compiledCalibration (wkl : Bool) :
    Capability.Calibration.SupremumCalibration (·≤·) (fun c : Compiled wkl=>c.rank) (ω^ω) where
  exact a := by
    constructor
    · intro h c
      exact (calibrated.exact a).mp h c.dimension
    · intro h
      apply (calibrated.exact a).mpr
      intro n
      obtain ⟨c,hc⟩:=Compiled.realizes wkl n
      simpa [Compiled.rank,hc] using h c

#print axioms Compiled.readRank
#print axioms compiledCalibration
end Ground.Tuple
