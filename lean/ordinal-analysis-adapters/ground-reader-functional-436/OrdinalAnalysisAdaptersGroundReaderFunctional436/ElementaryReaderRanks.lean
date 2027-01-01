import OrdinalAnalysisAdaptersGroundReaderFunctional436.ElementaryReader
import OrdinalAnalysisAdaptersGroundReader436.RestrictedAllTuples
/-! Every correct elementary witness extractor that covers the actual
tuple source family has exactly the omega^omega chronological and paid
supremum on successful outputs. This isolates source interpretation as
the only missing pass: no assumption about its specific output syntax
is made and no Small.Closed certificate is required. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary
open Aperture.Bridge Ordinal OrdinalAnalysis
open Ground.Cache Ground.Scheduled.Ranks
open scoped Ordinal
structure Installed (wkl : Bool) (extract : Extract) where
  input : Source.Input
  program : Source.Program
  success : compile wkl extract input=some program
variable {wkl : Bool} {extract : Extract}

def Installed.board (i : Installed wkl extract) :=
  Scheduled.launch i.program.1 i.program.2

noncomputable def Installed.fresh (i : Installed wkl extract) :=
  let r := Cache.edge (test i.program.1)
  OrdinalAnalysisMathlib.ReadingRanks.strategyRank r (policy r i.board.tree) []

theorem Installed.total (i : Installed wkl extract) (h : Sound wkl extract) :
    Cache.Total (test i.program.1) i.program.2 :=
  (output wkl extract h _ _ i.success).2.2

theorem Installed.solves (i : Installed wkl extract) (h : Sound wkl extract) :
    Solves (Cache.edge (test i.program.1)) i.board.tree :=
  launch_solves _ _ (i.total h)

theorem Installed.bounds (i : Installed wkl extract) (h : Sound wkl extract)
    (startup : Nat) :
    i.fresh ≤ prompt i.board ∧ prompt i.board ≤ counted i.board startup ∧
      counted i.board startup < ω^ω :=
  ⟨upper _ _ (i.solves h),prompt_counted _ _,counted_lt _ _⟩

/-- Matching the comparison predicate (not matching a particular
canonical witness program) forces equality of the observed tree. -/
theorem Installed.tupleRank (i : Installed wkl extract) (h : Sound wkl extract)
    (n : Nat) (same : i.program.1=Tuple.predicate n) :
    ∃ wf : WellFounded (Cache.queryStep (test i.program.1) i.program.2),
      @WellFounded.rank _ _ wf [] = ω^((n+1 : Nat):Ordinal.{0}) := by
  have all:=i.total h
  rw [same] at all ⊢
  exact ⟨Tuple.output_wf n _ all,(Tuple.outputRank_eq n _ all).trans (Tuple.rank n)⟩

def TupleCovered (wkl : Bool) (extract : Extract) : Prop :=
  ∀ n, ∃ i : Installed wkl extract, i.program.1=Tuple.predicate n

theorem tupleCovered (h : Covers wkl extract) (s : Sound wkl extract) :
    TupleCovered wkl extract := by
  intro n
  obtain ⟨c,ha,hb⟩:=Tuple.Edge.allTupleChecks n
  have ok : Source.check wkl (Tuple.predicate n,c)=true := by cases wkl <;> assumption
  let input : Source.Input := (Tuple.predicate n,c)
  have a := (Source.exact wkl input).mp ok
  obtain ⟨p,hp⟩:=Option.isSome_iff_exists.mp ((success wkl extract input).mpr ⟨a,h input a⟩)
  exact ⟨⟨input,p,hp⟩,(output wkl extract s input p hp).2.1⟩

theorem installedFreshCalibration (sound : Sound wkl extract)
    (cover : TupleCovered wkl extract) :
    Capability.Calibration.SupremumCalibration (·≤·)
      (Installed.fresh (wkl:=wkl) (extract:=extract)) (ω^ω) := by
  apply sharp Installed.board
  · intro i
    obtain ⟨a,b,c⟩:=i.bounds sound 0
    exact lt_of_le_of_lt (a.trans b) c
  · intro n
    obtain ⟨i,e⟩:=cover n
    have h:=i.solves sound
    rw [e] at h
    refine ⟨i,h,?_⟩
    unfold Installed.fresh
    rw [e]
    exact le_rfl

theorem installedPaidCalibration (sound : Sound wkl extract)
    (cover : TupleCovered wkl extract) (startup : Installed wkl extract→Nat) :
    Capability.Calibration.SupremumCalibration (·≤·)
      (fun i : Installed wkl extract=>counted i.board (startup i)) (ω^ω) := by
  apply countedCalibration Installed.board _ startup
  intro n
  obtain ⟨i,e⟩:=cover n
  have h:=i.solves sound
  rw [e] at h
  exact ⟨i,h⟩

#print axioms Installed.tupleRank
#print axioms tupleCovered
#print axioms installedFreshCalibration
#print axioms installedPaidCalibration
end Ground.Elementary
