import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardLevelRoot
import GradedClocks.ClosedOpening.Digits
import ParameterFreeReadersCoding.HistoryArithmetic
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Aperture.Graded

/-- Physical folds have level zero even under arbitrary ordinary closed
shells. The literal direct representation adds exactly one. -/
def nestedFold : Nat→Form
  | 0 => .fold (.slot 0)
  | m+1 => .closed (nestedFold m)

theorem nestedFoldFits (m z : Nat) : (nestedFold m).fits z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih => exact ih 1

theorem nestedFoldLevels (m : Nat) : (nestedFold m).level=m ∧ (valueType (nestedFold m)).level=m+1 ∧ (nestedFold m).heightCode=m+1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    simp only [nestedFold,Form.level,Form.heightCode,valueType,Ty.level,Nat.zero_max]
    change (nestedFold m).level+1=m+1 ∧ (valueType (nestedFold m)).level+1=m+1+1 ∧ (nestedFold m).heightCode+1=m+1+1
    omega

/-- A legal feed from the initial plan actually admits the maximal
translated level. Thus this is not merely an uninhabited arbitrary form. -/
theorem nestedFoldFeed (m : Nat) :
    let d := m+2
    let q := Plan.initial 1
    let a := nestedFold m
    q.build m d q.pool.length (Plan.feedDigit d a)=some (.feed (q.child (.arr a q.goal)) (q.child a)) := by
  intro d q a
  have hf:=nestedFoldFits m 0
  have hh:=nestedFoldLevels m
  apply Plan.buildFeed a
  · exact initialValid m d 1 (by dsimp [d]; omega)
  · rfl
  · decide
  · exact hf
  · simp [q,Plan.initial]
  · dsimp [a,d]; omega
  · simp [q,a,d,Plan.initial,Plan.child,Plan.valid,Form.check,Form.fits,Form.level,Form.heightCode,Entry.check,hf,hh.1,hh.2.2]
  · simp [q,a,d,Plan.initial,Plan.child,Plan.valid,Form.check,Entry.check,hf,hh.1,hh.2.2]

theorem nestedFoldNoDisplayedLevel {Γ : List Ty} {t : Term} (m : Nat) :
    ¬LevelTyped m Γ t (valueType (nestedFold m)) := by
  intro h
  have hd := h.atLevel.2
  rw [(nestedFoldLevels m).2.1] at hd
  omega

/-- The self-specialization is a legal actual opening outside base mode,
not an invented polymorphic interface. A finite product that includes
all such monomorphic instances would contain its own fold type in a
function component; ordinary finite simple products cannot do this
literally. This is an obstruction only to the naive product translation. -/
def selfFold : Form := .fold (.arr (.slot 0) (.slot 0))
def selfGoal : Form := .arr selfFold selfFold
def selfPlan : Plan := (Plan.initial 2).child selfGoal

theorem selfFoldFeed : (Plan.initial 2).build 1 5 1 (Plan.feedDigit 5 selfGoal)=
    some (.feed ((Plan.initial 2).child (.arr selfGoal .out)) selfPlan) := rfl

theorem selfFoldSeal : selfPlan.build 1 5 1 (Plan.sealDigit 5 selfFold selfFold)=
    some (.seal (selfPlan.child selfFold) ⟨5,(Form.arr (.slot 0) (.slot 0)).wire,by decide⟩) := rfl

#print axioms nestedFoldFeed
#print axioms nestedFoldNoDisplayedLevel
#print axioms selfFoldFeed
#print axioms selfFoldSeal
end Aperture.Graded.Port.DirectReader

namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge

theorem reachOKNotPositive (p : PR 3) (t : ParameterFreeReaders.Term) : ¬(reachOK p t).pos 0 := by
  simp [reachOK,accessCone,good,Formula.pos,Formula.neg]

theorem reachOKNegNotPositive (p : PR 3) (t : ParameterFreeReaders.Term) : ¬(reachOK p t).neg.pos 0 := by
  simp [reachOK,accessCone,good,Formula.pos,Formula.neg]

#print axioms reachOKNotPositive
#print axioms reachOKNegNotPositive
end ParameterFreeReaders.Buchholz.ID.ND
