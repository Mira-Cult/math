import OrdinalAnalysisAdaptersGroundReader436.RestrictedLastRead
import OrdinalAnalysisAdaptersGroundReader436.RestrictedSelectorGraph

/-! The first-coordinate decoder uses the actual second decoder on the
same code and its successor, not an abstract semantic lookup. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace Ground.Tuple.Edge.FirstStepRead
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.Context (graph)
open L2Logic.ACA0.PRWellFoundedness
open L2Logic.CodedOmega (pairFormula)
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA (Term)
open TraceArithmetic (assumeF obtainEx safe)
open SecondInvariant (Has unpack)

def test := one second (inc (.proj 1 : PR 2))
def yes := inc (one second (.proj 1 : PR 2))
def no := one pred (.proj 0 : PR 2)
def old := pairFormula (v 2) (v 8) (v 1)
def testResult := Form.ex0 10 (pairFormula (v 10) (v 20) (.succ (v 1)))
def predResult := Form.or (.and (.eq (v 2) .zero) (.eq (v 22) .zero))
  (.eq (v 2) (.succ (v 22)))

private def frame (k x : Nat) := if x=12 then k else if x=13 then k-1 else
  if x=14 then k+1 else if x≥15 then x+k-13 else x
private theorem frameInject {k : Nat} (hk : 15≤k) : Function.Injective (frame k) := by
  intro x y h
  by_cases hx12 : x=12 <;> by_cases hy12 : y=12 <;>
    by_cases hx13 : x=13 <;> by_cases hy13 : y=13 <;>
    by_cases hx14 : x=14 <;> by_cases hy14 : y=14 <;>
    by_cases hx15 : x≥15 <;> by_cases hy15 : y≥15 <;>
    simp [frame,hx12,hy12,hx13,hy13,hx14,hy14,hx15,hy15] at h <;> omega

private theorem testGraph : Derives false (.imp (graph second (fun _=>v 21) (v 20))
    (Has (v 21) (v 20))) :=
  L2Logic.RCA0.Rename.derives (frame 20) (frameInject (by decide)) SecondGraph.actualSecondLaw

theorem testRead : Derives false (.imp (value test 20) testResult) := by
  change D [] _
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro row
  have h := mp (lift testGraph) (right row)
  apply obtainEx (left row) (by decide) (by decide)
  intro e
  have val := eqSymm (eqTrans (congrSucc (left e)) (right e))
  have read := TraceArithmetic.replace val (Has (v 99) (v 20)) (safe rfl) (safe rfl) (more _ h)
  apply obtainEx (unpack read) (by decide) (by decide)
  intro w
  exact ex0Intro (s:=v 8) (safe rfl) (right w)

private def swapShift (x : Nat) := if x=1 then 2 else if x=2 then 1 else if 16≤x then x+6 else x
private theorem swapShiftInject : Function.Injective swapShift := by
  intro x y e
  by_cases hx : x=1 <;> by_cases hy : y=1 <;>
    by_cases hx2 : x=2 <;> by_cases hy2 : y=2 <;>
    by_cases hxl : 16≤x <;> by_cases hyl : 16≤y <;>
    simp [swapShift,hx,hy,hx2,hy2,hxl,hyl] at e <;> omega

private theorem oldSecondRead : Derives false
    (.imp (value (one second (.proj 1)) 22) (.ex0 10 (pairFormula (v 10) (v 22) (v 1)))) :=
  L2Logic.RCA0.Rename.derives swapShift swapShiftInject actualSecondY

theorem yesRead : Derives false (.imp old (.imp (value yes 21) (.eq (v 21) (.succ (v 8))))) := by
  change D [] _
  apply assumeF
  intro h
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro row
  have q := mp (lift oldSecondRead) (left row)
  apply obtainEx q (by decide) (by decide)
  intro w
  have same := right (pairUnique (more _ (more _ (more _ h))) w)
  exact eqTrans (eqSymm (more _ (right row))) (congrSucc (eqSymm same))

private theorem predGraph : Derives false (.imp (graph pred (fun _=>v 23) (v 22))
    (.or (.and (.eq (v 23) .zero) (.eq (v 22) .zero)) (.eq (v 23) (.succ (v 22))))) :=
  L2Logic.RCA0.Rename.derives (frame 22) (frameInject (by decide)) SelectorGraph.actualPredLaw

theorem noRead : Derives false (.imp (value no 22) predResult) := by
  change D [] _
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro row
  have h := mp (lift predGraph) (right row)
  exact TraceArithmetic.replace (eqSymm (left row))
    (.or (.and (.eq (v 99) .zero) (.eq (v 22) .zero)) (.eq (v 99) (.succ (v 22))))
    (safe rfl) (safe rfl) h

#print axioms testRead
#print axioms yesRead
#print axioms noRead
end Ground.Tuple.Edge.FirstStepRead
