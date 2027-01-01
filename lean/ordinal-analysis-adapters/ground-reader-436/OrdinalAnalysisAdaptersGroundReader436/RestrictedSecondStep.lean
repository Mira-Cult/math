import OrdinalAnalysisAdaptersGroundReader436.RestrictedEqIfGraph
import OrdinalAnalysisAdaptersGroundReader436.RestrictedTriangleGraph
/-! Actual component graphs of the ring-diagonal successor selector. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace Ground.Tuple.Edge.SecondStep
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.Context (graph)
open L2Logic.ACA0.PRWellFoundedness
open Aperture.Code Aperture.Bridge
open PALogic.Spec.PA (Term)
open TraceArithmetic (assumeF obtainEx)
open EqIfGraph
def H := triangleFormula (.succ (v 2)) (v 5)

private theorem triUnique {Γ : List Form} {i x y : Term}
    (hx : D Γ (triangleFormula i x)) (hy : D Γ (triangleFormula i y)) :
    D Γ (.eq x y) := doubleInject (eqTrans hx (eqSymm hy))

private def frame (k x : Nat) := if x=12 then k else if x=13 then k-1 else
  if x=14 then k+1 else if x≥15 then x+k-13 else x
private theorem frameInject {k : Nat} (hk : 15≤k) : Function.Injective (frame k) := by
  intro x y h
  by_cases hx12 : x=12 <;> by_cases hy12 : y=12 <;>
    by_cases hx13 : x=13 <;> by_cases hy13 : y=13 <;>
    by_cases hx14 : x=14 <;> by_cases hy14 : y=14 <;>
    by_cases hx15 : x≥15 <;> by_cases hy15 : y≥15 <;>
    simp [frame,hx12,hy12,hx13,hy13,hx14,hy14,hx15,hy15] at h <;> omega

private theorem tri22 : Derives false (.imp (graph triangle (fun _=>v 23) (v 22))
    (triangleFormula (v 23) (v 22))) :=
  L2Logic.RCA0.Rename.derives (frame 22) (frameInject (by decide)) TriangleGraph.actualTriangleLaw

private theorem tri24 : Derives false (.imp (graph triangle (fun _=>v 25) (v 24))
    (triangleFormula (v 25) (v 24))) :=
  L2Logic.RCA0.Rename.derives (frame 24) (frameInject (by decide)) TriangleGraph.actualTriangleLaw

private theorem triInput {Γ : List Form} {i x : Term}
    (e : D Γ (.eq i (.succ (v 2)))) (r : D Γ (triangleFormula i x)) :
    D Γ (triangleFormula (.succ (v 2)) x) :=
  eqTrans r (congrMul e (congrSucc e))

private def triP : PR 2 := one triangle (inc (.proj 0))

private theorem triRead22 : Read H triP 22 (v 5) := by
  unfold Read
  change D [] _
  apply assumeF
  intro _
  apply assumeF
  intro gg
  change D ([H]++[value triP 22]) (.eq (v 22) (v 5))
  apply obtainEx gg (by decide) (by decide)
  intro row
  have tri := mp (lift tri22) (right row)
  apply obtainEx (left row) (by decide) (by decide)
  intro step
  have e := eqSymm (eqTrans (congrSucc (left step)) (right step))
  exact triUnique (triInput e (more _ tri)) (hyp (by simp [H]))

private theorem triRead24 : Read H triP 24 (v 5) := by
  unfold Read
  change D [] _
  apply assumeF
  intro _
  apply assumeF
  intro gg
  apply obtainEx gg (by decide) (by decide)
  intro row
  have tri := mp (lift tri24) (right row)
  apply obtainEx (left row) (by decide) (by decide)
  intro step
  have e := eqSymm (eqTrans (congrSucc (left step)) (right step))
  exact triUnique (triInput e (more _ tri)) (hyp (by simp [H]))

private theorem incB : Read H (inc (.proj 1)) 23 (.succ (v 1)) := by
  unfold Read
  change D [] _
  apply assumeF
  intro _
  apply assumeF
  intro gg
  apply obtainEx gg (by decide) (by decide)
  intro row
  exact eqSymm (eqTrans (congrSucc (left row)) (right row))

private theorem zeroRead : Read H .zero 21 .zero := by
  unfold Read
  change D [] _
  apply assumeF
  intro _
  apply assumeF
  intro a
  exact eqSymm a

private theorem incA : Read H (inc (.proj 0)) 22 (.succ (v 2)) := by
  unfold Read
  change D [] _
  apply assumeF
  intro _
  apply assumeF
  intro gg
  apply obtainEx gg (by decide) (by decide)
  intro row
  exact eqSymm (eqTrans (congrSucc (left row)) (right row))

def secondStepProgram : PR 2 := eqIf triP (inc (.proj 1)) .zero (inc (.proj 0))

/-- Exact actual second-decoder step graph under its supplied arithmetic
triangle equation, in the original restricted source calculus. -/
theorem secondStepCanonical : Derives false (.imp H
    (.imp (value secondStepProgram 19) (EqIfSpec (v 5) (.succ (v 1)) .zero (.succ (v 2))))) :=
  eqIf19 (by intro x h; change x ∈ [5,5,2,2] at h; simp at h; omega)
    (by intro x h; simp [Term.vars] at h; omega)
    (by intro x h; simp [Term.vars] at h; omega)
    (by intro x h; simp [Term.vars] at h)
    (by intro x h; simp [Term.vars] at h; omega)
    triRead22 triRead24 incB zeroRead incA

#print axioms secondStepCanonical
end Ground.Tuple.Edge.SecondStep
