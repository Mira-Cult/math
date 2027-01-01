import OrdinalAnalysisAdaptersGroundReader436.RestrictedSecondGraph
import OrdinalAnalysisAdaptersGroundReader436.RestrictedTupleContinuation

/-! Actual new/old code last-coordinate reads for the tuple lexicographic
comparator. Both checkers accept the literal restricted source proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace Ground.Tuple.Edge
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.Context (graph)
open L2Logic.ACA0.PRWellFoundedness
open L2Logic.CodedOmega (pairFormula)
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA (Term)
open TraceArithmetic (assumeF obtainEx safe)
open SecondInvariant (Has unpack)

private def lastFrame (x : Nat) := if x=12 then 16 else if x=13 then 15 else
  if x=14 then 17 else if x≥15 then x+3 else x
private theorem lastFrameInject : Function.Injective lastFrame := by
  intro x y h
  by_cases hx12 : x=12 <;> by_cases hy12 : y=12 <;>
    by_cases hx13 : x=13 <;> by_cases hy13 : y=13 <;>
    by_cases hx14 : x=14 <;> by_cases hy14 : y=14 <;>
    by_cases hx15 : x≥15 <;> by_cases hy15 : y≥15 <;>
    simp [lastFrame,hx12,hy12,hx13,hy13,hx14,hy14,hx15,hy15] at h <;> omega

private theorem lastGraph : Derives false (.imp (graph second (fun _=>v 17) (v 16))
    (Has (v 17) (v 16))) :=
  L2Logic.RCA0.Rename.derives lastFrame lastFrameInject SecondGraph.actualSecondLaw

theorem actualSecondY : SecondYReads := by
  unfold SecondYReads
  change D [] _
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro row
  have h := mp (lift lastGraph) (right row)
  have read := TraceArithmetic.replace (eqSymm (left row)) (Has (v 99) (v 16))
    (safe rfl) (safe rfl) h
  apply obtainEx (unpack read) (by decide) (by decide)
  intro e
  exact ex0Intro (s:=v 8) (safe rfl) (right e)

theorem actualSecondX : Derives false (.imp oldPair
    (.imp (value lastX 17) (.eq (v 17) (v 7)))) :=
  secondXFromSecondY actualSecondY

#print axioms actualSecondY
#print axioms actualSecondX
end Ground.Tuple.Edge
