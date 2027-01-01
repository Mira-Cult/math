import GradedClocks.ClosedOpening.BoardRawProjection
import GradedClocks.ClosedOpening.BoardClockRank
import GradedClocks.ClosedOpening.Admission
import GradedClocks.ClosedOpening.TypedFactor
import GradedClocks.ClosedOpening.RawCompatibility
import GradedClocks.ClosedOpening.StaticObservationExact
import GradedClocks.ArrowFloor.Rule

/-! Online closed-interface restriction of the actual graded physical clock. -/

/-- The zero-level constituent is exactly the current public ArrowFloor
rule, not a parallel evaluator or a new arrow-only restriction. -/
theorem Aperture.Arrow.boardEqArrowFloor (d : Nat) :
    Aperture.Arrow.board d = Aperture.Graded.ArrowFloor.arrowClock d := by
  have hsel : Aperture.Arrow.select =
      (fun p l a => if p != 0 && decide (3≤a%5) then
        Aperture.Graded.Action.pick l else
          (Aperture.Graded.clock 0 d).select p l a) := by
    funext p l a
    cases p with
    | zero => rfl
    | succ p =>
      rcases show a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 by omega with h|h|h|h|h <;>
        simp [Aperture.Arrow.select,Aperture.Graded.clock,h]
  simp [Aperture.Arrow.board,Aperture.Graded.ArrowFloor.arrowClock,hsel]

#print axioms Aperture.Arrow.boardEqArrowFloor

