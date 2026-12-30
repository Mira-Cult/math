import PrimitiveDescent.Internal.PRDescentTick
import GradedClocks.Internal.ApertureWidthCode

/-! No root at a fixed grade. Bypass Widths.compareAt, which would
    pass through the semantic interpretation of the history order. -/
namespace Aperture.Graded.PrimitiveDescent
open Aperture.Bridge Aperture.Batch Aperture.Levels Aperture.Levels.Widths
variable {g d : Nat}

theorem bareDown {v w : KB.Word} (a : Progress g d v w) :
    test (bare g) (encode d (KB.pack v)) (encode d (KB.pack w)) = 1 := by
  have h (u v : Nat) : test (bare g) u v =
      if (decode u).1 < (decode v).1 then 1 else if (decode u).1 = (decode v).1 then
        test (Wide.program g) (u+1) (v+1) else 0 := by
    unfold test bare Widths.fork Omega.along
    rw [Aperture.Code.runLt,Aperture.Code.runEq,Omega.keyCode,Omega.keyCode,
      Aperture.Code.runTwo,Aperture.Code.runInc,Aperture.Code.runOne,Aperture.Code.runOne]
    rfl
  rw [h]
  simp only [decoded,Nat.lt_irrefl,ite_false,ite_true]
  exact headerDown a

def fixedStage (b : Raw.Body g d) (n : Nat) := encode d (stage b n)

theorem fixedTick (b : Raw.Body g d) (n : Nat) (h : Ready b Graded.start (n+1)) :
    test (bare g) (fixedStage b (n+1)) (fixedStage b n) = 1 :=
  bareDown (advances b n h)

#print axioms fixedTick
end Aperture.Graded.PrimitiveDescent
