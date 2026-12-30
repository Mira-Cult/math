import OriginalSeedRecoder.Transport.SourceGood
import OriginalSeedRecoder.Transport.SourceEndpoint

/-! Specialization at a name introduced by the surrounding binder.
    The gap and freshness checks are part of the actual moving channel. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]


variable {v d D g w p a x : M}
theorem Proves.replayOne (h : Proves nativeB v d D g w p (uni (ageShift O a)))
    (n : machine.normal x) (k : height a ≤ₚ d) (u : valid a) :
    Proves nativeB v d D g (repeatAt (opened a x) x w) (replayN p) (opened a x) := by
  apply Proves.move h n
  apply actualMoves.mpr
  have m := movingFlip (movingGap (z:=O) u k)
  rw [Exec.flip,condZ] at m
  exact movingPlug m Z x

#print axioms Proves.replayOne
end Aperture.PRA.Finite.Expr.Plain
