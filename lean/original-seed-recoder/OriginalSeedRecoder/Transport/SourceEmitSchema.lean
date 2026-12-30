import OriginalSeedRecoder.Transport.SourceTransport
import OriginalSeedRecoder.Transport.SourceEmitRow

/-! Local emitter equations at literal proof tags 24–29. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk

theorem emit24 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 24) d p q) =
    feedN (frontN l b) (compreN v (F d) (G d) n l) := by
  source_emit_row d p q

theorem emit25 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 25) d p q) =
    feedN (frontN l b) extN := by
  source_emit_row d p q

theorem emit26 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 26) d p q) =
    feedN (frontN l b) (indN v) := by
  source_emit_row d p q

theorem emit27 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 27) d p q) =
    feedN (frontN l b) (reflN (F d) l) := by
  source_emit_row d p q

theorem emit28 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 28) d p q) =
    feedN (frontN l b) (substN v (F d) (G (G (G d))) n l (head a) (slot O a)) := by
  source_emit_row d p q

theorem emit29 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 29) d p q) =
    feedN (frontN l b) (arithN l d) := by
  source_emit_row d p q

#print axioms emit29
end Aperture.PRA.Finite.Expr.Plain
