import OriginalSeedRecoder.Transport.SourceEmitRow

/-! Local emitter equations at literal proof tags 1–9. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk

theorem emit1 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 1) d p q) =
    feedN (frontN l b) (frontN l a) := by
  source_emit_row d p q

theorem emit2 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 2) d p q) =
    frontN l a := by
  source_emit_row d p q

theorem emit3 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 3) d p q) =
    emitN v n (tail a) b l p := by
  source_emit_row d p q

theorem emit4 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 4) d p q) =
    emitN v n a (tail b) l p := by
  source_emit_row d p q

theorem emit5 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 5) d p q) =
    emitN v n (consN (head a) a) b l p := by
  source_emit_row d p q

theorem emit6 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 6) d p q) =
    emitN v n a (consN (head b) b) l p := by
  source_emit_row d p q

theorem emit7 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 7) d p q) =
    emitN v n (picked d a) b l p := by
  source_emit_row d p q

theorem emit8 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 8) d p q) =
    emitN v n a (picked d b) l p := by
  source_emit_row d p q

theorem emit9 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 9) d p q) =
    feedN (bindN (emitN v n a (consN l b) (S l) p))
      (bindN (emitN v n (consN l a) b (S l) q)) := by
  source_emit_row d p q

#print axioms emit9
end Aperture.PRA.Finite.Expr.Plain
