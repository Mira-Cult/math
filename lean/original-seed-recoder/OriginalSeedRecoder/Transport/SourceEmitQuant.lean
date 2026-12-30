import OriginalSeedRecoder.Transport.SourceEmitRow

/-! Local emitter equations at literal proof tags 20–23. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk

theorem emit20 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 20) d p q) =
    feedN (bindN (emitN v n (consN l (tail a)) b (S l) p))
      (applyN v n l (G (G d)) (frontN l a) (markN v (F d) Z (F (G d)))) := by
  source_emit_row d p q

theorem emit21 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 21) d p q) =
    feedN (frontN l b) (bindN (feedN (G (descN (F (G d))))
      (bindN (emitN v (newNN (F d) l n) a (consN (newLN (F d) l) (tail b))
        (S (newLN (F d) l)) p)))) := by
  source_emit_row d p q

theorem emit22 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 22) d p q) =
    feedN (frontN l b) (bindN (feedN
      (bindN (emitN v n a (consN (S l) (tail b)) (S (S l)) p))
      (applyN v n (S l) (G (G d)) (varN Z) (noWire (markN v (F d) Z (F (G d))))))) := by
  source_emit_row d p q

theorem emit23 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 23) d p q) =
    feedN (frontN l a) (bindN (bindN (emitN v (newNN (F d) l n)
      (consN (newLN (F d) l) (tail a)) b (S (newLN (F d) l)) p))) := by
  source_emit_row d p q

#print axioms emit23
end Aperture.PRA.Finite.Expr.Plain
