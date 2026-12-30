import OriginalSeedRecoder.Transport.SourceEmitRow

/-! Local emitter equations at literal proof tags 10–19. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk

theorem emit10 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 10) d p q) =
    emitN v n (tail a) (consN (head a) b) l p := by
  source_emit_row d p q

theorem emit11 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 11) d p q) =
    feedN (frontN l b) (bindN (emitN v n (consN l a) (tail b) (S l) p)) := by
  source_emit_row d p q

theorem emit12 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 12) d p q) =
    feedN (bindN (emitN v n (tail a) (consN l b) (S l) p))
      (bindN (feedN (bindN (emitN v n (consN (S l) (tail a)) b (S (S l)) q))
        (feedN (frontN (S l) a) (varN Z)))) := by
  source_emit_row d p q

theorem emit13 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 13) d p q) =
    feedN (frontN l b) (bindN (feedN (G (head (G (G (rowN p)))))
      (bindN (emitN v n (consN l a) (consN (S l) (tail b)) (S (S l)) p)))) := by
  source_emit_row d p q

theorem emit14 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 14) d p q) =
    feedN (frontN l a) (bindN (bindN (emitN v n (consN l (tail a)) b (S (S l)) p))) := by
  source_emit_row d p q

theorem emit15 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 15) d p q) =
    feedN (frontN l a) (bindN (bindN (emitN v n (consN (S l) (tail a)) b (S (S l)) p))) := by
  source_emit_row d p q

theorem emit16 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 16) d p q) =
    feedN (frontN l b) (bindN (feedN
      (bindN (emitN v n a (consN (S l) (tail b)) (S (S l)) p))
      (bindN (feedN (bindN (emitN v n a (consN (S (S l)) (tail b)) (S (S (S l))) q))
        (bindN (feedN (feedN (varN (lit 2)) (varN O)) (varN Z))))))) := by
  source_emit_row d p q

theorem emit17 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 17) d p q) =
    feedN (feedN (frontN l a) (bindN (emitN v n (consN l (tail a)) b (S l) p)))
      (bindN (emitN v n (consN l (tail a)) b (S l) q)) := by
  source_emit_row d p q

theorem emit18 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 18) d p q) =
    feedN (frontN l b) (bindN (bindN (emitN v n a (consN l (tail b)) (S (S l)) p))) := by
  source_emit_row d p q

theorem emit19 (v n a b l d p q : M) :
    emitN v n a b l (nodeN (lit 19) d p q) =
    feedN (frontN l b) (bindN (bindN (emitN v n a (consN (S l) (tail b)) (S (S l)) p))) := by
  source_emit_row d p q

#print axioms emit19
end Aperture.PRA.Finite.Expr.Plain
