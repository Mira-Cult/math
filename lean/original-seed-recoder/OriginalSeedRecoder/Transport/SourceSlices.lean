import OriginalSeedRecoder.Transport.SourceRoot
import OriginalSeedRecoder.Transport.SourceEmitStructural
import OriginalSeedRecoder.Transport.SourceEmitLogical
import OriginalSeedRecoder.Transport.SourceEmitQuant
import OriginalSeedRecoder.Transport.SourceEmitSchema
import OriginalSeedRecoder.Transport.SourceTransportQuote

/-! The three expressions in a local packet slice read one and the same
    stack frame. Inherited requests see the rule arguments (c h p q) and
    the eight request fields; the join sees two further child packets first. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]


def inherited (f : E → E → E → E → E → E → E → E → E → E → E → E → E) : E :=
  readReq (f (F (G sym)) (F (G (F sym))) (F (G (G (F sym)))) (G (G (G (F sym)))))
    (G (G sym))

def joint (f : E → E → E → E → E → E → E → E → E → E → E → E → E → E → E) : E :=
  let z := F sym
  readReq (f (F (G sym)) (G (G sym)) (F (G z))
    (F (G (F z))) (F (G (G (F z)))) (G (G (G (F z))))) (G (G z))

theorem restrictL {c p l r : M} (a : pairN l r = P (Checker.infer c p)) :
    Checker.L (Checker.infer c p) = l := by rw [Checker.L,←a,fstPair]

theorem restrictR {c p l r : M} (a : pairN l r = P (Checker.infer c p)) :
    Checker.R (Checker.infer c p) = r := by rw [Checker.R,←a,sndPair]

theorem sliceOutput {l r x : M} (a : pairN l r = P x) :
    Checker.L x = l ∧ Checker.R x = r := by
  simp only [Checker.L,Checker.R,←a,fstPair,sndPair,and_self]

end Aperture.PRA.Finite.Expr.Plain
