import FiniteOrderAnalysis.Internal.ApertureDiagramStandard
import PrimitiveDescent.Internal.PRDescentSymbols
namespace StockProvability.NumeralCode
open Z3Source Aperture.Bridge Aperture.Names
open Aperture.Graded.PrimitiveDescent
open Aperture.Code (E unary constant pair)
def numeralCode : PR 1 := .recN (constant (Aperture.Batch.encode 1 0))
  (pair (constant 2) (.proj 0))

theorem numeralCodeExact (n : Nat) :
    unary numeralCode n = Walk.num (Aperture.Names.numeral n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (pair (constant 2) (.proj 0) : PR 2).eval
      (cons (unary numeralCode n) (cons n Fin.elim0)) = _
    rw [Aperture.Code.runPair,Aperture.Code.runConstant,ih]
    rfl

#print axioms numeralCodeExact
end StockProvability.NumeralCode
