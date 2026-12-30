import OriginalSeedRecoder.Transport.OmegaCardInd
import OriginalSeedRecoder.Transport.ZeroFields
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (flip gapAt linkAt liftAt pin eqv eqvHit eqvMiss less)
open BoolCode
variable {M : Type} [Ops M] [Model M]

/-! Instantiation of the two channels of the checked finite static
judgment. The only fields are closed, literal PR symbols. -/
def actual : Channels where
  move := movingN (F sym) (F (G sym)) (F (G (G sym)))
    (F (G (G (G sym)))) (G (G (G (G sym))))
  wire := cardN (F sym) (F (G sym)) (F (G (G sym)))
    (F (G (G (G sym)))) (F (G (G (G (G sym))))) (G (G (G (G (G sym)))))

theorem actualMoveN (h m r x y : M) : actual.mvN h m r x y = movingN h m r x y := by
  simp only [actual,Channels.mvN,omega_quote,fstPair,sndPair]

theorem actualWireN (d w z r x y : M) : actual.wrN d w z r x y = cardN d w z r x y := by
  simp only [actual,Channels.wrN,omega_quote,fstPair,sndPair]

theorem actualMoves {h m r x y : M} : actual.Moves h m r x y ↔ moving h m r x y := by
  rw [Channels.Moves,actualMoveN];rfl

theorem actualWires {d w z r x y : M} : actual.Wires d w z r x y ↔ card d w z r x y := by
  rw [Channels.Wires,actualWireN];rfl

theorem actualPreserves (M : Type) [Ops M] [Model M] : Preserves actual M where
  move m i a := actualMoves.mpr (movingPlug (actualMoves.mp m) i a)
  wire k i a := actualWires.mpr (cardPlug (actualWires.mp k) i a)

theorem actualCertificateBounds {d w z r x y : M} (k : actual.Wires d w z r x y) :
    valid x ∧ valid y ∧ height x ≤ₚ d ∧ height y ≤ₚ d :=
  cardBound (actualWires.mp k)

def W : PR 1 := wellWireN (F sym) (G sym)
theorem WE (g w : M) : at1 W (pairN g w) = wellWireN g w := by
  simp only [W,omega_quote,fstPair,sndPair]
theorem WIff {g w : M} : at1 W (pairN g w) = O ↔ wellWire g w := by
  rw [WE];rfl

#print axioms actualPreserves
#print axioms actualCertificateBounds
end Aperture.PRA.Finite.Expr
