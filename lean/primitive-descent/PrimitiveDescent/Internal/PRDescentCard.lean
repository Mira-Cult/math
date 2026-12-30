import PrimitiveDescent.Internal.PRDescentConstruct

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

/-- The stencil traverser. Register = (age,stencil).
    Unary or first child, then second child with first value in hand. -/
def printWire : Machine where
  enter :=
    let d := left arg
    let a := right (right arg)
    let t := left a
    let v := right a
    ltIf t (constant 2) (out (pair d a))
      (eqIf t (constant 2)
        (ask (pair (one pred d) (left v)) (pair (constant 1) (pair d (right v))))
        (ask (pair (one pred d) v) (pair (constant 0) d)))
  back :=
    let t := left (left arg)
    let a := right (left arg)
    let v := right arg
    chooseZero t (out (pair a (pair (constant 3) v)))
      (eqIf t (constant 1) (ask (pair (one pred (left a)) (right a))
        (pair (constant 2) (pair (left a) v)))
        (out (pair (left a) (pair (constant 2) (pair (right a) v)))))

theorem wireWalk (w : Wire g) (d : Nat) :
    Eval printWire (encode d (wire w)) (Encoded.card d w) (fuel (wire w)) := by
  induction w generalizing d with
  | blank | hit =>
    apply leaf
    simp (config := { decide := true }) only [printWire,clock_code,decoded,wire,Encoded.card,ite_true]
  | pair u ih =>
    refine single (k:=encode 0 d) ?_ (ih (d-1)) ?_ ?_
    · simp (config := { decide := true }) only [printWire,clock_code,decoded,wire,ite_false]
    · simp only [printWire,clock_code,decoded,Encoded.card,ite_true]
    · rw [wire];simp only [fuel,spare];omega
  | arr u v i j =>
    refine both (k:=encode 1 (encode d (wire v))) (l:=encode 2 (encode d (Encoded.card (d-1) u)))
      ?_ (i (d-1)) ?_ (j (d-1)) ?_ ?_
    · simp (config := { decide := true }) only [printWire,clock_code,decoded,wire,ite_false,ite_true]
    · simp (config := { decide := true }) only [printWire,clock_code,decoded,ite_false,ite_true]
    · simp (config := { decide := true }) only [printWire,clock_code,decoded,Encoded.card,ite_false]
    · rw [wire];simp only [fuel,spare];omega

def writeWire (d w : E) := run printWire (four w) (pair d w)

theorem writeWireSpec {d w : E} {s i : Nat} {u : Wire g}
    (h : unary d s = i) (k : unary w s = wire u) :
    unary (writeWire d w) s = Encoded.card i u :=
  runSpec (wireWalk u i) (by simp only [clock_code,k]) (by simp only [clock_code,h,k])

#print axioms writeWireSpec

end Aperture.Graded.PrimitiveDescent.Walk