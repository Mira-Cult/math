import PrimitiveDescent.Internal.PRDescentSink
import PrimitiveDescent.Internal.PRDescentDiagram

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source

def sinker : Diagram where
  atom := eqIf (left (left arg)) (constant 1)
    (chosen (left (right arg)) (right (right arg))
      (left (right (right (left arg))))) (constant 0)
  shift := right arg
  close :=
    let t := left arg
    (eqIf t (constant 3) (constant 1)
      (eqIf t (constant 4) (inc (right (right arg)))
      (eqIf t (constant 5) (constant 1)
      (eqIf t (constant 6) (constant 2)
      (eqIf t (constant 7) (constant 0)
      (constant 1))))))

def sinkKey (p : SortTy × Nat) := encode p.1.level p.2
def sinkNat (p : SortTy × Nat) (a : Fm) := Source.sink p.1 p.2 a

theorem sinkOK : sinker.Valid sinkKey (fun e _ => e) sinkNat where
  shift := by intros; simp only [sinker,clock_code]
  onBot := by
    intro e
    simp (config := {decide:=true}) only [sinker,form,clock_code,sinkNat,Source.sink]
  onEq := by
    intro e t x y
    simp (config := {decide:=true}) only [sinker,form,clock_code]
    change _ = Aperture.Code.bit (Source.chosen e.1 e.2 x)
    apply chosenSpec <;> simp only [clock_code,sinkKey]
  onMem := by
    intro e t x y
    simp (config := {decide:=true}) only [sinker,form,clock_code,sinkNat,Source.sink]
  onNeg := by
    intro e a
    simp (config := {decide:=true}) only [sinker,requestCode,clock_code,sinkNat,Source.sink]
  onImp := by
    intro e a b
    simp (config := {decide:=true}) only [sinker,requestCode,clock_code,sinkNat,Source.sink]
    omega
  onAnd := by
    intro e a b
    simp (config := {decide:=true}) only [sinker,requestCode,clock_code,sinkNat,Source.sink]
  onOr := by
    intro e a b
    simp (config := {decide:=true}) only [sinker,requestCode,clock_code,sinkNat,Source.sink]
  onAll := by
    intro e t a
    simp (config := {decide:=true}) only [sinker,requestCode,clock_code,sinkNat,Source.sink]
  onEx := by
    intro e t a
    simp (config := {decide:=true}) only [sinker,requestCode,clock_code,sinkNat,Source.sink]

def delay (t i x : E) := sinker.read (pair t i) x

theorem delaySpec {t i x : E} {z k : Nat} {s : SortTy} {v : Fm}
    (b : unary t z = s.level) (c : unary i z = k) (d : unary x z = form v) :
    unary (delay t i x) z = Source.sink s k v :=
  sinkOK.spec (e:=(s,k)) (by simp only [sinkKey,clock_code,b,c]) d

#print axioms delaySpec

end Aperture.Graded.PrimitiveDescent.Walk