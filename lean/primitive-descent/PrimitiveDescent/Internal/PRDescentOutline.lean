import PrimitiveDescent.Internal.PRDescentDiagram
import PrimitiveDescent.Internal.PRDescentDescriptor

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source

def outline : Diagram where
  atom :=
    let t := left (left arg)
    let a := left (right (left arg))
    (eqIf t (constant 0) botD
      (eqIf t (constant 1) (eqD a)
      (memD a)))
  shift := right arg
  close :=
    let t := left arg
    let x := left (right arg)
    let y := right (right arg)
    (eqIf t (constant 3) (negD y)
      (eqIf t (constant 4) (impD x y)
      (eqIf t (constant 5) (andD x y)
      (eqIf t (constant 6) (orD x y)
      (eqIf t (constant 7) (allD x y)
      (exD x y))))))

theorem outlineOK (g : Nat) :
    outline.Valid (fun _ : Unit => 0) (fun e _ => e) (fun _ => desc g) where
  shift := by intros; simp only [outline,clock_code]
  onBot := by
    intro e
    simp (config := {decide:=true}) only [outline,form,clock_code]
    exact botDSpec g _
  onEq := by
    intro e t x y
    simp (config := {decide:=true}) only [outline,form,clock_code]
    apply eqDSpec <;> simp only [clock_code]
  onMem := by
    intro e t x y
    simp (config := {decide:=true}) only [outline,form,clock_code]
    apply memDSpec <;> simp only [clock_code]
  onNeg := by
    intro e a
    simp (config := {decide:=true}) only [outline,requestCode,clock_code]
    apply negDSpec <;> simp only [clock_code]
  onImp := by
    intro e a b
    simp (config := {decide:=true}) only [outline,requestCode,clock_code]
    apply impDSpec <;> simp only [clock_code]
  onAnd := by
    intro e a b
    simp (config := {decide:=true}) only [outline,requestCode,clock_code]
    apply andDSpec <;> simp only [clock_code]
  onOr := by
    intro e a b
    simp (config := {decide:=true}) only [outline,requestCode,clock_code]
    apply orDSpec <;> simp only [clock_code]
  onAll := by
    intro e t a
    simp (config := {decide:=true}) only [outline,requestCode,clock_code]
    apply allDSpec <;> simp only [clock_code]
  onEx := by
    intro e t a
    simp (config := {decide:=true}) only [outline,requestCode,clock_code]
    apply exDSpec <;> simp only [clock_code]

def describe (x : E) := outline.read (constant 0) x
theorem describeSpec (g : Nat) {x : E} {z : Nat} {a : Fm} (h : unary x z = form a) :
    unary (describe x) z = desc g a :=
  (outlineOK g).spec (e:=()) (Aperture.Code.constEq 0 z) h

theorem stabSpec (g : Nat) {x : E} {z : Nat} {a : Fm} (h : unary x z = form a) :
    Closed (g:=g) (right (describe x)) z (Source.stability a) :=
  stableClosed (describeSpec g h)

theorem depthSpec {x : E} {z : Nat} {a : Fm} (h : unary x z = form a) :
    unary (left (describe x)) z = Syntax.depth a := depthOf (describeSpec 0 h)

#print axioms describeSpec

end Aperture.Graded.PrimitiveDescent.Walk