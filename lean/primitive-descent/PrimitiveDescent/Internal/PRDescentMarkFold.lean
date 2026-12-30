import PrimitiveDescent.Internal.PRDescentWiring
import PrimitiveDescent.Internal.PRDescentDiagram

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source

def occ (G t i x : E) := chooseZero (chosen t i x) blank (hitW G t)
theorem occSpec {G t i x : E} {z k : Nat} {s : SortTy} {v : Tm}
    (a : unary G z = g) (b : unary t z = s.level)
    (c : unary i z = k) (d : unary x z = term v) :
    unary (occ G t i x) z = wire (Source.occ g s k v) := by
  rw [occ,Aperture.Code.zeroEq,chosenSpec b c d,Source.occ]
  cases Source.chosen s k v
  · exact blankSpec (g:=g) z
  · exact hitWSpec a b

def marking : Diagram where
  atom :=
    let t := left (left arg)
    let z := left (right (left arg))
    let terms := right (right (left arg))
    let a := right arg
    let f := occ (left a) (left (right a)) (right (right a))
    let u := f (left terms)
    let v := f (right terms)
    (eqIf t (constant 0) blank
      (eqIf t (constant 1) (equalW z u v)
      (memberW z u v)))
  shift :=
    let a := right arg
    let i := left (right a)
    pair (left a) (pair i (incAt i (left arg) (right (right a))))
  close :=
    let t := left arg
    let x := left (right arg)
    let y := right (right arg)
    (eqIf t (constant 3) (notW y)
      (eqIf t (constant 4) (arr x y)
      (eqIf t (constant 5) (andW x y)
      (eqIf t (constant 6) (orW x y)
      (eqIf t (constant 7) (quantW x y)
      (notW (quantW x (notW y))))))))

abbrev Paint := Nat × SortTy × Nat
def paint (p : Paint) := encode p.1 (encode p.2.1.level p.2.2)
def cross (p : Paint) (s : SortTy) : Paint :=
  (p.1,p.2.1,under p.2.1 s p.2.2)
def marked (p : Paint) (a : Fm) := wire (Source.mark p.1 p.2.1 p.2.2 a)

theorem markingOK : marking.Valid paint cross marked where
  shift := by
    rintro ⟨G,t,i⟩ s
    simp only [marking,paint,cross,clock_code]
    congr 2
    apply incSpec <;> simp only [clock_code]
  onBot := by
    rintro ⟨G,t',i⟩
    simp (config := {decide:=true}) only [marking,form,clock_code]
    simp only [marked,Source.mark]
    exact blankSpec _

  onEq := by
    rintro ⟨G,t',i⟩ t x y
    simp (config := {decide:=true}) only [marking,form,clock_code]
    simp only [marked,Source.mark]
    apply equalSpec
    case' h => apply occSpec
    case' k => apply occSpec
    all_goals simp only [paint,clock_code]
  onMem := by
    rintro ⟨G,t',i⟩ t x y
    simp (config := {decide:=true}) only [marking,form,clock_code]
    simp only [marked,Source.mark]
    apply memberSpec
    case' h => apply occSpec
    case' k => apply occSpec
    all_goals simp only [paint,clock_code]
  onNeg := by
    rintro ⟨G,t',i⟩ a
    simp (config := {decide:=true}) only [marking,requestCode,clock_code]
    simp only [marked,Source.mark]
    apply notWSpec
    all_goals simp only [clock_code]
  onImp := by
    rintro ⟨G,t',i⟩ a b
    simp (config := {decide:=true}) only [marking,requestCode,clock_code]
    simp only [marked,Source.mark]
    apply arrSpec
    all_goals simp only [clock_code]
  onAnd := by
    rintro ⟨G,t',i⟩ a b
    simp (config := {decide:=true}) only [marking,requestCode,clock_code]
    simp only [marked,Source.mark]
    apply andWSpec
    all_goals simp only [clock_code]
  onOr := by
    rintro ⟨G,t',i⟩ a b
    simp (config := {decide:=true}) only [marking,requestCode,clock_code]
    simp only [marked,Source.mark]
    apply orWSpec
    all_goals simp only [clock_code]
  onAll := by
    rintro ⟨G,t',i⟩ t a
    simp (config := {decide:=true}) only [marking,requestCode,clock_code]
    simp only [marked,cross,Source.mark]
    apply quantWSpec
    all_goals simp only [clock_code]
  onEx := by
    rintro ⟨G,t',i⟩ t a
    simp (config := {decide:=true}) only [marking,requestCode,clock_code]
    simp only [marked,cross,Source.mark]
    apply notWSpec; apply quantWSpec; case' h => apply notWSpec
    all_goals simp only [clock_code]

def markW (G t i x : E) := marking.read (pair G (pair t i)) x
theorem markWSpec {G t i x : E} {z k : Nat} {s : SortTy} {v : Fm}
    (a : unary G z = g) (b : unary t z = s.level)
    (c : unary i z = k) (d : unary x z = form v) :
    unary (markW G t i x) z = wire (Source.mark g s k v) :=
  markingOK.spec (e:=(g,s,k)) (by simp only [paint,clock_code,a,b,c]) d

#print axioms markWSpec

end Aperture.Graded.PrimitiveDescent.Walk