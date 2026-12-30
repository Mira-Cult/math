import PrimitiveDescent.Internal.PRDescentMarks
import PrimitiveDescent.Internal.PRDescentConstruct

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
variable {s : Nat} {x y z : E} {u v : Wire g} {t : SortTy}

def notW (x : E) := arr x blank
def doubleW (x : E) := notW (notW x)
def andW (x y : E) := notW (arr x (notW y))
def orW (x y : E) := arr (notW x) (arr (notW y) blank)
def bothW (x y : E) := andW (arr x y) (arr y x)
def quantW (t x : E) := chooseZero t (arr blank x) (box x)

theorem notWSpec (h : unary x s = wire u) : unary (notW x) s = wire (Source.neg u) :=
  arrSpec h (blankSpec _)
theorem doubleWSpec (h : unary x s = wire u) : unary (doubleW x) s = wire (Source.j u) :=
  notWSpec (notWSpec h)
theorem andWSpec (h : unary x s = wire u) (k : unary y s = wire v) :
    unary (andW x y) s = wire (Source.conj u v) :=
  notWSpec (arrSpec h (notWSpec k))
theorem orWSpec (h : unary x s = wire u) (k : unary y s = wire v) :
    unary (orW x y) s = wire (Source.disj u v) :=
  arrSpec (notWSpec h) (arrSpec (notWSpec k) (blankSpec _))
theorem bothWSpec (h : unary x s = wire u) (k : unary y s = wire v) :
    unary (bothW x y) s = wire (Source.iffW u v) :=
  andWSpec (arrSpec h k) (arrSpec k h)
theorem quantWSpec (e : unary z s = t.level) (h : unary x s = wire u) :
    unary (quantW z x) s = wire (Source.allW t u) := by
  cases t with
  | nat =>
    rw [quantW,Aperture.Code.zeroEq,e,SortTy.level,ite_eq_left rfl]
    exact arrSpec (blankSpec _) h
  | set t =>
    rw [quantW,Aperture.Code.zeroEq,e,SortTy.level,ite_eq_right (Nat.succ_ne_zero _)]
    exact boxSpec h

def expand (t a b y : E) := box (arr (quantW t (bothW a b)) (doubleW y))

theorem expandSpec {a b : E} (e : unary z s = t.level)
    (h : unary a s = wire (g:=g) (Source.member t .blank u))
    (k : unary b s = wire (g:=g) (Source.member t .blank .blank))
    (l : unary y s = wire v) : unary (expand z a b y) s = wire (Source.member (.set t) u v) := by
  rw [Source.member]
  exact boxSpec (arrSpec (quantWSpec e (bothWSpec h k)) (doubleWSpec l))

/-- A shared pair of previous-sort stencils suffices. This is an ordinary
    iteration over the sort index; it is not a recursive call on generated data. -/
def grow : E :=
  let z := left arg
  let x := left (right arg)
  let b := right (right arg)
  pair (inc z) (pair x (pair (expand z (right b) (right b) x)
    (expand z (right b) (right b) blank)))

def roots (t : SortTy) (u : Wire g) := encode t.level (encode (wire u)
  (encode (wire (Source.member t .blank u)) (wire (g:=g) (Source.member t .blank .blank))))

theorem growSpec (t : SortTy) (u : Wire g) : unary grow (roots t u) = roots (.set t) u := by
  let s := roots t u
  have hz : unary (left arg) s = t.level := by simp only [s,roots,clock_code]
  have hx : unary (left (right arg)) s = wire u := by simp only [s,roots,clock_code]
  have hb : unary (right (right (right arg))) s = wire (g:=g) (Source.member t .blank .blank) := by
    simp only [s,roots,clock_code]
  change unary grow s = _
  rw [grow,Aperture.Code.pairEq,Aperture.Code.incEq,hz,Aperture.Code.pairEq,hx,Aperture.Code.pairEq,
    expandSpec hz hb hb hx,expandSpec hz hb hb (blankSpec _)]
  rfl

end Aperture.Graded.PrimitiveDescent.Walk