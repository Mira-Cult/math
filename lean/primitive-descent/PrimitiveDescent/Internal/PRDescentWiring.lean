import PrimitiveDescent.Internal.PRDescentWires

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
open Aperture.Code (two runTwo iterate loop runIterate)
variable {s : Nat} {x y z G : E} {u v : Wire g} {t : SortTy}

def basis (z x : E) := two (iterate grow) z
  (pair (constant 0) (pair x (pair (doubleW x) (doubleW blank))))

theorem basisSpec (e : unary z s = t.level) (h : unary x s = wire u) :
    unary (basis z x) s = roots t u := by
  let b := pair (constant 0) (pair x (pair (doubleW x) (doubleW blank)))
  have w : unary b s = roots .nat u := by
    unfold b
    rw [Aperture.Code.pairEq,Aperture.Code.constEq,Aperture.Code.pairEq,h,
      Aperture.Code.pairEq,doubleWSpec h,doubleWSpec (blankSpec (g:=g) _)]
    rfl
  have a : unary (basis z x) s = loop (unary grow) (unary z s) (unary b s) :=
    (runTwo _ _ _ _).trans (runIterate _ _ _)
  rw [a,w,e]
  clear a e
  induction t with
  | nat => rfl
  | set t ih => rw [SortTy.level,loop,ih,growSpec]

def rootM (z x : E) := left (right (right (basis z x)))
def rootB (z x : E) := right (right (right (basis z x)))

theorem rootMSpec (e : unary z s = t.level) (h : unary x s = wire u) :
    unary (rootM z x) s = wire (Source.member t .blank u) := by
  simp only [rootM,clock_code,basisSpec e h,roots]
theorem rootBSpec (e : unary z s = t.level) (h : unary x s = wire u) :
    unary (rootB z x) s = wire (g:=g) (Source.member t .blank .blank) := by
  simp only [rootB,clock_code,basisSpec e h,roots]

def memberW (z x y : E) :=
  let b := one pred z
  chooseZero z (doubleW y) (expand b (rootM b x) (rootB b x) y)
def equalW (z x y : E) :=
  let b := one pred z
  chooseZero z blank (quantW b (bothW (rootM b x) (rootM b y)))

theorem memberSpec (e : unary z s = t.level) (h : unary x s = wire u) (k : unary y s = wire v) :
    unary (memberW z x y) s = wire (Source.member t u v) := by
  cases t with
  | nat =>
    rw [memberW,Aperture.Code.zeroEq,e,SortTy.level,ite_eq_left rfl]
    exact doubleWSpec k
  | set t =>
    rw [memberW,Aperture.Code.zeroEq,e,SortTy.level,ite_eq_right (Nat.succ_ne_zero _)]
    have l : unary (one pred z) s = t.level := by simp only [clock_code,e,SortTy.level]
    exact expandSpec l (rootMSpec l h) (rootBSpec l h) k

theorem equalSpec (e : unary z s = t.level) (h : unary x s = wire u) (k : unary y s = wire v) :
    unary (equalW z x y) s = wire (Source.eqW t u v) := by
  cases t with
  | nat =>
    rw [equalW,Aperture.Code.zeroEq,e,SortTy.level,ite_eq_left rfl]
    exact blankSpec _
  | set t =>
    rw [equalW,Aperture.Code.zeroEq,e,SortTy.level,ite_eq_right (Nat.succ_ne_zero _)]
    have l : unary (one pred z) s = t.level := by simp only [clock_code,e,SortTy.level]
    exact quantWSpec l (bothWSpec (rootMSpec l h) (rootMSpec l k))

def hitW (G z : E) :=
  hit (ltIf (one pred z) G (one pred z) G)

theorem hitWSpec (a : unary G s = g) (e : unary z s = t.level) :
    unary (hitW G z) s = wire (Source.hit g t) := by
  apply hitSpec
  simp only [clock_code,a,e]
  split <;> omega

#print axioms memberSpec
#print axioms equalSpec

end Aperture.Graded.PrimitiveDescent.Walk