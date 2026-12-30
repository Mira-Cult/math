import PrimitiveDescent.Internal.PRDescentCarry
import PrimitiveDescent.Internal.PRDescentTrans

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
variable {T A L : E} {z l : Nat} {s : SortTy}

def outer (L : E) := bind (feed (idx 0) (tick (inc L) (constant 0)))
def reflP (T L : E) :=
  chooseZero T (outer L) (bind (bind (feed (feed (idx 0) idP) idP)))
def extP := bind (bind idP)
def injP := bind (bind (bind (bind (feed (idx 1) (bind (feed (idx 1) (idx 0)))))))
def arithP (L x : E) :=
  let a := bind (outer (inc L))
  let b := bind (bind (outer (inc (inc L))))
  chooseZero x (bind sR) (eqIf x (constant 1) injP
    (eqIf x (constant 2) a (eqIf x (constant 4) a b)))

theorem outerSpec (g : Nat) (h : unary L z = l) :
    unary (outer L) z = prog (g:=g) (Source.eta Source.outside l) :=
  bindSpec (feedSpec (slotAt g z (l+1) l 0 (by omega))
    (tickSpec g (incr h) (Aperture.Code.constEq 0 z)))

theorem reflSpec (g : Nat) (e : unary T z = s.level) (h : unary L z = l) :
    unary (reflP T L) z = prog (g:=g) (Source.reflAt s l) := by
  have eq (k : Nat) := bindSpec (bindSpec (feedSpec (feedSpec (slotAt g z (k+1) k 0
    (by omega)) (idSpec g z (k+1))) (idSpec g z (k+1))))
  rw [reflP,Aperture.Code.zeroEq,e]
  cases s with
  | nat =>
    rw [SortTy.level,ite_eq_left rfl,Source.reflAt]
    exact outerSpec g h
  | set s =>
    rw [SortTy.level,ite_eq_right (Nat.succ_ne_zero _),Source.reflAt]
    cases s with
    | nat =>
      simp only [Source.absAt,Source.lam,Source.both,Source.twice,Source.app]
      exact eq (l+1)
    | set =>
      simp only [Source.absAt,Source.poly,Source.lam,Source.both,Source.twice,Source.app]
      exact eq l

theorem extPSpec (g : Nat) (s : SortTy) (z : Nat) :
    Closed (g:=g) extP z (Source.ext s) :=
  fun l => bindSpec (bindSpec (idSpec g z l))

theorem injSpec (g z : Nat) : Closed (g:=g) injP z (Source.arithmetic .succInj) := by
  intro l
  exact bindSpec (bindSpec (bindSpec (bindSpec
    (feedSpec (slotAt g z (l+4) (l+2) 1 (by omega))
      (bindSpec (feedSpec (slotAt g z (l+5) (l+3) 1 (by omega))
        (slotAt g z (l+5) (l+4) 0 (by omega))))))))

theorem arithPSpec (g : Nat) {a : PAAxiom} (h : unary L z = l) (u : unary A z = axiomNo a) :
    unary (arithP L A) z = prog (g:=g) (Source.arithmetic a l) := by
  cases a <;> simp (config := {decide:=true}) only [arithP,clock_code,u,axiomNo]
  · exact bindSpec (sRSpec g z (l+1))
  · exact injSpec g z l
  · exact bindSpec (outerSpec g (incr h))
  · exact bindSpec (bindSpec (outerSpec g (incr (incr h))))
  · exact bindSpec (outerSpec g (incr h))
  · exact bindSpec (bindSpec (outerSpec g (incr (incr h))))

#print axioms reflSpec
#print axioms arithPSpec

end Aperture.Graded.PrimitiveDescent.Walk