import PrimitiveDescent.Internal.PRDescentDirections

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
variable {T x y : E} {s : SortTy} {z l : Nat} {p q : Source.E g}

def endP (T : E) := bind (feed (feed (idx 0)
   (bind (feed (dirP T true (idx 3)) (feed (dirP T true (idx 4)) (idx 0)))))
   (bind (feed (dirP T false (idx 4)) (feed (dirP T false (idx 3)) (idx 0)))))

theorem slotAt (g z l i j : Nat) (h : l-(i+1) = j) :
    unary (idx j) z = prog (g:=g) (Source.slot i l) := by
  rw [Source.slot,h];exact idxSpec _ _ _

theorem endPSpec (g l : Nat) (e : unary T z = s.level) :
    unary (endP T) z = prog (g:=g) (Source.both
      (Source.lam fun a => Source.app (Source.dir s true (Source.slot (l+1)))
        (Source.app (Source.dir s true (Source.slot l)) a))
      (Source.lam fun a => Source.app (Source.dir s false (Source.slot l))
        (Source.app (Source.dir s false (Source.slot (l+1))) a)) (l+2)) := by
  have c := slotAt g z (l+4+1) (l+1) 3 (by omega)
  have b := slotAt g z (l+4+1) l 4 (by omega)
  have a := slotAt g z (l+4) (l+3) 0 (by omega)
  have h := slotAt g z (l+3) (l+2) 0 (by omega)
  have d (k : Bool) := dirSpec (v:=Source.slot (l+1)) (l:=l+4) k e c
  have f (k : Bool) := dirSpec (v:=Source.slot l) (l:=l+4) k e b
  exact bindSpec (feedSpec (feedSpec h
    (bindSpec (feedSpec (d true) (feedSpec (f true) a))))
    (bindSpec (feedSpec (f false) (feedSpec (d false) a))))

def transP (T x y : E) :=
  let b := chooseZero T (feed (idx 2) (idx 0)) (replay (idx 1))
  let c := chooseZero T (feed (idx 2) (idx 1)) (replay (idx 1))
  feed (bind (feed (bind (bind (feed (bind (feed (bind (endP T)) c)) b))) y)) x

theorem transSpec (e : unary T z = s.level) (h : unary x z = prog (p l))
    (k : unary y z = prog (q (l+1))) :
    unary (transP T x y) z = prog (Source.trans (.set s) p q l) := by
  unfold transP
  cases s with
  | nat =>
    have b := feedSpec (slotAt g z (l+3) l 2 (by omega)) (slotAt g z (l+3) (l+2) 0 (by omega))
    have c := feedSpec (slotAt g z (l+4) (l+1) 2 (by omega)) (slotAt g z (l+4) (l+2) 1 (by omega))
    refine feedSpec (bindSpec (feedSpec (bindSpec (bindSpec (feedSpec
      (bindSpec (feedSpec (bindSpec (endPSpec g (l+3) e)) ?_)) ?_))) k)) h
    · simp only [Aperture.Code.zeroEq,e,SortTy.level,ite_true];exact c
    · simp only [Aperture.Code.zeroEq,e,SortTy.level,ite_true];exact b
  | set s =>
    have b := replaySpec (slotAt g z (l+2) l 1 (by omega))
    have c := replaySpec (slotAt g z (l+3) (l+1) 1 (by omega))
    refine feedSpec (bindSpec (feedSpec (bindSpec (bindSpec (feedSpec
      (bindSpec (feedSpec (bindSpec (endPSpec g (l+2) e)) ?_)) ?_))) k)) h
    · simp only [Aperture.Code.zeroEq,e,SortTy.level,Nat.succ_ne_zero,ite_false];exact c
    · simp only [Aperture.Code.zeroEq,e,SortTy.level,Nat.succ_ne_zero,ite_false];exact b

#print axioms transSpec

end Aperture.Graded.PrimitiveDescent.Walk