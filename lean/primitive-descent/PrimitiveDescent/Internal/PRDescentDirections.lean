import PrimitiveDescent.Internal.PRDescentNumeral

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
variable {T x y : E} {s : SortTy} {z l : Nat} {v : Source.E g}

def dirP (T : E) (b : Bool) (x : E) :=
  feed (sArr (sMem T))
    (bind (feed x (bind (bind (feed (idx 2) (idx (if b then 1 else 0)))))))

theorem dirSpec (b : Bool) (e : unary T z = s.level) (h : unary x z = prog (v (l+1))) :
    unary (dirP T b x) z = prog (Source.dir s b v l) := by
  simp only [Source.dir,Source.project,Source.lam,Source.app]
  have sk := sArrSpec (sMemSpec g e) l
  refine feedSpec sk (bindSpec (feedSpec h (bindSpec (bindSpec (feedSpec ?_ ?_)))))
  · have f : l+1+1+1-(l+1) = 2 := by omega
    rw [Source.slot,f]
    exact idxSpec _ _ _
  · cases b <;>
      simp only [Source.slot,ite_true,Bool.false_eq_true,ite_false,Nat.sub_self,
        Nat.succ_sub_succ_eq_sub,Nat.add_sub_cancel_left]
    all_goals exact idxSpec _ _ _

def syEnd (T : E) := bind (feed (feed (idx 0) (dirP T false (idx 2))) (dirP T true (idx 2)))

theorem syEndSpec (g l : Nat) (e : unary T z = s.level) :
    unary (syEnd T) z = prog (g:=g) (Source.both
      (Source.dir s false (Source.slot l)) (Source.dir s true (Source.slot l)) (l+1)) := by
  have p : unary (idx 2) z = prog (g:=g) (Source.slot l (l+2+1)) := by
    have f : l+2+1-(l+1) = 2 := by omega
    rw [Source.slot,f];exact idxSpec _ _ _
  have h : unary (idx 0) z = prog (g:=g) (Source.slot (l+1) (l+2)) := by
    rw [Source.slot,Nat.sub_self];exact idxSpec _ _ _
  exact bindSpec (feedSpec (feedSpec h (dirSpec (v:=Source.slot l) (l:=l+2) false e p))
    (dirSpec (v:=Source.slot l) (l:=l+2) true e p))

def symP (T x : E) := feed (bind (bind
  (feed (bind (syEnd T)) (chooseZero T (feed (idx 1) (idx 0)) (replay (idx 0)))))) x

theorem symSpec (e : unary T z = s.level) (h : unary x z = prog (v l)) :
    unary (symP T x) z = prog (Source.symmetry (.set s) v l) := by
  unfold symP
  cases s with
  | nat =>
    simp only [Source.symmetry,Source.share,Source.absAt,Source.lam,Source.app,Source.atNew]
    refine feedSpec (bindSpec (bindSpec (feedSpec (bindSpec (syEndSpec g (l+2) e))
      ?_))) h
    rw [Aperture.Code.zeroEq,e,SortTy.level,ite_eq_left rfl]
    refine feedSpec ?_ ?_
    all_goals
      simp only [Source.slot,Nat.sub_self,Nat.succ_sub_succ_eq_sub,Nat.add_sub_cancel_left]
      exact idxSpec _ _ _
  | set s =>
    simp only [Source.symmetry,Source.share,Source.absAt,Source.lam,Source.poly,Source.app,
      Source.atNew,Source.newest]
    refine feedSpec (bindSpec (bindSpec (feedSpec (bindSpec (syEndSpec g (l+1) e))
      ?_))) h
    rw [Aperture.Code.zeroEq,e,SortTy.level,ite_eq_right (Nat.succ_ne_zero _)]
    refine replaySpec ?_
    rw [Source.slot,Nat.sub_self];exact idxSpec _ _ _

#print axioms symSpec

end Aperture.Graded.PrimitiveDescent.Walk