import PrimitiveDescent.Internal.PRDescentExpr
import PrimitiveDescent.Internal.PRDescentConstruct

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source

/-- These open builders do not use any ambient slots. Therefore the
    numeric code at a fixed register represents them at *every* depth. -/
def Closed (x : E) (z : Nat) (p : Source.E g) :=
  ∀ l, unary x z = prog (p l)

def idx (n : Nat) : E := vari (constant n)
def idP := bind (idx 0)
def sR := bind (feed (idx 0) idP)
def sNeg := bind (bind (feed (idx 1) (bind (feed (idx 0) (idx 1)))))
def sArr (x : E) := bind (bind (feed x
  (bind (feed (idx 2) (bind (feed (idx 1) (feed (idx 0) (idx 2))))))))
def sPoly (x : E) := bind (bind (feed x
  (bind (feed (idx 1) (bind (feed (idx 1) (replay (idx 0))))))))
def sAll (t x : E) := chooseZero t (sArr x) (sPoly x)
def sEq (t : E) := chooseZero t sNeg (sAll (one pred t) sNeg)
def sMem (t : E) := chooseZero t sNeg (sPoly (sArr sNeg))

variable {u x : E} {z : Nat} {p : Source.E g} {s : SortTy}

theorem idxSpec (g : Nat) (z i : Nat) : unary (idx i) z = prog (g:=g) (.var i) :=
  varSpec g (Aperture.Code.constEq _ _)

theorem idSpec (g : Nat) (z : Nat) : Closed (g:=g) idP z Source.ident := by
  intro l
  simp only [Source.ident,Source.lam,id,Source.slot,Nat.sub_self]
  exact bindSpec (idxSpec g z 0)

theorem sRSpec (g : Nat) (z : Nat) : Closed (g:=g) sR z Source.sR := by
  intro l
  simp only [Source.sR,Source.lam,Source.app,Source.slot,Nat.sub_self]
  exact bindSpec (feedSpec (idxSpec g z 0) (idSpec g z (l+1)))

theorem sNegSpec (g : Nat) (z : Nat) : Closed (g:=g) sNeg z Source.sNeg := by
  intro l
  simp only [Source.sNeg,Source.lam,Source.app,Source.slot,Nat.sub_self]
  have h (x : Nat) : x+1-x = 1 := by omega
  simp only [h]
  exact bindSpec (bindSpec (feedSpec (idxSpec g z 1)
    (bindSpec (feedSpec (idxSpec g z 0) (idxSpec g z 1)))))

theorem sArrSpec (h : Closed x z p) : Closed (sArr x) z (Source.sArrow p) := by
  intro l
  simp only [Source.sArrow,Source.lam,Source.app,Source.slot,Nat.sub_self]
  have h1 (a : Nat) : a+1-a = 1 := by omega
  have h2 (a : Nat) : a+1+1-a = 2 := by omega
  simp only [h1,h2]
  exact bindSpec (bindSpec (feedSpec (h (l+2)) (bindSpec (feedSpec (idxSpec g z 2)
    (bindSpec (feedSpec (idxSpec g z 1) (feedSpec (idxSpec g z 0) (idxSpec g z 2))))))))

theorem sPolySpec (s : SortTy) (h : Closed x z p) :
    Closed (sPoly x) z (Source.sAll (.set s) p) := by
  intro l
  simp only [Source.sAll,Source.lam,Source.absAt,Source.poly,Source.atNew,
    Source.newest,Source.app,Source.slot,Nat.sub_self]
  have h1 (a : Nat) : a+1-a = 1 := by omega
  simp only [h1]
  exact bindSpec (bindSpec (feedSpec (h (l+1)) (bindSpec (feedSpec (idxSpec g z 1)
    (bindSpec (feedSpec (idxSpec g z 1) (replaySpec (idxSpec g z 0))))))))

theorem sAllSpec (k : unary u z = s.level) (h : Closed x z p) :
    Closed (sAll u x) z (Source.sAll s p) := by
  intro l
  rw [sAll,Aperture.Code.zeroEq,k]
  cases s with
  | nat =>
    rw [SortTy.level,ite_eq_left rfl]
    exact sArrSpec h l
  | set s =>
    rw [SortTy.level,ite_eq_right (Nat.succ_ne_zero _)]
    exact sPolySpec s h l

theorem sEqSpec (g : Nat) (k : unary u z = s.level) :
    Closed (g:=g) (sEq u) z (Source.sEq s) := by
  intro l
  rw [sEq,Aperture.Code.zeroEq,k]
  cases s with
  | nat =>
    rw [SortTy.level,ite_eq_left rfl]
    exact sNegSpec g z l
  | set s =>
    rw [SortTy.level,ite_eq_right (Nat.succ_ne_zero _)]
    have f : unary (one pred u) z = s.level := by simp only [clock_code,k,SortTy.level]
    exact sAllSpec f (sNegSpec g z) l

theorem sMemSpec (g : Nat) (k : unary u z = s.level) :
    Closed (g:=g) (sMem u) z (Source.sMem s) := by
  intro l
  rw [sMem,Aperture.Code.zeroEq,k]
  cases s with
  | nat =>
    rw [SortTy.level,ite_eq_left rfl]
    exact sNegSpec g z l
  | set s =>
    rw [SortTy.level,ite_eq_right (Nat.succ_ne_zero _)]
    exact sPolySpec s (sArrSpec (sNegSpec g z)) l

#print axioms sEqSpec
#print axioms sMemSpec

end Aperture.Graded.PrimitiveDescent.Walk