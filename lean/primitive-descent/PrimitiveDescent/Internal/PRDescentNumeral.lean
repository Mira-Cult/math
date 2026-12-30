import PrimitiveDescent.Internal.PRDescentLists
import PrimitiveDescent.Internal.PRDescentMarkFold
import PrimitiveDescent.Internal.PRDescentScanCore

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
open Aperture.KB (pack)
open Aperture.Code (constEq)

variable {x y z n l : E} {s k i j : Nat} {a : SortTy}

def tick (l i : E) := vari (sub l (inc i))
theorem tickSpec (g : Nat) (h : unary l s = k) (u : unary x s = i) :
    unary (tick l x) s = prog (g:=g) (Source.slot i k) := by
  unfold tick Source.slot
  apply varSpec
  simp only [clock_code,h,u]

def liftNs (g : Nat) (xs : List Nat) : Source.Env g := xs.map Source.slot
def pick (l n i : E) := tick l (entry n i)

theorem pickSpec (g : Nat) {ns : List Nat}
    (h : unary l s = k) (w : unary n s = pack ns) (a : unary x s = i) :
    unary (pick l n x) s = prog (Source.get (liftNs g ns) i k) := by
  rw [pick,tickSpec g h (atSpec w a)]
  unfold Source.get liftNs Source.outside
  rw [List.getElem?_map]
  cases ns[i]? <;> rfl

def natWire (G : E) : E :=
  let m := hitW G (constant 1)
  arr (arr m m) (arr m m)
def prodWire (G : E) : E :=
  let m := hitW G (constant 1)
  arr (arr blank (arr blank m)) m
def atWire (G t : E) :=
  let m := memberW t (hitW G t) blank
  bothW m m
def unboxWire (G t x : E) :=
  arr (equalW t blank (hitW G t)) (doubleW (markW G t (constant 0) x))

theorem natWireSpec (h : unary x s = g) :
    unary (natWire x) s = wire (Source.natW g) := by
  have u := hitWSpec h (show unary (constant 1) s = SortTy.real.level from constEq 1 s)
  exact arrSpec (arrSpec u u) (arrSpec u u)
theorem prodWireSpec (h : unary x s = g) :
    unary (prodWire x) s = wire (Source.productW g) := by
  have u := hitWSpec h (show unary (constant 1) s = SortTy.real.level from constEq 1 s)
  exact arrSpec (arrSpec (blankSpec _) (arrSpec (blankSpec _) u)) u
theorem atWireSpec (h : unary x s = g) (u : unary y s = a.level) :
    unary (atWire x y) s = wire (Source.atPoint g a) := by
  have v := memberSpec u (hitWSpec h u) (blankSpec _)
  exact bothWSpec v v
theorem unboxWireSpec {b : Fm} (h : unary x s = g) (u : unary y s = a.level)
    (v : unary z s = form b) :
    unary (unboxWire x y z) s = wire (Source.unboxW g a b) :=
  arrSpec (equalSpec u (blankSpec _) (hitWSpec h u))
    (doubleWSpec (markWSpec h u (constEq _ _) v))

def zeroP := bind (bind idP)
def riseP (n : E) :=
  feed (bind (bind (bind (bind
      (feed (idx 1) (feed (feed (replay (idx 2)) (idx 1)) (idx 0))))))) n
def plusP (G m n : E) :=
  feed (feed (sealP n (natWire G)) (bind (riseP (idx 0)))) m
def timesP (G m n : E) :=
  feed (bind (feed (feed (sealP n (natWire G))
    (bind (plusP G (idx 0) (idx 1)))) zeroP)) m

variable {G : E} {p q : Source.E g}

theorem zeroPSpec (g s : Nat) : Closed (g:=g) zeroP s Source.zeroN :=
  fun k => bindSpec (bindSpec (idSpec g s (k+1)))

theorem riseSpec (u : unary x s = prog (p k)) :
    unary (riseP x) s = prog (Source.succN p k) := by
  simp only [Source.succN,Source.poly,Source.share,Source.lam,Source.app,Source.twice,
    Source.newest,Source.slot,Nat.sub_self,Nat.succ_sub_succ_eq_sub,Nat.add_sub_cancel_left]
  exact feedSpec (bindSpec (bindSpec (bindSpec (bindSpec
    (feedSpec (idxSpec g s 1) (feedSpec (feedSpec
      (replaySpec (idxSpec g s 2)) (idxSpec g s 1)) (idxSpec g s 0))))))) u

theorem plusSpec (h : unary G s = g) (u : unary x s = prog (p k)) (v : unary y s = prog (q k)) :
    unary (plusP G x y) s = prog (Source.addN p q k) := by
  have f : unary (idx 0) s = prog (g:=g) (Source.slot k (k+1)) := by
    rw [Source.slot,Nat.sub_self];exact idxSpec _ _ _
  exact feedSpec (feedSpec (sealSpec v (natWireSpec h))
    (bindSpec (riseSpec (p:=Source.slot k) (k:=k+1) f))) u

theorem timesSpec (h : unary G s = g) (u : unary x s = prog (p k))
    (v : unary y s = prog (q (k+1))) :
    unary (timesP G x y) s = prog (Source.mulN p q k) := by
  have a : unary (idx 0) s = prog (g:=g) (Source.slot (k+1) (k+2)) := by
    rw [Source.slot,Nat.sub_self];exact idxSpec _ _ _
  have b : unary (idx 1) s = prog (g:=g) (Source.slot k (k+2)) := by
    simp only [Source.slot,Nat.succ_sub_succ_eq_sub,Nat.add_sub_cancel_left]
    exact idxSpec _ _ _
  have v2 := plusSpec (p:=Source.slot (k+1)) (q:=Source.slot k) (k:=k+2) h a b
  exact feedSpec (bindSpec (feedSpec (feedSpec (sealSpec v (natWireSpec h))
    (bindSpec v2)) (zeroPSpec g s (k+1)))) u

#print axioms pickSpec
#print axioms timesSpec

end Aperture.Graded.PrimitiveDescent.Walk