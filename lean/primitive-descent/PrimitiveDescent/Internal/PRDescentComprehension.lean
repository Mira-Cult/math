import PrimitiveDescent.Internal.PRDescentFresh
import PrimitiveDescent.Internal.PRDescentAxioms
import PrimitiveDescent.Internal.PRDescentSubstitution

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
open Aperture.KB (pack)
variable {G T X N L : E} {l z : Nat} {s : SortTy} {a : Fm} {ns : List Nat}

def specNat (X : E) := bind (bind
  (feed (feed (idx 0) (right (describe X))) (bind (bind (feed (idx 0) (idx 1))))))

def specSet (G T X N L : E) :=
  let use := bind (feed (right (describe X)) (feed
      (sealP (idx 0) (unboxWire G T X)) (reflP T (plus2 L))))
  let make := bind (bind (bind (bind (feed (idx 0)
      (substP G T X N (inc (plus3 L)) (plus2 L) (inc L))))))
  bind (bind (feed (feed (idx 0) use) make))

def specP (G T X N L : E) := chooseZero T (specNat X) (specSet G T X N L)
def compreP (G T X N L : E) := bind (feed
  (sealP (idx 0) (notW (specWire G T X))) (specP G T X N (inc L)))

theorem specNatSpec (g l : Nat) (ns : List Nat) (ha : unary X z = form a) :
    unary (specNat X) z = prog (Source.spec .nat a (liftNs g ns) l) := by
  have f := bindSpec (bindSpec (feedSpec (slotAt g z (l+4) (l+3) 0 (by omega))
    (slotAt g z (l+4) (l+2) 1 (by omega))))
  exact bindSpec (bindSpec (feedSpec (feedSpec
    (slotAt g z (l+2) (l+1) 0 (by omega)) (stabSpec g ha (l+2))) f))

theorem specSetSpec (hg : unary G z = g) (ht : unary T z = (SortTy.set s).level)
    (ha : unary X z = form a) (hn : unary N z = pack ns) (hl : unary L z = l) :
    unary (specSet G T X N L) z = prog (Source.spec (.set s) a (liftNs g ns) l) := by
  have l2 := incr (incr hl)
  have m := sealSpec (slotAt g z (l+2) (l+1) 0 (by omega)) (unboxWireSpec hg ht ha)
  have f := bindSpec (feedSpec (stabSpec g ha (l+2)) (feedSpec m (reflSpec g ht l2)))
  have q := substSpec hg ht ha hn (incr (incr l2)) l2 (incr hl)
  have w := bindSpec (bindSpec (bindSpec (bindSpec
    (feedSpec (slotAt g z (l+4) (l+3) 0 (by omega)) q))))
  exact bindSpec (bindSpec (feedSpec (feedSpec (slotAt g z (l+1) l 0 (by omega)) f) w))

theorem specPSpec (hg : unary G z = g) (ht : unary T z = s.level)
    (ha : unary X z = form a) (hn : unary N z = pack ns) (hl : unary L z = l) :
    unary (specP G T X N L) z = prog (Source.spec s a (liftNs g ns) l) := by
  rw [specP,Aperture.Code.zeroEq,ht]
  cases s with
  | nat =>
    rw [SortTy.level,ite_eq_left rfl]
    exact specNatSpec g l ns ha
  | set t =>
    rw [SortTy.level,ite_eq_right (Nat.succ_ne_zero _)]
    exact specSetSpec hg ht ha hn hl

theorem compreSpec (hg : unary G z = g) (ht : unary T z = s.level)
    (ha : unary X z = form a) (hn : unary N z = pack ns) (hl : unary L z = l) :
    unary (compreP G T X N L) z = prog (Source.compre s a (liftNs g ns) l) :=
  bindSpec (feedSpec (sealSpec (slotAt g z (l+1) l 0 (by omega))
    (notWSpec (specWireSpec hg ht ha))) (specPSpec hg ht ha hn (incr hl)))

#print axioms compreSpec

end Aperture.Graded.PrimitiveDescent.Walk