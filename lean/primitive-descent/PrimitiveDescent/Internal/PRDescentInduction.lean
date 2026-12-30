import PrimitiveDescent.Internal.PRDescentTrans

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
variable {x y G : E} {z l : Nat} {p q : Source.E g}

def packetP (x y : E) := feed (bind (feed
    (bind (bind (bind (feed (feed (idx 0) (idx 2)) (idx 1))))) y)) x

theorem packetSpec (u : unary x z = prog (p l)) (v : unary y z = prog (q (l+1))) :
    unary (packetP x y) z = prog (Source.packet p q l) := by
  have a := slotAt g z (l+3) l 2 (by omega)
  have b := slotAt g z (l+3) (l+1) 1 (by omega)
  have k := slotAt g z (l+3) (l+2) 0 (by omega)
  exact feedSpec (bindSpec (feedSpec (bindSpec (bindSpec
    (bindSpec (feedSpec (feedSpec k a) b)))) v)) u

def indP (G : E) :=
  let step := bind (feed (sealP (idx 0) (prodWire G))
    (bind (bind (packetP (riseP (idx 1)) (feed (feed (idx 5) (idx 2)) (idx 1))))))
  let iter := feed (feed (sealP (idx 0) (natWire G)) step) (packetP zeroP (idx 3))
  bind (bind (bind (feed (sealP iter (prodWire G)) (bind idP))))

theorem indPSpec (h : unary G z = g) : Closed (indP G) z (Source.inductionTerm (g:=g)) := by
  intro k
  have v := riseSpec (p:=Source.slot (k+4)) (k:=k+6)
    (slotAt g z (k+6) (k+4) 1 (by omega))
  have b := feedSpec (feedSpec (slotAt g z (k+7) (k+1) 5 (by omega))
    (slotAt g z (k+7) (k+4) 2 (by omega))) (slotAt g z (k+7) (k+5) 1 (by omega))
  have p := packetSpec (l:=k+6) (p:=Source.succN (Source.slot (k+4)))
    (q:=Source.twice (Source.slot (k+1)) (Source.slot (k+4)) (Source.slot (k+5))) v b
  have step := bindSpec (feedSpec
    (sealSpec (slotAt g z (k+4) (k+3) 0 (by omega)) (prodWireSpec h))
    (bindSpec (bindSpec p)))
  have base := packetSpec (l:=k+3) (p:=Source.zeroN) (q:=Source.slot k)
    (zeroPSpec g z (k+3)) (slotAt g z (k+4) k 3 (by omega))
  have iter := feedSpec (feedSpec
    (sealSpec (slotAt g z (k+3) (k+2) 0 (by omega)) (natWireSpec h)) step) base
  exact bindSpec (bindSpec (bindSpec
    (feedSpec (sealSpec iter (prodWireSpec h)) (bindSpec (idSpec g z (k+4))))))

#print axioms indPSpec

end Aperture.Graded.PrimitiveDescent.Walk