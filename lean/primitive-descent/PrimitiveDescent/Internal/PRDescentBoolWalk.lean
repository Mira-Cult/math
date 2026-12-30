import PrimitiveDescent.Internal.PRDescentDemand

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
variable {s : SortTy} {i e r l : Nat} {ns : List Nat}
  {a b : Fm} {u : Source.E g}

theorem andTransport (I : Below g s a) (J : Below g s b) :
    Transport g s (.and a b) i ns e r l u := by
  rw [Transport,form]
  refine readTwo (J:=transport) (t:=5) (by decide)
    (I i ns e r (l+3) (Source.slot (l+1))) (J i ns e r (l+3) (Source.slot (l+2))) ?_ ?_ ?_
  · intro D A z hD hA
    obtain ⟨hg,hs,hi,hn,he,hr,hl,_⟩ := takeBank hA
    have da := delaySpec (elevate hs) hi
      (show unary (left D) z = form a by simp only [clock_code,hD])
    have p := incr (incr (incr hl))
    exact frameSpec (a:=a) (u:=Source.slot (l+1)) hg hs hi hn he hr p
      (tickSpec g (more p da) (incr hl))
  · intro D A X z hD hA _
    obtain ⟨hg,hs,hi,hn,he,hr,hl,_⟩ := takeBank hA
    have db := delaySpec (elevate hs) hi
      (show unary (right D) z = form b by simp only [clock_code,hD])
    have p := incr (incr (incr hl))
    exact frameSpec (a:=b) (u:=Source.slot (l+2)) hg hs hi hn he hr p
      (tickSpec g (more p db) (incr (incr hl)))
  · intro D A X Y z _ hA hx hy
    obtain ⟨_,_,_,_,_,_,_,hu⟩ := takeBank hA
    rw [Source.sink] at hu
    unfold dest at hx hy
    exact bindSpec (feedSpec hu (bindSpec (bindSpec
      (feedSpec (feedSpec (slotAt g z (l+3) l 2 (by omega)) hx) hy))))

theorem orTransport (I : Below g s a) (J : Below g s b) :
    Transport g s (.or a b) i ns e r l u := by
  rw [Transport,form]
  refine readTwo (J:=transport) (t:=6) (by decide)
    (I i ns e r (l+3) (Source.slot (l+2))) (J i ns e r (l+3) (Source.slot (l+2))) ?_ ?_ ?_
  · intro D A z hD hA
    obtain ⟨hg,hs,hi,hn,he,hr,hl,_⟩ := takeBank hA
    have da := delaySpec (elevate hs) hi
      (show unary (left D) z = form a by simp only [clock_code,hD])
    have p := incr (incr (incr hl))
    exact frameSpec (a:=a) (u:=Source.slot (l+2)) hg hs hi hn he hr p
      (tickSpec g (more p da) (incr (incr hl)))
  · intro D A X z hD hA _
    obtain ⟨hg,hs,hi,hn,he,hr,hl,_⟩ := takeBank hA
    have db := delaySpec (elevate hs) hi
      (show unary (right D) z = form b by simp only [clock_code,hD])
    have p := incr (incr (incr hl))
    exact frameSpec (a:=b) (u:=Source.slot (l+2)) hg hs hi hn he hr p
      (tickSpec g (more p db) (incr (incr hl)))
  · intro D A X Y z _ hA hx hy
    obtain ⟨_,_,_,_,_,_,_,hu⟩ := takeBank hA
    rw [Source.sink] at hu
    unfold dest at hx hy
    exact bindSpec (bindSpec (feedSpec
      (feedSpec hu (bindSpec (feedSpec (slotAt g z (l+3) l 2 (by omega)) hx)))
      (bindSpec (feedSpec (slotAt g z (l+3) (l+1) 1 (by omega)) hy))))

#print axioms andTransport
#print axioms orTransport

end Aperture.Graded.PrimitiveDescent.Walk