import PrimitiveDescent.Internal.PRDescentCarry

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
open Aperture.KB (pack)

theorem frameSpec {G S I N F R L U : E} {z i e r l : Nat}
    {s : SortTy} {a : Fm} {ns : List Nat} {u : Source.E g}
    (hg : unary G z = g) (hs : unary S z = s.level)
    (hi : unary I z = i) (hn : unary N z = pack ns)
    (he : unary F z = e) (hr : unary R z = r) (hl : unary L z = l)
    (hu : unary U z = prog (u (l + Source.sink (.set s) i a))) :
    unary (frameP G S I N F R L U) z = bank g s a i ns e r l u := by
  simp only [bank,frameP,frame,clock_code,hg,hs,hi,hn,he,hr,hl,hu]

theorem more {x y : E} {s k l : Nat} (h : unary x s = k) (u : unary y s = l) :
    unary (add x y) s = k+l := by rw [Aperture.Code.addEq,h,u]

def Below (g : Nat) (s : SortTy) (a : Fm) :=
  ∀ (i : Nat) (ns : List Nat) (e r l : Nat) (u : Source.E g), Transport g s a i ns e r l u

variable {s : SortTy} {i e r l : Nat} {ns : List Nat}
  {a b : Fm} {u : Source.E g}

theorem negTransport (I : Below g s a) : Transport g s (.neg a) i ns e r l u := by
  rw [Transport,form]
  refine readOne (J:=transport) (t:=3) (by decide) (by rw [branch,ite_eq_left rfl])
    (I i ns r e (l+1) (Source.slot l)) ?_ ?_ (by simp only [fuel,spare];omega)
  · intro D A z hD hA
    obtain ⟨hg,hs,hi,hn,he,hr,hl,_⟩ := takeBank hA
    exact frameSpec (a:=a) (u:=Source.slot l) hg hs hi hn hr he (incr hl)
      (tickSpec g (more (incr hl) (delaySpec (elevate hs) hi hD)) hl)
  · intro D A X Y z _ hA hx _
    obtain ⟨_,_,_,_,_,_,_,hu⟩ := takeBank hA
    rw [Source.sink] at hu
    unfold dest at hx
    exact bindSpec (feedSpec hu hx)

/-- Consequent before antecedent in the *demand* calculation; the
    compiled antecedent is then passed to the consequent. -/
theorem impTransport (I : Below g s a) (J : Below g s b) :
    Transport g s (.imp a b) i ns e r l u := by
  let k := l+1+Source.sink (.set s) i b
  let w := Source.congrSet (.set s) a i (liftNs g ns)
    (Source.slot r) (Source.slot e) (Source.slot l)
  rw [Transport,form]
  refine readTwo (J:=transport) (t:=4) (by decide)
    (I i ns r e k (Source.slot l)) (J i ns e r (l+1) (Source.app u w)) ?_ ?_ ?_
  · intro D A z hD hA
    obtain ⟨hg,hs,hi,hn,he,hr,hl,_⟩ := takeBank hA
    have da := delaySpec (elevate hs) hi
      (show unary (left D) z = form a by simp only [clock_code,hD])
    have db := delaySpec (elevate hs) hi
      (show unary (right D) z = form b by simp only [clock_code,hD])
    have p := more (incr hl) db
    exact frameSpec (a:=a) (u:=Source.slot l) hg hs hi hn hr he p (tickSpec g (more p da) hl)
  · intro D A X z _ hA hx
    obtain ⟨hg,hs,hi,hn,he,hr,hl,hu⟩ := takeBank hA
    rw [Source.sink,←Nat.add_assoc] at hu
    unfold dest at hx
    exact frameSpec (a:=b) (u:=Source.app u w) hg hs hi hn he hr (incr hl) (feedSpec hu hx)
  · intro D A X Y z _ _ _ hy
    unfold dest at hy
    exact bindSpec hy

#print axioms negTransport
#print axioms impTransport

end Aperture.Graded.PrimitiveDescent.Walk