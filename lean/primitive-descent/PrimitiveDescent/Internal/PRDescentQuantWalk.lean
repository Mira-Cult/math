import PrimitiveDescent.Internal.PRDescentDemand

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
open Aperture.KB (pack)
variable {s t : SortTy} {i e r l : Nat} {ns : List Nat}
  {a : Fm} {u : Source.E g}

def raiseL : SortTy → Nat → Nat
  | .nat, l => l+1
  | .set _, l => l

def raiseNs : SortTy → Nat → List Nat → List Nat
  | .nat, l, n => l::n
  | .set _, _, n => n

theorem newLSpec {T L : E} {z : Nat} (h : unary T z = t.level) (d : unary L z = l) :
    unary (newL T L) z = raiseL t l := by
  cases t <;> simp [clock_code,newL,raiseL,h,d,SortTy.level]

theorem newNSpec {T L N : E} {z : Nat} (h : unary T z = t.level) (d : unary L z = l)
    (k : unary N z = pack ns) : unary (newN T L N) z = pack (raiseNs t l ns) := by
  cases t <;> simp [clock_code,newN,raiseNs,h,d,k,SortTy.level,pack]

theorem inputUSpec (g : Nat) {T L H : E} {z k : Nat} (h : unary T z = t.level)
    (d : unary L z = l) (m : unary H z = k) :
    unary (inputU T L H) z =
      prog (g:=g) (Source.atNew t (Source.slot l) (Source.slot (l+1)) k) := by
  rw [inputU,Aperture.Code.zeroEq,h]
  cases t with
  | nat => exact feedSpec (tickSpec g m d) (tickSpec g m (incr d))
  | set t => exact replaySpec (tickSpec g m d)

theorem allTransport (I : Below g s a) : Transport g s (.all t a) i ns e r l u := by
  rw [Transport,form]
  refine readOne (J:=transport) (t:=7) (by decide)
    (by simp (config := {decide:=true}) only [branch,decoded,ite_false])
    (I (under (.set s) t i) (raiseNs t (l+1) ns) e r (raiseL t (l+1))
      (Source.atNew t (Source.slot l) (Source.slot (l+1)))) ?_ ?_ (by simp only [fuel,spare];omega)
  · intro D A z hD hA
    obtain ⟨hg,hs,hi,hn,he,hr,hl,_⟩ := takeBank hA
    have ht : unary (left D) z = t.level := by simp only [clock_code,hD]
    have hj := incSpec (elevate hs) ht hi
    have da := delaySpec (elevate hs) hj
      (show unary (right D) z = form a by simp only [clock_code,hD])
    have p := newLSpec ht (incr hl)
    simp (config := {decide:=true}) only [transport,firstC,ite_true]
    exact frameSpec (a:=a) (u:=Source.atNew t (Source.slot l) (Source.slot (l+1)))
      hg hs hj (newNSpec ht (incr hl) hn) he hr p (inputUSpec g ht hl (more p da))
  · intro D A X Y z _ hA hx _
    obtain ⟨_,_,_,_,_,_,_,hu⟩ := takeBank hA
    rw [Source.sink,Nat.add_zero] at hu
    unfold dest at hx
    simp only [transport,finishC,dest,Source.congrSet]
    cases t <;> exact feedSpec (bindSpec (bindSpec hx)) hu

theorem expandEx (g : Nat) (s t : SortTy) (a : Fm) (i : Nat) (ns : List Nat)
    (e r l : Nat) (u : Source.E g) :
    Source.congrSet (.set s) (.ex t a) i (liftNs g ns) (Source.slot e) (Source.slot r) u l =
      .bind (.feed (u (l+1)) (.bind (.bind (.feed
        (Source.atNew t (Source.slot l) (Source.slot (l+1)) (raiseL t (l+1)+1))
        (Source.congrSet (.set s) a (under (.set s) t i) (liftNs g (raiseNs t (l+1) ns))
          (Source.slot e) (Source.slot r) (Source.slot (raiseL t (l+1))) (raiseL t (l+1)+1)))))) := by
  cases t <;> rfl

theorem exFirst {D A : E} {z : Nat} (hD : unary D z = encode t.level (form a))
    (hA : unary A z = bank g s (.ex t a) i ns e r l u) :
    unary (transport.first 8 D A) z = bank g s a (under (.set s) t i)
      (raiseNs t (l+1) ns) e r (raiseL t (l+1)+1) (Source.slot (raiseL t (l+1))) := by
    obtain ⟨hg,hs,hi,hn,he,hr,hl,_⟩ := takeBank hA
    have ht : unary (left D) z = t.level := by simp only [clock_code,hD]
    have hj := incSpec (elevate hs) ht hi
    have da := delaySpec (elevate hs) hj
      (show unary (right D) z = form a by simp only [clock_code,hD])
    have p := newLSpec ht (incr hl)
    simp (config := {decide:=true}) only [transport,firstC,ite_false]
    exact frameSpec (a:=a) (u:=Source.slot (raiseL t (l+1)))
      hg hs hj (newNSpec ht (incr hl) hn) he hr (incr p) (tickSpec g (more (incr p) da) p)

theorem outUSpec (g l : Nat) {T : E} {z : Nat} (h : unary T z = t.level) :
    unary (outU T) z =
        prog (g:=g) (Source.atNew t (Source.slot l) (Source.slot (l+1)) (raiseL t (l+1)+1)) := by
  rw [outU,Aperture.Code.zeroEq,h]
  cases t with
  | nat =>
    rw [SortTy.level,ite_eq_left rfl,Source.atNew,raiseL]
    exact feedSpec (slotAt g z (l+3) l 2 (by omega)) (slotAt g z (l+3) (l+1) 1 (by omega))
  | set t =>
    rw [SortTy.level,ite_eq_right (Nat.succ_ne_zero _),Source.atNew,raiseL]
    exact replaySpec (slotAt g z (l+2) l 1 (by omega))

theorem exFinish {D A X Y : E} {z : Nat} (hD : unary D z = encode t.level (form a))
    (hA : unary A z = bank g s (.ex t a) i ns e r l u)
    (hx : unary X z = dest g s a (under (.set s) t i)
      (raiseNs t (l+1) ns) e r (raiseL t (l+1)+1) (Source.slot (raiseL t (l+1)))) :
    unary (transport.finish 8 D A X Y) z = dest g s (.ex t a) i ns e r l u := by
    obtain ⟨_,_,_,_,_,_,_,hu⟩ := takeBank hA
    rw [Source.sink] at hu
    unfold dest at hx
    have ht : unary (left D) z = t.level := by simp only [clock_code,hD]
    have out := outUSpec g l ht
    simp only [transport,finishC,dest,expandEx]
    exact bindSpec (feedSpec hu (bindSpec (bindSpec (feedSpec out hx))))

theorem exTransport (I : Below g s a) : Transport g s (.ex t a) i ns e r l u := by
  rw [Transport,form]
  refine readOne (J:=transport) (t:=8) (by decide)
    (by simp (config := {decide:=true}) only [branch,decoded,ite_false])
    (I (under (.set s) t i) (raiseNs t (l+1) ns) e r (raiseL t (l+1)+1)
      (Source.slot (raiseL t (l+1)))) ?_ ?_ (by simp only [fuel,spare];omega)
  · intro D A z hD hA;exact exFirst hD hA
  · intro D A X Y z hD hA hx _;exact exFinish hD hA hx

#print axioms allTransport
#print axioms exTransport

end Aperture.Graded.PrimitiveDescent.Walk