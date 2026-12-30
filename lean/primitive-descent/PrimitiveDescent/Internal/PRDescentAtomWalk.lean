import PrimitiveDescent.Internal.PRDescentCarry

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
variable {s t : SortTy} {i e r l : Nat} {ns : List Nat}
  {a b : Tm} {u : Source.E g}

theorem botTransport : Transport g s .bot i ns e r l u := by
  rw [Transport,form]
  refine readAtom (J:=transport) (t:=0) (by decide) ?_
  intro D A z _ hA
  obtain ⟨_,_,_,_,_,_,_,h⟩ := takeBank hA
  simp only [Source.sink,Nat.add_zero] at h
  exact h

theorem eqTransport : Transport g s (.eq t a b) i ns e r l u := by
  rw [Transport,form]
  refine readAtom (J:=transport) (t:=1) (by decide) ?_
  intro D A z hD hA
  obtain ⟨_,hs,hi,_,he,hr,hl,hu⟩ := takeBank hA
  have ax := chosenSpec (elevate hs) hi
    (show unary (left (right D)) z = term a by simp only [clock_code,hD])
  have bx := chosenSpec (elevate hs) hi
    (show unary (right (right D)) z = term b by simp only [clock_code,hD])
  let v := if Source.chosen (.set s) i a then Source.trans (.set s) (Source.slot r) u else u
  have vx : unary (chooseZero (chosen (inc (fs A)) (fi A) (left (right D)))
      (fu A) (transP (fs A) (tick (fl A) (fr A)) (fu A))) z = prog (v l) := by
    rw [Aperture.Code.zeroEq,ax]
    rw [Source.sink] at hu
    unfold v
    cases h : Source.chosen (.set s) i a with
    | false =>
      simp [h] at hu
      exact hu
    | true =>
      simp only [h,ite_true] at hu
      exact transSpec (p:=Source.slot r) (q:=u) (l:=l) hs (tickSpec g hl hr) hu
  simp only [transport,atomC,dest,Source.congrSet]
  rw [Aperture.Code.zeroEq,bx]
  cases h : Source.chosen (.set s) i b with
  | false => exact vx
  | true => exact transSpec (p:=v) (q:=Source.slot e) (l:=l) hs vx (tickSpec g (incr hl) he)

theorem memTransport : Transport g s (.mem t a b) i ns e r l u := by
  rw [Transport,form]
  refine readAtom (J:=transport) (t:=2) (by decide) ?_
  intro D A z hD hA
  obtain ⟨hg,hs,hi,hn,he,_,hl,hu⟩ := takeBank hA
  simp only [Source.sink,Nat.add_zero] at hu
  have ha : unary (left (right D)) z = term a := by simp only [clock_code,hD]
  have ht : unary (left D) z = t.level := by simp only [clock_code,hD]
  have ax := chosenSpec (elevate hs) hi ha
  have bx := chosenSpec (elevate hs) hi
    (show unary (right (right D)) z = term b by simp only [clock_code,hD])
  simp only [transport,atomC,Aperture.Code.zeroEq,bx,ax,dest,Source.congrSet]
  cases h : Source.chosen (.set s) i b with
  | true =>
    have q := applySpec (p:=Source.slot e) hg hn (incr hl) ha
      (tickSpec g (incr hl) he) (atWireSpec hg ht)
    exact feedSpec (dirSpec (l:=l)
      (v:=Source.applyAt (liftNs g ns) a (Source.slot e) (Source.atPoint g t)) true ht q) hu
  | false =>
    cases h' : Source.chosen (.set s) i a with
    | false => exact hu
    | true =>
      have p := transSpec (p:=Source.slot e) (q:=Source.slot (l+1)) (l:=l+2) hs
        (tickSpec g (incr (incr hl)) he) (slotAt g z (l+2+1) (l+1) 1 (by omega))
      exact feedSpec (bindSpec (bindSpec (bindSpec
        (feedSpec (replaySpec (slotAt g z (l+2) l 1 (by omega))) p)))) hu

#print axioms eqTransport
#print axioms memTransport

end Aperture.Graded.PrimitiveDescent.Walk