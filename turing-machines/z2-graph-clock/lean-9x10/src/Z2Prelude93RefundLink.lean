import Z2Prelude93CanonicalCleanup
import Z2Prelude93RefundProducer

namespace Z2RefundLink
open TMLib.Sparse Z2WarmExact Z2CountedExact Z2CountedProducer Z2CanonicalCut Z2RefundExact

def postCount (t : Int → Nat) (a : Nat → Int) (i : Nat) (d : Int) : Int → Nat :=
  let m := (offsets t (a i) d).length
  let p := a (i-m)
  patch (burnTape (clip t d) (chosenHeaders a i) (stockAt t (a i) d) m) p 27

theorem afterCountShape {t : Int → Nat} {a : Nat → Int} {w i : Nat} {d : Int}
    (k : NonWarmCut t a w i d) :
    let m := (offsets t (a i) d).length
    Z2RefundProducer.Shape (postCount t a i d) (a (i-m)) (a (i-m+1)) (a i) d := by
  let c := a i
  let m := (offsets t c d).length
  let p := a (i-m)
  let u := a (i-m+1)
  let h := chosenHeaders a i
  let x := stockAt t c d
  let v := clip t d
  let tt := burnTape v h x m
  let out := patch tt p 27
  have g : Geometry v p c h x m := geometry k
  have pos := g.positive
  have mb : m≤ i :=
    Nat.le_trans (offsetPrefix t c d (a (i+1)) (by have := k.below; omega))
      (k.layout.slots i k.index)
  have pu : p<u := k.layout.order (i-m) (i-m+1) (by omega) (by have := k.index; omega)
  have uc : u≤c := by
    by_cases e : i-m+1=i
    · simp [u,c,e]
    · have z := k.layout.order (i-m+1) i (by omega) (by have := k.index; omega)
      omega
  have cd : c<d := k.above
  have f := (k.layout.firstX i (by have := k.nonWarm; omega) k.index).2
  have fD : c+1<d := by
    have ne : c+1≠d := by intro e; change t (c+1)=2 at f; rw [e,k.r] at f; omega
    omega
  have fe : c+1=x 0 := by
    obtain ⟨j,hj,e⟩ := enumerate (t:=t) (a:=c) (b:=d) (z:=c+1)
      (by omega) fD f
    by_cases z : j=0
    · simpa [x,z] using e.symm
    have lt := stockOrder (t:=t) (a:=c) (b:=d) cd (i:=0) (j:=j) (by omega) (by omega)
    have lo := (offsetInfo (t:=t) (a:=c) (b:=d) (i:=0) pos).1
    omega
  have ue : h (m-1)=u := by
    change a (i-(m-1))=a (i-m+1)
    rw [show i-(m-1)=i-m+1 by omega]
  change Z2RefundProducer.Shape out p u c d
  refine
    { ordered := ⟨pu,uc,fD⟩
      pivot := by simp [out,patch]
      firstDelimiter := ?_
      cutoff := ?_
      firstStock := ?_
      pivotBody := ?_
      interior := ?_
      stock := ?_ }
  · have zz := headPaint g (j:=m-1) (i:=m) (by omega) (by omega)
    rw [ue] at zz
    simpa [out,patch,show u≠p by omega] using zz
  · have zz := headPaint g (j:=0) (i:=m) pos (by omega)
    have he : h 0=c := by simp [h,chosenHeaders,c]
    rw [he] at zz
    simpa [out,patch,show c≠p by omega] using zz
  · have zz := stockPaint g (j:=0) (i:=m) pos (by omega)
    rw [fe]
    have ne : x 0≠p := by have := g.stockBounds 0 (by omega); omega
    simpa [out,patch,ne] using zz
  · intro z pz zu
    have ke : tt z=v z := keep (t:=v) (h:=h) (x:=x) (i:=m)
      (fun j hj e => by
        have hu : u≤h j := by
          by_cases je : i-j=i-m+1
          · simp [u,h,chosenHeaders,je]
          · have z := k.layout.order (i-m+1) (i-j) (by omega) (by have := k.index; omega)
            exact Int.le_of_lt z
        omega)
      (fun j hj e => by have := g.stockBounds j (by omega); omega)
    have lo := k.layout.body (i-m) (by have := k.index; omega) z pz zu
    simpa [out,patch,show z≠p by omega,tt,ke,v,clip,show z<d by omega] using lo
  · intro z pz zc
    have lo := leftClass g (i:=m) (by omega) pz zc (fun j hj _ => hj)
    simpa [out,patch,show z≠p by omega,tt] using lo
  · intro z cz zd
    have ex : x m=d := atEOF cd
    have lo := rightClass g (i:=m) (by omega) cz (by rw [ex]; exact zd) (fun j hj _ => hj)
    simpa [out,patch,show z≠p by omega,tt] using lo

def paidBeforeRefund (t : Int → Nat) (a : Nat → Int) (w i : Nat) (d : Int) : Nat :=
  let c := a i
  let m := (offsets t c d).length
  let p := a (i-m)
  let hs := chosenHeaders a i
  let xs := stockAt t c d
  (a w-a i).toNat +
    (3+(xs 0-(c+1)).toNat +
     ((List.range m).map (fun j => (xs j+xs (j+1)-2*hs j).toNat)).sum +
     (1+(2*(d-p)).toNat))

def paidRefund (t : Int → Nat) (p u c E : Int) : Nat :=
  playCost (Z2RefundProducer.command t p u c (E-1)) (E-1) (E-1-c).toNat +
    (1+(c-p).toNat)

theorem fromCanonicalCut {t : Int → Nat} {a : Nat → Int} {w i : Nat} {d : Int}
    (k : NonWarmCut t a w i d) :
    let m := (offsets t (a i) d).length
    let p := a (i-m)
    let u := a (i-m+1)
    let v := postCount t a i d
    Leg raw (C 19 (a w) t) (paidBeforeRefund t a w i d + paidRefund v p u (a i) d)
      (C 23 (p+1) (Z2RefundProducer.finalTape v p u (a i) d)) [] := by
  exact (Z2CanonicalCleanup.fromGraphCut k).comp (Z2RefundProducer.fromShape (afterCountShape k))

#print axioms fromCanonicalCut
#print axioms afterCountShape
end Z2RefundLink
