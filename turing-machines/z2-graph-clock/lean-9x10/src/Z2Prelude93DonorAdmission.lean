import Z2Prelude93RefundLink

namespace Z2Prelude93DonorAdmission
open TMLib.Sparse Z2WarmExact Z2CountedExact Z2CountedProducer Z2CanonicalCut
open Z2RefundProducer Z2RefundLink

def donorTape (t : Int → Nat) (a : Nat → Int) (i : Nat) (d : Int) : Int → Nat :=
  let m := (offsets t (a i) d).length
  finalTape (postCount t a i d) (a (i-m)) (a (i-m+1)) (a i) d

/-- Exact literal q23 constructor facts, not assertions of donor execution. -/
structure Entry (t pre out : Int → Nat) (a : Nat → Int) (j i : Nat) (d o : Int) : Prop where
  pivotIndex : j< i
  pivotHeader : out (a j)=6
  protectsPrefix : ∀ z, z<a j → out z=t z
  pivotIdentified : ∀ z, a j<z → z<a (j+1) → pre z=t z
  pivot : ∀ z, a j<z → z<a (j+1) →
    out z = if z≤o ∧ t z=3 then 31 else t z
  strictHeading : ∀ k, j<k → k< i → out (a k)=1
  strictBody : ∀ k, j<k → k< i → ∀ z, a k<z → z<a (k+1) → out z=t z
  lastHeading : out (a i)=5
  lastBody : ∀ z, a i<z → z<d → out z=t z
  virgin : ∀ z, d≤z → out z=0

theorem exactEntry {t : Int → Nat} {a : Nat → Int} {w i : Nat} {d : Int}
    (g : NonWarmCut t a w i d) :
    let b := (offsets t (a i) d).length
    let v := postCount t a i d
    let h := owner v (a (i-b)) (a (i-b+1)) (used v (a (i-b)) (a (i-b+1))
      (d-1) (d-1-a i).toNat)
    Entry t v (donorTape t a i d) a (i-b) i d h := by
  let c := a i
  let m := (offsets t c d).length
  let j := i-m
  let p := a j
  let u := a (j+1)
  let r := clip t d
  let h := chosenHeaders a i
  let x := stockAt t c d
  let b := burnTape r h x m
  let v := postCount t a i d
  let K := used v p u (d-1) (d-1-c).toNat
  let o := owner v p u K
  have G : Geometry r p c h x m := geometry g
  have S : Shape v p u c d := afterCountShape g
  have pp := S.ordered.1
  have uc := S.ordered.2.1
  have cd := g.above
  have pos := G.positive
  have mi : m≤ i :=
    Nat.le_trans (offsetPrefix t c d (a (i+1)) (by have := g.below; omega))
      (g.layout.slots i g.index)
  have oc := (owner_info S (k:=K) (Nat.min_le_left _ _)).2.1
  have pe (z : Int) (ne : z≠p) : v z=b z := by simp [v,postCount,patch,b,j,m,p,r,h,x,c,ne]
  have finals (z : Int) (np : z≠p) (nc : z≠c) :
      donorTape t a i d z=frame v p d c o z := by
    change patch (patch (frame v p d c o) c 5) p 6 z=_
    simp [patch,np,nc]
  have unsuppressed (z : Int) (cz : z≤c) (oz : o<z) :
      frame v p d c o z=v z :=
    frameSame (by omega) (by omega)
  have noHeader (k : Nat) (ki : k< i) {z : Int} (za : a k<z) (zb : z<a (k+1)) :
      ∀ l<m, h l ≠ z := by
    intro l lm eq
    by_cases e : i-l≤k
    · have n : h l≤a k := by
        by_cases eq : i-l=k
        · simp [h,chosenHeaders,eq]
        · exact Int.le_of_lt (g.layout.order (i-l) k (by omega) (by have := g.index; omega))
      omega
    · have n : a (k+1)≤h l := by
        by_cases eq : i-l=k+1
        · simp [h,chosenHeaders,eq]
        · exact Int.le_of_lt (g.layout.order (k+1) (i-l) (by omega) (by have := g.index; omega))
      omega
  have bodyKeep (k : Nat) (ki : k< i) (jp : j≤k) {z : Int} (za : a k<z) (zb : z<a (k+1)) :
      v z=t z := by
    have zc : z<c := by
      by_cases eq : k+1=i
      · simpa [eq,c] using zb
      · have l := g.layout.order (k+1) i (by omega) (by have := g.index; omega)
        omega
    have pz : p<z := by
      by_cases eq : j=k
      · simpa [p,eq] using za
      · have l := g.layout.order j k (by omega) (by have := g.index; omega)
        omega
    rw [pe z (by omega)]
    have xne : ∀ l<m, x l≠z := by
      intro l lm eq
      have := G.stockBounds l (by omega)
      omega
    have e := keep (t:=r) (h:=h) (x:=x) (i:=m) (z:=z) (noHeader k ki za zb) xne
    simpa [b,r,clip,show z<d by omega] using e
  change Entry t v (donorTape t a i d) a j i d o
  refine
    { pivotIndex := by omega
      pivotHeader := by change patch (patch (frame v p d c o) c 5) p 6 p = 6; simp [patch]
      protectsPrefix := ?_
      pivotIdentified := fun _ zp zu => bodyKeep j (by omega) (by omega) zp zu
      pivot := ?_
      strictHeading := ?_
      strictBody := ?_
      lastHeading := ?_
      lastBody := ?_
      virgin := ?_ }
  · intro z zp
    rw [finals z (by omega) (by omega),frameSame (by omega) (by omega),pe z (by omega)]
    have e := keep (t:=r) (h:=h) (x:=x) (i:=m) (z:=z)
      (fun l lm eq => by have := (G.headBounds l lm).1; omega)
      (fun l lm eq => by have := G.stockBounds l (by omega); omega)
    simpa [b,r,clip,show z<d by omega] using e
  · intro z pz zu
    have e := bodyKeep j (by omega) (by omega) pz zu
    rw [finals z (by omega) (by omega)]
    change p<z at pz
    simp [frame,pz,e,show ¬ c<z by omega]
  · intro k jk ki
    have ap : p<a k := g.layout.order j k jk (by have := g.index; omega)
    have ac : a k<c := g.layout.order k i ki (by have := g.index; omega)
    have ku : u≤a k := by
      by_cases e : j+1=k
      · simp [u,e]
      · exact Int.le_of_lt (g.layout.order (j+1) k (by omega) (by have := g.index; omega))
    have eq : h (i-k)=a k := by
      simp [h,chosenHeaders,show i-(i-k)=k by omega]
    have kk := headPaint G (j:=i-k) (i:=m) (by omega) (by omega)
    rw [eq] at kk
    rw [finals _ (by omega) (by omega),unsuppressed _ (by omega) (by omega),pe _ (by omega)]
    exact kk
  · intro k jk ki z l r
    have ku : u≤a k := by
      by_cases e : j+1=k
      · simp [u,e]
      · exact Int.le_of_lt (g.layout.order (j+1) k (by omega) (by have := g.index; omega))
    have zc : z<c := by
      by_cases e : k+1=i
      · simpa [e,c] using r
      · have := g.layout.order (k+1) i (by omega) (by have := g.index; omega)
        omega
    rw [finals _ (by omega) (by omega),unsuppressed _ (by omega) (by omega)]
    exact bodyKeep k ki (by omega) l r
  · change patch (patch (frame v p d c o) c 5) p 6 c=5
    simp [patch,show c≠p by omega]
  · intro z cz zd
    change c<z at cz
    rw [finals _ (by omega) (by omega)]
    have oZ : o<z := by omega
    have ink := g.layout.body i g.index z cz (by have := g.below; omega)
    rcases ink with xx | rr
    · obtain ⟨l,lm,e⟩ := enumerate (t:=t) cz zd xx
      have zink := stockPaint G (i:=m) (j:=l) lm (by omega)
      change x l=z at e
      rw [e] at zink
      have ve : v z=5 := (pe _ (by omega)).trans zink
      simp [frame,show ¬ z≤o by omega,cz,zd,ve,xx]
    · have e := keep (t:=r) (h:=h) (x:=x) (i:=m) (z:=z)
        (fun l lm eq => by have := (G.headBounds l lm).2; omega)
        (fun l lm eq => by
          have ink := (offsetInfo (t:=t) (a:=c) (b:=d) lm).2.2
          change t (x l)=2 at ink
          rw [eq,rr] at ink
          omega)
      have ve : v z=3 := by
        rw [pe _ (by omega)]
        simpa [b,r,clip,zd,rr] using e
      simp [frame,show ¬ z≤o by omega,ve,rr]
  · intro z dz
    rw [finals _ (by omega) (by omega),frameSame (by omega) (by omega),pe _ (by omega)]
    have xd : x m=d := atEOF cd
    have e := keep (t:=r) (h:=h) (x:=x) (i:=m) (z:=z)
      (fun l lm eq => by have := (G.headBounds l lm).2; omega)
      (fun l lm eq => by
        have lt := stockOrder (t:=t) (a:=c) (b:=d) cd lm (Nat.le_refl m)
        change x l < x m at lt
        omega)
    simpa [b,r,clip,show ¬ z<d by omega] using e

theorem no31AfterR {t pre out : Int → Nat} {a : Nat → Int} {j i : Nat} {d o x y : Int}
    (ent : Entry t pre out a j i d o) (xp : a j<x) (yx : x<y) (yu : y<a (j+1))
    (rx : out x=3) (hy : t y=2 ∨ t y=3) : out y≠31 := by
  rw [ent.pivot x xp (by omega)] at rx
  rw [ent.pivot y (by omega) yu]
  by_cases io : x≤o ∧ t x=3
  · simp [io] at rx
  · simp only [io,if_false] at rx
    have xl : o<x := by omega
    have yz : ¬ (y≤o ∧ t y=3) := by omega
    rw [if_neg yz]
    omega

theorem toDonor {t : Int → Nat} {a : Nat → Int} {w i : Nat} {d : Int}
    (g : NonWarmCut t a w i d) :
    let b := (offsets t (a i) d).length
    let p := a (i-b)
    let u := a (i-b+1)
    let v := postCount t a i d
    let h := owner v p u (used v p u (d-1) (d-1-a i).toNat)
    Leg raw (C 19 (a w) t)
      (paidBeforeRefund t a w i d + paidRefund v p u (a i) d)
      (C 23 (p+1) (donorTape t a i d)) [] ∧
      Entry t v (donorTape t a i d) a (i-b) i d h :=
  ⟨fromCanonicalCut g,exactEntry g⟩

/-- Glue for a first-graph-cut proof; only the subsequent donor leg is a
    premise. Silent local legs cannot silently change the output list. -/
theorem composeDonor {t : Int → Nat} {a : Nat → Int} {w i : Nat} {d : Int}
    (g : NonWarmCut t a w i d) {n : Nat} {final : Config}
    (leg : let b := (offsets t (a i) d).length
      Leg raw (C 23 (a (i-b)+1) (donorTape t a i d)) n final []) :
    let b := (offsets t (a i) d).length
    Leg raw (C 19 (a w) t)
      (paidBeforeRefund t a w i d + paidRefund (postCount t a i d)
         (a (i-b)) (a (i-b+1)) (a i) d + n) final [] :=
  (toDonor g).1.comp leg

#print axioms composeDonor
#print axioms exactEntry
end Z2Prelude93DonorAdmission
