import Z2DonorMaskWord
import Z2Prelude93DonorAdmission
set_option linter.unnecessarySimpa false

namespace Z2DonorPhysicalMask
open Z2DonorCommittedWord Z2DonorMaskWord Z2HeadingCount93Exact Z2CanonicalCut Z2RefundProducer Z2DonorPivotWord

theorem windowSnoc (t : Int→Nat) (h : Int) (i : Nat) :
    window t h (i+1)=window t h i++[t (h+(i:Int))] := by
  rw [winMeet]
  rfl

theorem rodsAppend (a b : List Nat) : rods (a++b)=rods a+rods b := by
  induction a with
  | nil => simp [rods]
  | cons a w ih => simp [rods,ih,Nat.add_assoc]

def loc (t : Int→Nat) (h : Int) (n : Nat) :=
  (List.range n).filter (fun i : Nat => t (h+(i:Int))==3)

theorem countLoc (t : Int→Nat) (h : Int) (n : Nat) :
    (loc t h n).length=rods (window t h n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [windowSnoc,rodsAppend]
    unfold loc
    rw [List.range_succ,List.filter_append,List.length_append]
    change (loc t h n).length + _=_
    by_cases r:t (h+(n:Int))=3 <;> simp [ih,rods,r]

theorem locSelected (t : Int→Nat) (h : Int) (n i : Nat)
    (hi : i<n) (r : t (h+(i:Int))=3) :
    ∃ k : (loc t h i).length<(loc t h n).length, (loc t h n)[(loc t h i).length]'k=i := by
  have e : n=(i+1)+(n-(i+1)) := by omega
  have split : loc t h n = (loc t h i ++ [i]) ++
       ((List.range (n-(i+1))).map (fun x=>i+1+x)).filter (fun x : Nat=>t (h+(x:Int))==3) := by
    unfold loc
    conv => lhs; rw [e,List.range_add,List.range_succ,List.filter_append,List.filter_append]
    simp [r]
  have k : (loc t h i).length<(loc t h n).length := by rw [split]; simp
  refine ⟨k,?_⟩
  apply (List.getElem_eq_iff k).2
  rw [split]
  simp

theorem takeWindow (t : Int→Nat) (h : Int) (n i : Nat) (b : i≤n) :
    (window t h n).take i=window t h i := by
  have q := winMeet t h i (n-i)
  rw [Nat.add_sub_of_le b] at q
  rw [q]
  simpa [winLen] using List.take_length_append (l₁:=window t h i) (l₂:=window t (h+(i:Int)) (n-i))

theorem offsetLoc (t : Int→Nat) (p u : Int) :
    offsets (red t) p u=loc t (p+1) (u-(p+1)).toNat := by
  unfold offsets loc
  congr 1
  ext i
  by_cases e : t (p+1+(i:Int))=3 <;> simp [red,e]

theorem addrRank {t : Int→Nat} {p u : Int} {i : Nat}
    (ib : i<(u-(p+1)).toNat) (r : t (p+1+(i:Int))=3) :
    let k := rods (window t (p+1) i)
    k<supply t p u ∧ addr t p u k=p+1+(i:Int) := by
  let l := loc t (p+1) i
  have z := locSelected t (p+1) _ i ib r
  obtain ⟨bound,eq⟩ := z
  have b : l.length<supply t p u := by unfold supply; rw [offsetLoc]; exact bound
  have val : addr t p u l.length=p+1+(i:Int) := by
    unfold addr stockAt
    rw [List.getElem?_eq_getElem b]
    simp only [Option.getD_some]
    congr 2
    simpa only [offsetLoc] using eq
  have c : l.length=rods (window t (p+1) i) := countLoc .. 
  simpa only [c] using And.intro b val

theorem ownerIff {t : Int→Nat} {p u cut E : Int}
    (g : Shape t p u cut E) {i k : Nat} (ib : i<(u-(p+1)).toNat)
    (r : t (p+1+(i:Int))=3) (kb : k≤supply t p u) :
    p+1+(i:Int)≤owner t p u k ↔ rods (window t (p+1) i)<k := by
  obtain ⟨b,a⟩ := addrRank ib r
  let j := rods (window t (p+1) i)
  change j<supply t p u at b
  change addr t p u j=p+1+(i:Int) at a
  change p+1+(i:Int)≤owner t p u k ↔ j<k
  by_cases k0:k=0
  · subst k; simp [owner]; omega
  · rw [owner,if_neg k0,←a]
    by_cases left:j<k
    · by_cases e:j=k-1
      · simp [e]; omega
      · have cmp := addr_order g (i:=j) (j:=k-1) (by omega) (by omega)
        simp [left,Int.le_of_lt cmp]
    · have cmp := addr_order g (i:=k-1) (j:=j) (by omega) (by omega)
      simp [left,Int.not_le_of_gt cmp]

theorem markedWindow {t orig v : Int→Nat} {p u cut E : Int}
    (g : Shape t p u cut E) {k : Nat} (kb : k≤supply t p u)
    (identify : ∀ x,p<x→x<u→t x=orig x)
    (marked : ∀ x,p<x→x<u→v x=if x≤owner t p u k ∧ orig x=3 then 31 else orig x) :
    let n := (u-(p+1)).toNat
    window v (p+1) n = maskWord k (window orig (p+1) n) := by
  dsimp
  apply List.ext_getElem
  · simp [maskLength,winLen]
  intro i il ir
  let n := (u-(p+1)).toNat
  have ii : i<n := by simpa only [winLen] using il
  have xlo : p<p+1+(i:Int) := by omega
  have xhi : p+1+(i:Int)<u := by dsimp [n] at ii; omega
  have iv : i<(window orig (p+1) n).length := by rwa [winLen]
  rw [←readWindow v (p+1) n i il,maskAt k _ i iv,marked _ xlo xhi,
    ←readWindow orig (p+1) n i iv,takeWindow _ _ _ _ (by omega)]
  by_cases r : orig (p+1+(i:Int))=3
  · have old : t (p+1+(i:Int))=3 := (identify _ xlo xhi).trans r
    have pfx : window t (p+1) i=window orig (p+1) i :=
      winExt (fun x lo hi=>identify x (by omega) (by omega))
    have reg := ownerIff g ii old kb
    rw [pfx] at reg
    simp [r,reg]
  · simp [r]

theorem requestedWindow (t : Int→Nat) (h : Int) (n : Nat) :
    requested t (h+(n:Int)-1) n=rods (window t h n) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    have hEq : h+((n+1:Nat):Int)-1-n=h := by omega
    have pEq : h+((n+1:Nat):Int)-1=(h+1)+(n:Int)-1 := by omega
    rw [requested,hEq,pEq,ih (h+1)]
    simp [window,rods,Nat.add_comm]

theorem countRodsCongrats {t v : Int→Nat} {h : Int} {n : Nat}
    (eq : ∀ x,h≤x→x<h+(n:Int)→(t x=3↔v x=3)) :
    rods (window t h n)=rods (window v h n) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    have e := eq h (by omega) (by omega)
    simp only [window,rods,e]
    rw [ih (fun x low high=>eq x (by omega) (by omega))]

theorem postCountRod {t : Int→Nat} {a : Nat→Int} {w i : Nat} {d x : Int}
    (g : NonWarmCut t a w i d) (cl : a i<x) (xl : x<d) :
    Z2RefundLink.postCount t a i d x=3↔t x=3 := by
  let c := a i
  let b := (offsets t c d).length
  let p := a (i-b)
  let hs := chosenHeaders a i
  let xs := stockAt t c d
  have pLe : p≤c := by
    by_cases eq : i-b=i
    · simp [p,c,eq]
    · exact Int.le_of_lt (g.layout.order _ _ (by omega) (by have := g.index; omega))
  have app : Z2RefundLink.postCount t a i d x =
      Z2CountedExact.burnTape (Z2CanonicalCut.clip t d) hs xs b x := by
    simp [Z2RefundLink.postCount,c,b,p,hs,xs,Z2WarmExact.patch,show x≠p by omega]
  rw [app]
  rcases Z2CountedProducer.view (Z2CanonicalCut.clip t d) hs xs b x with ⟨v,j,jb,eh⟩|⟨v,j,jb,es⟩|v
  · have bound : hs j≤c := by
      by_cases eq : i-j=i
      · simp [hs,chosenHeaders,c,eq]
      · exact Int.le_of_lt (g.layout.order _ _ (by omega) (by have := g.index; omega))
    omega
  · have v2 : t x=2 := by
      rw [←es]
      exact (offsetInfo jb).2.2
    rw [v,v2]
    decide
  · simpa [v,Z2CanonicalCut.clip,xl]

theorem actualPivotPayload {t : Int→Nat} {a : Nat→Int} {w i : Nat} {d : Int}
    (g : NonWarmCut t a w i d) :
    let c := a i
    let b := (offsets t c d).length
    let p := a (i-b)
    let u := a (i-b+1)
    let n := (u-(p+1)).toNat
    payload (window (Z2Prelude93DonorAdmission.donorTape t a i d) (p+1) n) =
      Z2DonorMaskWord.clip (rods (window t (c+1) (d-1-c).toNat)) (window t (p+1) n) := by
  dsimp only
  let c := a i
  let b := (offsets t c d).length
  let p := a (i-b)
  let u := a (i-b+1)
  let pre := Z2RefundLink.postCount t a i d
  let k := used pre p u (d-1) (d-1-c).toNat
  let out := Z2Prelude93DonorAdmission.donorTape t a i d
  let n := (u-(p+1)).toNat
  change payload (window out (p+1) n) =
    Z2DonorMaskWord.clip (rods (window t (c+1) (d-1-c).toNat)) (window t (p+1) n)
  have S : Shape pre p u c d := Z2RefundLink.afterCountShape g
  have actual := Z2Prelude93DonorAdmission.exactEntry g
  have pp : i-b<i := actual.pivotIndex
  have ord := S.ordered
  have sub := markedWindow S (k:=k) (Nat.min_le_left _ _)
    actual.pivotIdentified actual.pivot
  change window out (p+1) n=maskWord k (window t (p+1) n) at sub
  have pw : Z2DonorSchedule93Exact.PlainBody (window t (p+1) n) := by
    intro x hx
    have slope := g.layout.body (i-b) (by have := g.index; omega)
    obtain ⟨j,jb,ej⟩ := List.getElem_of_mem hx
    have v := readWindow t (p+1) n j jb
    rw [ej] at v
    rw [←v]
    rw [winLen] at jb
    exact slope _ (by dsimp [p]; omega) (by dsimp [n,u,p] at *; omega)
  have supplyEq : supply pre p u=rods (window t (p+1) n) := by
    unfold supply
    rw [offsetLoc,countLoc]
    have ident : ∀ x,p<x→x<u→pre x=t x := actual.pivotIdentified
    have nonneg : 0≤u-(p+1) := by omega
    exact congrArg rods (winExt (fun x lo hi=>ident x (by omega) (by omega)))
  have rr : requested pre (d-1) (d-1-c).toNat=rods (window t (c+1) (d-1-c).toNat) := by
    have start : c+1+(((d-1-c).toNat):Int)-1=d-1 := by omega
    have letQ := requestedWindow pre (c+1) (d-1-c).toNat
    rw [start] at letQ
    rw [letQ]
    apply countRodsCongrats
    intro x lo hi
    exact postCountRod g (by omega) (by omega)
  rw [sub,payloadMask k _ pw]
  change Z2DonorMaskWord.clip (min (supply pre p u) (requested pre (d-1) (d-1-c).toNat)) _ = _
  rw [supplyEq,rr,Nat.min_comm,clipSaturated]

#print axioms actualPivotPayload
#print axioms markedWindow
#print axioms addrRank
#print axioms ownerIff
end Z2DonorPhysicalMask
