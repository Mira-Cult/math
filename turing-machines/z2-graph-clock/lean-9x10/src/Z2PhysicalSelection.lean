import NearPackedReassembly
import NearXRCommitted
import Z2Prelude93DonorAdapter

namespace Z2PhysicalSelection
open Z2CanonicalCut NearPackedReassembly NearTrailingXR NearXRCommitted
open Z2LexicalBM4Shadow

def body (t : Int → Nat) (a : Nat → Int) (i : Nat) : List Nat :=
  (List.range (a (i+1)-(a i+1)).toNat).map (fun j : Nat => t (a i+1+j))

theorem bodyMember {t : Int → Nat} {a : Nat → Int} {i r : Nat} :
    r ∈ body t a i ↔ ∃ z, a i  <  z ∧ z  <  a (i+1) ∧ t z=r := by
  constructor
  · intro e
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp e
    have jr := List.mem_range.mp h
    exact ⟨a i+1+(j:Int),by omega,by omega,rfl⟩
  · rintro ⟨z,l,u,h⟩
    let j := (z-(a i+1)).toNat
    have e : a i+1+(j:Int)=z := by dsimp [j]; omega
    apply List.mem_map.mpr
    exact ⟨j,List.mem_range.mpr (by dsimp [j]; omega),e ▸ h⟩

theorem selectedRootR {A : Matrix} {a : Nat → Int} {t : Int → Nat} {H : Nat}
    (root : Rooted H A) (pos : 0 < H) (rep : Encodes A (body t a)) :
    ∃ z, a 1  <  z ∧ z  <  a 2 ∧ t z=3 := by
  obtain ⟨tail,e⟩ := root.1
  have w : 1 < A.length := by simp [e]
  have p : parent A 0 1=some 0 := by
    simp [e,parent,greatestBelow,entryLt,entry,pos]
  have hit := (rep 1 w 0).trans p
  have len := (List.getElem?_eq_some_iff.mp hit).1
  rw [traceLength] at len
  exact bodyMember.mp (List.count_pos_iff.mp len)

theorem traceEmptyIfNoR {t : Int → Nat} {a : Nat → Int} {i : Nat}
    (no : ∀ z, a i < z → z < a (i+1) → t z≠3) :
    parentTrace i 0 (body t a i)=[] := by
  have h : 3 ∉ body t a i := by
    intro e
    obtain ⟨z,l,u,r⟩ := bodyMember.mp e
    exact no z l u r
  apply List.length_eq_zero_iff.mp
  rw [traceLength]
  exact List.count_eq_zero_of_not_mem h

theorem latestInRange (t : Int → Nat) (lo hi : Int)
    (existsR : ∃ z, lo ≤ z ∧ z < hi ∧ t z=3) :
    ∃ d, lo ≤ d ∧ d < hi ∧ t d=3 ∧ ∀ z, d < z → z < hi → t z≠3 := by
  let P : Nat → Bool := fun j => t (lo+(j:Int))==3
  let n := (hi-lo).toNat
  obtain ⟨z,l,r,e⟩ := existsR
  have ex : ∃ j < n, P j=true := by
    refine ⟨(z-lo).toNat,by dsimp [n]; omega,?_⟩
    change (t (lo+((z-lo).toNat:Int)) == 3)=true
    rw [show lo+((z-lo).toNat:Int)=z by omega,e]
    rfl
  cases ht : YesMetaZFC.BMS.greatestBelow? n P with
  | none =>
    obtain ⟨j,jb,p⟩ := ex
    have q := (YesMetaZFC.BMS.greatestBelow?_eq_none_iff.mp ht) j jb
    rw [p] at q
    cases q
  | some j =>
    have jb := YesMetaZFC.BMS.greatestBelow?_some_lt ht
    have rr := YesMetaZFC.BMS.greatestBelow?_some_satisfies ht
    refine ⟨lo+(j:Int),by omega,by dsimp [n] at jb; omega,by simpa [P] using rr,?_⟩
    intro z l r ink
    let k := (z-lo).toNat
    have d : lo+(k:Int)=z := by dsimp [k]; omega
    have h := YesMetaZFC.BMS.greatestBelow?_some_isGreatest ht k
      (by dsimp [k,n]; omega) (by simp [P,d,ink])
    omega

theorem physicalLastLive {A : Matrix} {a : Nat → Int} {t : Int → Nat} {H : Nat}
    (layout : Canonical t a A.length) (root : Rooted H A) (pos : 0 < H)
    (rep : Encodes A (body t a)) :
    ∃ i d, LastLive A i ∧ a i < d ∧ d < a (i+1) ∧ t d=3 ∧
      ∀ z, d < z → z < a A.length → t z≠3 := by
  have ilo := layout.widthPositive
  have sl : a 2 ≤ a A.length := by
    by_cases e : A.length=2
    · simp [e]
    · exact Int.le_of_lt (layout.order 2 _ (by omega) (by omega))
  obtain ⟨r,ar,br,rx⟩ := selectedRootR root pos rep
  obtain ⟨d,ld,hd,rd,last⟩ := latestInRange t (a 1) (a A.length)
    ⟨r,by omega,by omega,rx⟩
  obtain ⟨i,iw,il,ih⟩ := locate a A.length d layout.order
    (by have := layout.order 0 1 (by omega) (by omega); omega) hd
  have ilt : a i < d := by
    have ne : a i≠d := by intro e; have h := layout.heading i iw; rw [e,rd] at h; omega
    omega
  have ip : 1 ≤ i := by
    by_cases e : i=0
    · simp [e] at ih
      omega
    · omega
  have hit : 3∈body t a i := bodyMember.mpr ⟨d,ilt,ih,rd⟩
  have nonempty : 0 < (parentTrace i 0 (body t a i)).length := by
    rw [traceLength]
    exact List.count_pos_iff.mpr hit
  let j := (parentTrace i 0 (body t a i))[0]'nonempty
  have hj : (parentTrace i 0 (body t a i))[0]?=some j := List.getElem?_eq_getElem nonempty
  have link : parent A 0 i=some j := (rep i iw 0).symm.trans hj
  have anc : ancestor A 0 j i=true := by
    rw [LegacySeed.Raw.parentEq] at link
    rw [LegacySeed.Raw.ancEq]
    exact YesMetaZFC.BMS.direct_parent_isAncestor link
  obtain ⟨p,tp,_,_⟩ := Z2LexicalBM4ShadowTotal.topAt_of_ancestor anc
  refine ⟨i,d,⟨ip,iw,by rw [tp]; simp,?_⟩,ilt,ih,rd,last⟩
  intro j ij jw row
  have h : parentTrace j 0 (body t a j)=[] := traceEmptyIfNoR (by
    intro z l u
    have q : a (i+1) ≤ a j := by
      by_cases e : i+1=j
      · simp [e]
      · exact Int.le_of_lt (layout.order (i+1) j (by omega) (by omega))
    have r : a (j+1) ≤ a A.length := by
      by_cases e : j+1=A.length
      · simp [e]
      · exact Int.le_of_lt (layout.order (j+1) _ (by omega) (by omega))
    exact last z (by omega) (by omega))
  have q := rep j jw row
  rw [h] at q
  simpa using q.symm

theorem takeEncoding {A : Matrix} {W : Nat → List Nat} (rep : Encodes A W) (k : Nat) :
    Encodes (A.take k) W := by
  intro i hi row
  simp only [List.length_take] at hi
  have ka : i < k := by omega
  have ia : i < A.length := by omega
  rw [takeParents ka ia,rep i ia row]

#print axioms physicalLastLive
end Z2PhysicalSelection
