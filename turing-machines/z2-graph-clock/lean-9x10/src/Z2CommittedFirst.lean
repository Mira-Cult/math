import Z2CommittedRoster

namespace Z2CommittedFirst
open Z2DonorCommittedWord Z2DonorFold93 Z2DonorSchedule93Exact
open Z2HeaderWave93Exact Z2DonorLaterShape Z2CommittedAddress Z2CommittedRoster Z2DonorCreditOrdinal

theorem paidFirst {t z : Int→Nat} {h u c E U : Int} {B m : Nat}
    {ws : List (List Nat)} {pre pivot : List Nat}
    (out : ExactWord t z h u c E U B ws)
    (preRead : Reads t (c+1) pre) (prefixEnd : E=c+1+(pre.length:Int))
    (pc : PlainBody pre) (qc : PlainBody (Z2DonorMaskWord.clip m pivot))
    (payload : Z2DonorPivotWord.payload (Z2HeadingCount93Exact.window t h (u-h).toNat)
      = Z2DonorMaskWord.clip m pivot) :
    let S := E+((Z2DonorMaskWord.clip m pivot).length:Int)
    z c=6 ∧ interval z c S=pre++Z2DonorMaskWord.clip m pivot := by
  dsimp
  have pref : Reads z (c+1) pre := by
    intro i hi
    rw [out.lastPrefix _ (by omega) (by omega),preRead i hi]
    rcases pc _ (List.getElem_mem hi) with p|p <;> simp [canonicalize,p]
  have copy := out.copy
  rw [List.map_append,payload,mapPlain qc] at copy
  have rr := (readsSplit copy).1
  rw [prefixEnd] at rr
  have a : Reads z (c+1) (pre++Z2DonorMaskWord.clip m pivot) := Z2DonorPivotWord.readsAppend pref rr
  have hd : Reads z c [6] := by
    intro i hi
    have iz : i=0 := by simpa using hi
    subst i
    simpa using out.cutoff
  have whole := Z2DonorPivotWord.readsAppend hd (by simpa using a)
  have len : E+((Z2DonorMaskWord.clip m pivot).length:Int)=c+1+((pre++Z2DonorMaskWord.clip m pivot).length:Int) := by
    simp only [prefixEnd,List.length_append,Int.natCast_add]; omega
  exact ⟨out.cutoff,exactInterval len whole⟩

theorem paidNewColumns {t z : Int→Nat} {a : Nat→Int} {h u E U : Int} {B m k : Nat}
    {ws : List (List Nat)} {pre pivot : List Nat}
    (out : ExactWord t z h u (a k) E U B ws)
    (preRead : Reads t (a k+1) pre) (preEnd : E=a k+1+(pre.length:Int))
    (pc : PlainBody pre) (qc : PlainBody (Z2DonorMaskWord.clip m pivot))
    (payload : Z2DonorPivotWord.payload (Z2HeadingCount93Exact.window t h (u-h).toNat)
      = Z2DonorMaskWord.clip m pivot)
    (ok : ∀ w∈ws, PlainBody w) :
    let S := E+((Z2DonorMaskWord.clip m pivot).length:Int)
    let rows := cloneRows (B+1) 0 ws
    let aa := join a k S rows
    aa (k+1+ws.length)=U ∧ z (aa k)=6 ∧
    interval z (aa k) (aa (k+1))=pre++Z2DonorMaskWord.clip m pivot ∧
    ∀ j (jl : j<ws.length), z (aa (k+1+j))=6 ∧
      interval z (aa (k+1+j)) (aa (k+1+(j+1)))=2::emit (B+1) (paint j ws[j]) := by
  dsimp
  have ⟨hd,body⟩ := paidFirst out preRead preEnd pc qc payload
  have endEq := (paidSuffix out ok).1
  rw [payload] at endEq
  refine ⟨?_,?_,?_,?_⟩
  · have e := join_end a k (E+((Z2DonorMaskWord.clip m pivot).length:Int)) (cloneRows (B+1) 0 ws)
    rw [cloneLen] at e endEq
    exact e.trans endEq.symm
  · simpa [join] using hd
  · rw [join_start]
    simpa [join] using body
  · intro j jl
    have p := paidClone out ok j jl
    rw [payload] at p
    simpa [join,show ¬ k+1+j≤k by omega,show ¬ k+1+(j+1)≤k by omega,
      show k+1+j-(k+1)=j by omega,show k+1+(j+1)-(k+1)=j+1 by omega] using p

end Z2CommittedFirst
#print axioms Z2CommittedFirst.paidNewColumns
#print axioms Z2CommittedFirst.paidFirst
