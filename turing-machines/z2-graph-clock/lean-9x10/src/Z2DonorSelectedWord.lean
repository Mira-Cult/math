import Z2DonorLastFence
import Z2PhysicalSelection

namespace Z2DonorSelectedWord
open Z2DonorLastFence Z2DonorPhysicalMask Z2CanonicalCut Z2HeadingCount93Exact
open Z2DonorPivotWord Z2PhysicalSelection NearXRCommitted NearTrailingXR
open YesMetaZFC.BMS

theorem inputBodyEq (t : Int→Nat) (a : Nat→Int) (i : Nat) :
    inputBody t a i=body t a i := by
  unfold inputBody body
  apply List.ext_getElem
  · simp [winLen]
  · intro j l r
    rw [List.getElem_map,List.getElem_range]
    exact (Z2DonorCommittedWord.readWindow _ _ _ j l).symm

theorem clipEq (m : Nat) (w : List Nat) :
    Z2DonorMaskWord.clip m w=NearXRCommitted.suppressFirst m w := by
  induction w generalizing m with
  | nil => rfl
  | cons a w ih => by_cases x : a=3 ∧ 0<m <;> simp [Z2DonorMaskWord.clip,NearXRCommitted.suppressFirst,x,ih]

theorem exactSourceParameters {t : Int→Nat} {a : Nat→Int} {w i : Nat} {d : Int}
    (g : NonWarmCut t a w i d) {A : ValidArray}
    (C : ExpansionContext A) (same : C.lastIndex=i)
    (rep : Encodes A.raw (body t a)) :
    let old := Z2DonorLastFence.retainedWord t (a i) d
    let b := (offsets t (a i) d).length
    (∃ k, body t a i=old++3::List.replicate k 2) ∧
      b=C.blockLength ∧ i-b=C.parentColumn ∧ Z2DonorMaskWord.rods old=C.maximalRow ∧
      payload (window (Z2Prelude93DonorAdmission.donorTape t a i d) (a (i-b)+1)
        (a (i-b+1)-(a (i-b)+1)).toNat) = suppressFirst C.maximalRow (body t a C.parentColumn) := by
  dsimp only
  let old := Z2DonorLastFence.retainedWord t (a i) d
  let b := (offsets t (a i) d).length
  let k := (a (i+1)-(d+1)).toNat
  have last : body t a i=old++3::List.replicate k 2 := by
    rw [←inputBodyEq]
    exact oldLast t a w i d g
  have last' : body t a C.lastIndex=old++3::List.replicate k 2 := by rw [same]; exact last
  obtain ⟨m,pc⟩ := lastRBinding C rep old k last'
  have xs : old.count 2=b := prefixXs t (a i) d
  have pe : i-b=C.parentColumn := by rw [←pc,same,xs]
  have bp : b=C.blockLength := by
    have lt := C.parentColumn_lt_lastIndex
    rw [same,←pe] at lt
    have slots := g.layout.slots i g.index
    have bound : b ≤ i := Nat.le_trans (offsetPrefix t (a i) d (a (i+1)) (Int.le_of_lt g.below)) slots
    simp only [ExpansionContext.blockLength,same,←pe]
    omega
  have rods := (rodsEq old).trans m
  refine ⟨⟨k,last⟩,bp,pe,rods,?_⟩
  have p := actualPivotPayload g
  change _=Z2DonorMaskWord.clip (Z2DonorMaskWord.rods old) (inputBody t a (i-b)) at p
  rw [rods,clipEq,inputBodyEq,pe] at p
  change payload (window _ (a (i-b)+1) (a (i-b+1)-(a (i-b)+1)).toNat) = _
  rwa [pe]

theorem actualCore {t : Int→Nat} {a : Nat→Int} {w i : Nat} {d : Int}
    (g : NonWarmCut t a w i d) {A : ValidArray}
    (C : ExpansionContext A) (same : C.lastIndex=i)
    (rep : Encodes A.raw (body t a)) :
    let c := a i
    let b := (offsets t c d).length
    let p := a (i-b)
    let u := a (i-b+1)
    let pre := retainedWord t c d
    let z := Z2Prelude93DonorAdmission.donorTape t a i d
    ∃ E' out steps ws, 0<steps ∧ (∀ x∈ws, Z2DonorSchedule93Exact.PlainBody x) ∧
      Z2WarmExact.Leg Z2Prelude93Ink13Canary.raw (Z2WarmExact.C 23 (p+1) z)
        steps (Z2WarmExact.C 19 E' out) [] ∧
      Z2DonorCommittedWord.ExactWord z out (p+1) u c d E' (C.blockLength-1) ws ∧
      (∃ k, body t a i=pre++3::List.replicate k 2) ∧
      b=C.blockLength ∧ i-b=C.parentColumn ∧
      payload (window z (p+1) (u-(p+1)).toNat)=suppressFirst C.maximalRow (body t a C.parentColumn) := by
  dsimp only
  obtain ⟨last,be,pe,_,mask⟩ := exactSourceParameters g C same rep
  have e := Z2Prelude93DonorAdmission.exactEntry g
  have entry := Z2Prelude93DonorAdapter.adapt g.layout g.index g.above g.below e
  obtain ⟨E',out,steps,ws,pos,plain,run,exactWord⟩ := Z2DonorCommittedWord.exactDonorWord entry
  have b0 := Z2InitialHeading93Exact.actualInitialCount g e
  have pi := e.pivotIndex
  have balance : i-(i-((offsets t (a i) d).length))-1=C.blockLength-1 := by
    have bound := Nat.le_trans (offsetPrefix t (a i) d (a (i+1)) (Int.le_of_lt g.below))
      (g.layout.slots i g.index)
    rw [←be]
    omega
  rw [b0,balance] at exactWord
  exact ⟨E',out,steps,ws,pos,plain,run,exactWord,last,be,pe,mask⟩

theorem retainedRead {t : Int→Nat} {a : Nat→Int} {w i : Nat} {d : Int}
    (g : NonWarmCut t a w i d) :
    let pre := retainedWord t (a i) d
    let z := Z2Prelude93DonorAdmission.donorTape t a i d
    Z2HeaderWave93Exact.Reads z (a i+1) pre ∧
      d=a i+1+(pre.length:Int) ∧ Z2DonorSchedule93Exact.PlainBody pre ∧
      pre.count 2=(offsets t (a i) d).length := by
  dsimp only
  let c := a i
  let n := (d-1-c).toNat
  let pre := retainedWord t c d
  let z := Z2Prelude93DonorAdmission.donorTape t a i d
  have ce : c<d := g.above
  have lr : pre.length=n := winLen _ _ _
  have endP : d=c+1+(pre.length:Int) := by rw [lr]; dsimp [n]; omega
  have pay : Z2HeaderWave93Exact.Reads t (c+1) pre := Z2DonorCommittedWord.readWindow _ _ _
  have owner := Z2Prelude93DonorAdmission.exactEntry g
  refine ⟨Z2DonorReach93Exact.transferRead pay ?_,endP,?_,prefixXs t c d⟩
  · intro x lo hi
    have v : c<x := by omega
    change x<c+1+(pre.length:Int) at hi
    have e : x<d := by omega
    exact owner.lastBody x v e
  · intro x hx
    obtain ⟨j,jl,eq⟩ := List.getElem_of_mem hx
    have v := pay j jl
    rw [eq] at v
    rw [←v]
    change j<pre.length at jl
    have q : c+1+(j:Int)<d := by omega
    exact g.layout.body i g.index _ (by dsimp [c]; omega) (by have := g.below; omega)

#print axioms retainedRead
#print axioms actualCore
#print axioms exactSourceParameters
end Z2DonorSelectedWord
