import NearFenceResidual

namespace NearPackedCut
open Z2LexicalBM4Shadow NearFirstFence
open NearCapOneTermination (walk)

/-- The tape's warm installation consists of a stock source move already,
    not the unexpanded N_H configuration. -/
theorem nearRestart (H : Nat) (pos : 0<H) :
    expand (NearGeneratedRoute.near H) 1 =
      [List.replicate H 0,List.replicate H 1,List.replicate H 1] := by
  have roots : NearGeneratedRoute.near H = NearParent.matrix H 1 0 := by
    simp [NearGeneratedRoute.near,NearParent.matrix,NearParent.lastCol]
  rw [roots,NearPayload.expandFromHigh H 1 (by decide) (by omega)]
  simp [NearParent.matrix,NearParent.lastCol]

/-- H=2 is the earliest distinguishing input: dense first move does not
    give the matrix represented by the actual near restart. -/
example :
    expand [ [0,0],[1,1],[2,2] ] 1 = [ [0,0],[1,1],[2,1] ] ∧
    expand (NearGeneratedRoute.near 2) 1 = [ [0,0],[1,1],[1,1] ] := by decide

inductive DropRun : Matrix → Nat → Matrix → Prop
  | stay (a : Matrix) : DropRun a 0 a
  | pop {a n b} (above : 2<a.length) (parentless : topAt a (a.length-1)=none)
      (tail : DropRun (expand a 1) n b) : DropRun a (n+1) b

theorem DropRun.endpoint {a b : Matrix} {n : Nat} (d : DropRun a n b) :
    walk n a = b := by
  induction d with
  | stay _ => rfl
  | pop _ _ _ ih => exact ih

/-- The next packed caller leg, either to the width-two fence, or through
    the first actual copy. A copy leg is never a pure stutter. -/
inductive NextLeg : Matrix → Nat → Matrix → Prop
  | fence {a b n} (pops : DropRun a n b) (width : b.length=2) : NextLeg a n b
  | grow {a c k} (pops : DropRun a k c) (above : 2<c.length)
      (pivot : topAt c (c.length-1) ≠ none) : NextLeg a (k+1) (expand c 1)

theorem prependPop {a b : Matrix} {n : Nat} (above : 2<a.length)
    (parentless : topAt a (a.length-1)=none) (l : NextLeg (expand a 1) n b) :
    NextLeg a (n+1) b := by
  cases l with
  | fence pops width => exact .fence (.pop above parentless pops) width
  | grow pops hi pivot => exact .grow (.pop above parentless pops) hi pivot

theorem firstLeg {a b : Matrix} {n : Nat} (t : FirstFence a n b) :
    ∃ k c, k≤n ∧ NextLeg a k c ∧ FirstFence c (n-k) b := by
  induction t with
  | @hit a width => exact ⟨0,a,by omega,.fence (.stay a) width,by simpa using FirstFence.hit width⟩
  | @move a n b above tail ih =>
    by_cases p : topAt a (a.length-1)=none
    · obtain ⟨k,c,le,l,rest⟩ := ih
      exact ⟨k+1,c,by omega,prependPop above p l,by simpa using rest⟩
    · exact ⟨1,expand a 1,by omega,.grow (.stay a) above p,by simpa using tail⟩

#print axioms nearRestart
#print axioms firstLeg
end NearPackedCut
