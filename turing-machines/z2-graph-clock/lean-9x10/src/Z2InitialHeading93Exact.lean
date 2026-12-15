import Z2HeadingCount93Exact
import Z2Prelude93DonorAdapter

namespace Z2InitialHeading93Exact
open Z2WarmExact Z2CanonicalCut Z2Prelude93DonorAdmission Z2HeadingCount93Exact

theorem actualInitialCount {t pre out : Int → Nat} {a : Nat → Int} {w j i : Nat} {d o : Int}
    (g : NonWarmCut t a w i d) (e : Entry t pre out a j i d o) :
    Count out (a j+1) d=i-j-1 := by
  have jp := e.pivotIndex
  have wi := g.index
  have ob := g.below
  have cd := g.above
  have uj : a j < a (j+1) := g.layout.order j (j+1) (by omega) (by omega)
  have uc : a (j+1)≤a i := by
    by_cases q:j+1=i
    · simp [q]
    · exact Int.le_of_lt (g.layout.order (j+1) i (by omega) (by omega))
  have left : Count out (a j+1) (a (j+1))=0 := by
    apply countNone
    intro x l r
    rw [e.pivot x (by omega) r]
    have v := g.layout.body j (by omega) x (by omega) r
    split
    · decide
    · rcases v with k|k <;> simp [k]
  have middle : Count out (a (j+1)) (a i)=i-(j+1) := by
    have r := countIndexed out a (j+1) (i-(j+1))
      (fun k n => g.layout.order k (k+1) (by omega) (by unfold ranges at n; omega))
      (fun k n => e.strictHeading k (by unfold ranges at n; omega) (by unfold ranges at n; omega))
      (by
        intro k n x lo hi
        have ki : k<i := by unfold ranges at n; omega
        have jk : j<k := by unfold ranges at n; omega
        rw [e.strictBody k jk ki x lo hi]
        rcases g.layout.body k (by omega) x lo hi with k|k <;> simp [k])
    rwa [show j+1+(i-(j+1))=i by omega] at r
  have right : Count out (a i) d=0 := by
    apply countNone
    intro x l r
    by_cases h:x=a i
    · rw [h,e.lastHeading]; decide
    · rw [e.lastBody x (by omega) r]
      rcases g.layout.body i wi x (by omega) (by omega) with k|k <;> simp [k]
  rw [countSplit out (by omega : a j+1≤a (j+1)) (by omega : a (j+1)≤d),left,
      countSplit out uc (by omega : a i≤d),middle,right]
  omega

#print axioms actualInitialCount
end Z2InitialHeading93Exact
