import Z2DonorOriginRows
import Z2Prelude93DonorAdapter

namespace Z2DonorOriginAdapter
open Z2DonorOriginRows Z2HeaderWave93Exact Z2CanonicalCut Z2DonorCommittedWord
open Z2Prelude93DonorAdapter

def original (t : Int→Nat) (a : Nat→Int) (i : Nat) : List Nat :=
    segment t (a i+1) (a (i+1)-(a i+1)).toNat

theorem originalRead {t pre q : Int→Nat} {a : Nat→Int} {j i w : Nat} {d o : Int}
    (g : Canonical t a w) (iw : i<w)
    (e : Z2Prelude93DonorAdmission.Entry t pre q a j i d o)
    (k : Nat) (jk : j<k) (ki : k<i) :
    a (k+1)=a k+(((1::original t a k).length):Int) ∧
    Reads q (a k) (1::original t a k) ∧
    Z2DonorSchedule93Exact.PlainBody (original t a k) := by
  have ord := g.order k (k+1) (by omega) (by omega)
  have len : (original t a k).length=(a (k+1)-(a k+1)).toNat := by
    simp [original,segment]
  have reach : a (k+1)=a k+1+((original t a k).length:Int) := by omega
  refine ⟨by simp; omega,?_,?_⟩
  · intro m hm
    cases m with
    | zero =>
      change q (a k+0)=1
      simpa only [Int.add_zero] using e.strictHeading k jk ki
    | succ m =>
      have ml : m<(original t a k).length := by simpa using hm
      have eq : a k+((m+1:Nat):Int)=(a k+1)+(m:Int) := by omega
      have r := segmentReads t (a k+1) (a (k+1)-(a k+1)).toNat m ml
      change q (a k+((m+1:Nat):Int))=(original t a k)[m]
      rw [eq,e.strictBody k jk ki _ (by omega) (by omega)]
      exact r
  · apply segmentPlain
    intro m hm
    rw [←len] at hm
    exact g.body k (by omega) _ (by omega) (by omega)

theorem columnsMember (f : Nat→List Nat) (j n : Nat) {x : List Nat}
    (mem : x∈columns f j n) : ∃ k, j≤k ∧ k<j+n ∧ x=f k := by
  induction n generalizing j with
  | zero => simp [columns] at mem
  | succ n ih =>
    rcases List.mem_cons.mp mem with e|e
    · exact ⟨j,by omega,by omega,e⟩
    · obtain ⟨k,l,r,eq⟩ := ih (j+1) e
      exact ⟨k,by omega,by omega,eq⟩

theorem fromAdmission {t pre q out : Int→Nat} {a : Nat→Int} {j i w B : Nat}
    {d o U : Int} {ws : List (List Nat)}
    (g : Canonical t a w) (iw : i<w)
    (e : Z2Prelude93DonorAdmission.Entry t pre q a j i d o)
    (run : ExactWord q out (a j+1) (a (j+1)) (a i) d U B ws)
    (ok : ∀ v∈ws, Z2DonorSchedule93Exact.PlainBody v) :
    ws.length=i-(j+1) ∧ ∀ l (lw : l<ws.length), original t a (j+1+l)=2::ws[l] := by
  have ji := e.pivotIndex
  have ring : j+1+(i-(j+1))=i := by omega
  have rr : ExactWord q out (a j+1) (a (j+1)) (a (j+1+(i-(j+1)))) d U B ws := by rwa [ring]
  have bind := originRoster (w:=original t a) rr ok
    (fun k l r => (originalRead g iw e k (by omega) (by omega)).1)
    (fun k l r => (originalRead g iw e k (by omega) (by omega)).2.1)
    (by
      intro x hx y hy
      obtain ⟨k,l,r,rfl⟩ := columnsMember _ _ _ hx
      rcases (originalRead g iw e k (by omega) (by omega)).2.2 y hy with z|z <;> omega)
  exact originAt bind

end Z2DonorOriginAdapter
#print axioms Z2DonorOriginAdapter.fromAdmission
