import Z2Reply97Refund
import Z2Reply97Detour
import Z2Prelude93DonorAdapter
namespace Z2Reply97RefundCaller
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Reply97Normal Z2Reply97Refund Z2Reply97Ownership Z2Reply97DonorBinding
open Z2Reply97Detour
open Z2RefundProducer Z2RefundExact Z2CanonicalCut
open Z2Prelude93DonorAdmission Z2RefundLink
variable {t : Int→Nat} {p u c E : Int} (g : Shape t p u c E)
include g in
theorem fromShapeSafe :
    let n := (E-1-c).toNat
    let cmd := command t p u c (E-1)
    Bound (cut 6 (E-1) t) (playCost cmd (E-1) n + (1+(c-p).toNat))
      (cut 42 (p+1) (finalTape t p u c E)) := by
  let n := (E-1-c).toNat
  let cmd := command t p u c (E-1)
  let k := used t p u (E-1) n
  let o := owner t p u k
  have ord := g.ordered
  have length : E-1-(n:Int)=c := by dsimp [n]; omega
  obtain ⟨ok,eq⟩ := runtime g n (by omega)
  rw [length] at eq
  have kb : k≤supply t p u := Nat.min_le_left _ _
  have oo := owner_info g kb
  have vv (z : Int) (pz : p<z) (zc : z<c) :
      frame t p E c o z=1 ∨ frame t p E c o z=2 ∨
        frame t p E c o z=3 ∨ frame t p E c o z=31 := by
    by_cases e : p<z ∧ z≤o ∧ t z=3
    · exact Or.inr (Or.inr (Or.inr (by simp [frame,e])))
    · have r : ¬ (c<z ∧ z<E ∧ t z=5) := by omega
      simpa only [frame,e,r,if_false] using
        (g.interior z pz (by omega)).elim Or.inl
          (fun q => Or.inr (q.elim Or.inl (fun r => Or.inr (Or.inl r))))
  have lc : playTape cmd t (E-1) n c=1 := by
    rw [eq]
    exact (frameSame (by dsimp [o,k] at *; omega) (by omega)).trans g.cutoff
  have z := playSafe cmd t (E-1) n ok
  rw [length] at z
  have post := publishToDetour (playTape cmd t (E-1) n) p c (by omega) lc
      (by rw [eq]; exact (frameSame (by omega) (by omega)).trans g.pivot)
      (by intro z zp zc; rw [eq]; exact vv z zp zc)
  have result := z.1.comp post
  rw [eq] at result
  exact result

theorem refundNative {t : Int→Nat} {a : Nat→Int} {w i : Nat} {d : Int}
    (g : NonWarmCut t a w i d) :
    let c := a i
    let b := (offsets t c d).length
    let p := a (i-b)
    let n := (d-1-c).toNat
    let v := postCount t a i d
    let cmd := command v p (a (i-b+1)) c (d-1)
    Bound (cut 6 (d-1) v) (playCost cmd (d-1) n + (1+(c-p).toNat))
      (cut 42 (p+1) (donorTape t a i d)) := by
  exact fromShapeSafe (afterCountShape g)

end Z2Reply97RefundCaller
#print axioms Z2Reply97RefundCaller.refundNative
#print axioms Z2Reply97RefundCaller.fromShapeSafe
