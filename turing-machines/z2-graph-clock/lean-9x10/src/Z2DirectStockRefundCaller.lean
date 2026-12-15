import Z2DirectStockRefund
import Z2Prelude93DonorAdapter
namespace Z2DirectStockRefundCaller
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold
open Z2DirectStockStock (color paint paintPatch)
open Z2DirectStockRefund (playSafe)
open Z2RefundProducer Z2RefundExact Z2CanonicalCut
open Z2Prelude93DonorAdmission Z2RefundLink
/-- The LAST glyph is physical 5, distinct from the transient stock glyph 4
    which encodes the same logical 5 while debt is live. -/
def outPaint (t : Int→Nat) (c : Int) := patch (paint t) c 5
variable {t : Int→Nat} {p u c E : Int} (g : Shape t p u c E)
include g in
theorem fromShapeSafe :
    let n := (E-1-c).toNat
    let cmd := command t p u c (E-1)
    Trace (C 17 (E-1) (paint t)) (playCost cmd (E-1) n + (1+(c-p).toNat))
      (C 7 (p+1) (strip (outPaint (finalTape t p u c E) c) (p+1) c due)) [] := by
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
  let a := playTape cmd t (E-1) n
  let b := patch (paint a) c 5
  have first : Trace (C 17 c (paint a)) 1 (C 6 (c-1) b) [] := by
    have rd : paint a c=2 := by simp [paint,a,lc,color]
    have leg := Z2DirectStockStock.kick (h':=c-1) rd
      (show Z2DirectStockCold.raw 17 2=some ⟨5,.left,.work 6,none⟩ by decide) rfl
    exact leg
  have atP : b p=7 := by
    have eqp : frame t p E c o p=27 := (frameSame (by omega) (by omega)).trans g.pivot
    have bb : b p=paint a p := by simp [b,patch,show p≠c by omega]
    have aa : a p=frame t p E c o p := congrArg (fun z : Int→Nat=>z p) eq
    simp [bb,paint,aa,eqp,color]
  let m := (c-1-p).toNat
  have eqm : p+(m:Int)=c-1 := by dsimp [m]; omega
  have mid := pivotOwner b p m atP (by
    intro x lo hi
    have hi' : x<c := by omega
    have eqb : b x=paint a x := by simp [b,patch,show x≠c by omega]
    have hh : a x=frame t p E c o x := congrArg (fun z : Int→Nat=>z x) eq
    rcases vv x lo hi' with e|e|e|e <;> simp [eqb,paint,hh,e,color])
  rw [eqm,show p+1+(m:Int)=c by omega] at mid
  have post := first.comp mid
  change Leg Z2DirectStockCold.raw (C 17 c (paint a)) (1+(m+1)) (C 7 (p+1) (patch (strip b (p+1) c due) p 7)) [] at post
  have outEq : patch b p 7 = outPaint (patch (patch a c 5) p 6) c := by
    funext x
    by_cases ep:x=p
    · subst x; simp [outPaint,b,patch,paint,color,show p≠c by omega]
    · by_cases ec:x=c <;> simp [outPaint,b,patch,paint,ep,ec,show c≠p by omega]
  have repaint : patch (strip b (p+1) c due) p 7=strip (patch b p 7) (p+1) c due := by
    funext x
    by_cases e:x=p <;> simp [strip,patch,e]
  rw [show 1+(m+1)=1+(c-p).toNat by dsimp [m]; omega,repaint,outEq] at post
  have eq_a : a=frame t p E c o := eq
  have result := z.comp post
  change Trace (C 17 (E-1) (paint t)) (playCost cmd (E-1) n+(1+(c-p).toNat))
    (C 7 (p+1) (strip (outPaint (patch (patch a c 5) p 6) c) (p+1) c due)) [] at result
  rw [eq_a] at result
  exact result

theorem refundNative {t : Int→Nat} {a : Nat→Int} {w i : Nat} {d : Int}
    (g : NonWarmCut t a w i d) :
    let c := a i
    let b := (offsets t c d).length
    let p := a (i-b)
    let n := (d-1-c).toNat
    let v := postCount t a i d
    let cmd := command v p (a (i-b+1)) c (d-1)
    Trace (C 17 (d-1) (paint v)) (playCost cmd (d-1) n + (1+(c-p).toNat))
      (C 7 (p+1) (strip (outPaint (donorTape t a i d) c) (p+1) c due)) [] := by
  exact fromShapeSafe (afterCountShape g)

end Z2DirectStockRefundCaller
#print axioms Z2DirectStockRefundCaller.refundNative
