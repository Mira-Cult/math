import Z2DirectStockCommit
import Z2DirectStockCanonical
import Z2DirectStockStock
import Z2DonorSchedule93Exact
namespace Z2DirectStockDonorPaint
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold
open Z2DonorBody93Exact (Corridor rewriteRight rewriteRightOut)
open Z2DirectStockCanonical (paint)
open Z2DonorSchedule93Exact (committed)

/-- Donor-phase repaint: initial R within a strict unretired column is 5,
    but ordinary R is 3. LAST5 is intentionally not stock5. -/
def encode (t : Int → Nat) (x : Int) : Nat :=
  if t x=3 ∧ t (x-1)=1 then 5 else if t x=5 then 5 else if t x=14 then 4
    else Z2DirectStockStock.color (t x)

/-- Exact commit to the complete canonical tape, not merely the last head.
    The protected prefix is already canonical and the output contains no
    predecessor-1 R: each real emitted frame starts with X. -/
theorem commit {t : Int→Nat} {h : Int} (n : Nat) (stop : t h=5)
    (left : ∀ x, x<h → t x∈[0,2,3,6])
    (right : Corridor [1,2,3] t h (h+(n:Int)+1))
    (noTag : ∀ x,h<x→x<h+(n:Int)+1→t x=3→t (x-1)≠1)
    (blank : ∀ x,h+(n:Int)+1≤x→t x=0) :
    Trace (C 7 h (encode t)) (n+1)
      (C 11 (h+(n:Int)+1) (paint (committed t h n))) [] := by
  have ink : encode t h=5 := by simp [encode,stop]
  have clear : encode t (h+(n:Int)+1)=0 := by
    simp [encode,blank (h+(n:Int)+1) (by omega),Z2DirectStockStock.color]
  have good : Corridor [1,2,3] (encode t) h (h+(n:Int)+1) := by
    intro x lo hi
    have e := right x lo hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with v|v|v
    · simp [encode,v,Z2DirectStockStock.color]
    · simp [encode,v,Z2DirectStockStock.color]
    · simp [encode,v,noTag x lo hi v,Z2DirectStockStock.color]
  obtain ⟨b,run,eof,tag,inside,outside⟩ := Z2DirectStockCommit.finalCommit (encode t) h n ink clear good
  have exactTape : b=paint (committed t h n) := by
    funext x
    by_cases head:x=h
    · subst x
      rw [tag]
      change 7=Z2DirectStockCanonical.color (rewriteRight (patch t h 6) (h+1) n _ h)
      rw [rewriteRightOut (Or.inl (by omega))]
      simp [patch,Z2DirectStockCanonical.color]
    by_cases mid : h<x ∧ x<h+(n:Int)+1
    · rw [inside x mid.1 mid.2]
      have interval : h+1≤x ∧ x<h+1+(n:Int) := by omega
      have e := right x mid.1 mid.2
      simp only [List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with v|v|v
      · simp [encode,committed,paint,rewriteRight,patch,head,interval,v,
          Z2DirectStockCanonical.color,Z2DirectStockStock.color]
      · simp [encode,committed,paint,rewriteRight,patch,head,interval,v,
          Z2DirectStockCanonical.color,Z2DirectStockStock.color]
      · simp [encode,committed,paint,rewriteRight,patch,head,interval,v,noTag x mid.1 mid.2 v,
          Z2DirectStockCanonical.color,Z2DirectStockStock.color]
    · rw [outside x (by omega)]
      have off : rewriteRight (patch t h 6) (h+1) n (fun v=>if v=1 then 6 else v) x=t x := by
        rw [rewriteRightOut (by omega)]
        simp [patch,head]
      change encode t x=Z2DirectStockCanonical.color (committed t h n x)
      rw [show committed t h n x=t x from off]
      by_cases lt:x<h
      · have no : t (x-1)≠1 := by
          have v := left (x-1) (by omega)
          simp only [List.mem_cons,List.not_mem_nil,or_false] at v
          rcases v with v|v|v|v <;> rw [v] <;> decide
        have v := left x lt
        simp only [List.mem_cons,List.not_mem_nil,or_false] at v
        rcases v with v|v|v|v <;>
          simp [encode,v,no,Z2DirectStockStock.color,Z2DirectStockCanonical.color]
      · simp [encode,blank x (by omega),Z2DirectStockStock.color,Z2DirectStockCanonical.color]
  rwa [exactTape] at run
end Z2DirectStockDonorPaint
#print axioms Z2DirectStockDonorPaint.commit
