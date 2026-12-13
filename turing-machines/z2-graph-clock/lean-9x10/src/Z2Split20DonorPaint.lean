import Z2Split20Commit
import Z2Split20Canonical
import Z2Split20Stock
import Z2DonorSchedule93Exact
namespace Z2Split20DonorPaint
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Split20Cold
open Z2DonorBody93Exact (Corridor rewriteRight rewriteRightOut)
open Z2Split20Canonical (paint)
open Z2DonorSchedule93Exact (committed)

/-- Donor-phase repaint: initial R within a strict unretired column is 5,
    but ordinary R is 3. LAST5 is intentionally not stock5. -/
def encode (t : Int → Nat) (x : Int) : Nat :=
  if t x=3 ∧ t (x-1)=1 then 5 else if t x=5 then 5 else if t x=14 then 4
    else Z2Split20Stock.color (t x)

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
    simp [encode,blank (h+(n:Int)+1) (by omega),Z2Split20Stock.color]
  have good : Corridor [1,2,3] (encode t) h (h+(n:Int)+1) := by
    intro x lo hi
    have e := right x lo hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with v|v|v
    · simp [encode,v,Z2Split20Stock.color]
    · simp [encode,v,Z2Split20Stock.color]
    · simp [encode,v,noTag x lo hi v,Z2Split20Stock.color]
  obtain ⟨b,run,eof,tag,inside,outside⟩ := Z2Split20Commit.finalCommit (encode t) h n ink clear good
  have exactTape : b=paint (committed t h n) := by
    funext x
    by_cases head:x=h
    · subst x
      rw [tag]
      change 7=Z2Split20Canonical.color (rewriteRight (patch t h 6) (h+1) n _ h)
      rw [rewriteRightOut (Or.inl (by omega))]
      simp [patch,Z2Split20Canonical.color]
    by_cases mid : h<x ∧ x<h+(n:Int)+1
    · rw [inside x mid.1 mid.2]
      have interval : h+1≤x ∧ x<h+1+(n:Int) := by omega
      have e := right x mid.1 mid.2
      simp only [List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with v|v|v
      · simp [encode,committed,paint,rewriteRight,patch,head,interval,v,
          Z2Split20Canonical.color,Z2Split20Stock.color]
      · simp [encode,committed,paint,rewriteRight,patch,head,interval,v,
          Z2Split20Canonical.color,Z2Split20Stock.color]
      · simp [encode,committed,paint,rewriteRight,patch,head,interval,v,noTag x mid.1 mid.2 v,
          Z2Split20Canonical.color,Z2Split20Stock.color]
    · rw [outside x (by omega)]
      have off : rewriteRight (patch t h 6) (h+1) n (fun v=>if v=1 then 6 else v) x=t x := by
        rw [rewriteRightOut (by omega)]
        simp [patch,head]
      change encode t x=Z2Split20Canonical.color (committed t h n x)
      rw [show committed t h n x=t x from off]
      by_cases lt:x<h
      · have no : t (x-1)≠1 := by
          have v := left (x-1) (by omega)
          simp only [List.mem_cons,List.not_mem_nil,or_false] at v
          rcases v with v|v|v|v <;> rw [v] <;> decide
        have v := left x lt
        simp only [List.mem_cons,List.not_mem_nil,or_false] at v
        rcases v with v|v|v|v <;>
          simp [encode,v,no,Z2Split20Stock.color,Z2Split20Canonical.color]
      · simp [encode,blank x (by omega),Z2Split20Stock.color,Z2Split20Canonical.color]
  rwa [exactTape] at run
end Z2Split20DonorPaint
#print axioms Z2Split20DonorPaint.commit
