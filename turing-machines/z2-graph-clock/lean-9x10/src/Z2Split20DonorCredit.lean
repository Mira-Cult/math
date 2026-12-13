import Z2Split20DonorPaint
import Z2Split20Credit
import Z2DonorLedger93Exact
namespace Z2Split20DonorCredit
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Split20Cold
open Z2Split20DonorPaint (encode)
open Z2DonorBody93Exact (Corridor)

theorem headingExact (t : Int→Nat) (h : Int) (n : Nat)
    (s : Z2DonorCredit93Exact.Admitted t h (h+(n:Int)+1)) :
    Z2Split20Credit.headings (encode t) h n = Z2DonorLedger93Exact.headings t h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let z := h+(n:Int)+1
    have zz : t z∈[1,2,3,5,14] := s z (by dsimp [z]; omega) (by dsimp [z]; omega)
    have eq : encode t z=2 ↔ t z=1 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at zz
      rcases zz with v|v|v|v|v <;>
        by_cases p:t (z-1)=1 <;> simp [encode,p,v,Z2Split20Stock.color]
    have rest := ih (fun x lo hi=>s x lo (by omega))
    change (if encode t z=2 then z::Z2Split20Credit.headings (encode t) h n
      else Z2Split20Credit.headings (encode t) h n) =
      (if t z=1 then z::Z2DonorLedger93Exact.headings t h n else Z2DonorLedger93Exact.headings t h n)
    simp only [eq,rest]

theorem creditExact (t : Int→Nat) (h : Int) (n : Nat) (own : t h=14)
    (blank : ∀ x,h+(n:Int)+1≤x→t x=0)
    (safe : Z2DonorCredit93Exact.Admitted t h (h+(n:Int)+1)) :
    ∃ k, Trace (C 7 h (encode t)) k
      (C 7 (h+1) (encode (Z2DonorLedger93Exact.creditedOutput t h n))) [] := by
  have ink : encode t h=4 := by simp [encode,own]
  have floor : ∀ x,h+(n:Int)+1≤x→encode t x=0 := fun x hi=>by
    simp [encode,blank x hi,Z2Split20Stock.color]
  have span : Z2Split20Credit.Admitted (encode t) h (h+(n:Int)+1) := by
    intro x lo hi
    have v := safe x lo hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with e|e|e|e|e <;>
      by_cases p:t (x-1)=1 <;> simp [encode,p,e,Z2Split20Stock.color]
  obtain ⟨k,run,_⟩ := Z2Split20Credit.creditedExact (encode t) h n ink floor span
  have eq : Z2Split20Credit.creditedOutput (encode t) h n =
      encode (Z2DonorLedger93Exact.creditedOutput t h n) := by
    funext x
    let E := h+(n:Int)+1
    let H := h+(n:Int)+3+((Z2DonorLedger93Exact.headings t h n).length:Int)
    let v := Z2DonorLedger93Exact.creditedOutput t h n
    have old (x : Int) : v x = if x=h then 2 else if E≤x ∧ x<H then 2 else t x := rfl
    have pattern (x : Int) : v x=1 ↔ t x=1 := by
      rw [old]
      by_cases atH:x=h
      · subst x; simp [own]
      by_cases range:E≤x ∧ x<H
      · simp [atH,range,blank x range.1]
      · simp [atH,range]
    unfold Z2Split20Credit.creditedOutput
    rw [headingExact t h n safe]
    change (if x=h then 1 else if E≤x ∧ x<H then 1 else encode t x)=encode v x
    by_cases here:x=h
    · simp [here,encode,old,Z2Split20Stock.color]
    by_cases range:E≤x ∧ x<H
    · simp [here,range,encode,old,Z2Split20Stock.color]
    · have value : v x=t x := by simp [old,here,range]
      rw [if_neg here,if_neg range]
      unfold encode
      simp only [value,pattern]
  rw [eq] at run
  exact ⟨k,run⟩

end Z2Split20DonorCredit
#print axioms Z2Split20DonorCredit.creditExact
