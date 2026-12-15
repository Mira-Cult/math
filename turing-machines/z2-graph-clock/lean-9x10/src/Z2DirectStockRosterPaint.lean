import Z2DirectStockDonorPaint
import Z2DirectStockStrictPass
import Z2HeaderCaller93Exact
namespace Z2DirectStockRosterPaint
open TMLib.Sparse Z2WarmExact Z2DirectStockDonorPaint Z2DirectStockStrictPass
open Z2HeaderWave93Exact (Reads)
open Z2HeaderCaller93Exact

private theorem plainShade (t : Int→Nat) (x : Int)
    (lit : t x=1 ∨ t x=2 ∨ t x=3 ∨ t x=14) :
    encode t x=shade (t (x-1)==1) (t x) := by
  rcases lit with e|e|e|e <;>
    by_cases p:t (x-1)=1 <;> simp [encode,shade,e,p,Z2DirectStockStock.color]

theorem readsWord {t : Int→Nat} {h : Int} {w : List Nat} (read : Reads t h w)
    (typed : ∀ x∈w, x=1 ∨ x=2 ∨ x=3 ∨ x=14) :
    Reads (encode t) h (word (t (h-1)==1) w) := by
  induction w generalizing h with
  | nil => intro i hi; simp [word] at hi
  | cons v vs ih =>
    have head : t h=v := by
      have e := read 0 (by simp)
      change t (h+((0:Nat):Int))=v at e
      simpa using e
    have tail : Reads t (h+1) vs := by
      intro i hi
      have e := read (i+1) (by simp; omega)
      simpa only [List.getElem_cons_succ,show h+1+(i:Int)=h+((i+1:Nat):Int) by omega] using e
    have typedTail (x : Nat) (hi : x∈vs) := typed x (List.mem_cons_of_mem v hi)
    have suffix := ih tail typedTail
    intro i hi
    cases i with
    | zero =>
      have e := plainShade t h (by rw [head]; exact typed v (by simp))
      simpa [word,head] using e
    | succ i =>
      have g : i<(word (t ((h+1)-1)==1) vs).length := by
        rw [word_length]
        simp [word,word_length] at hi
        omega
      have e := suffix i g
      simpa only [word,List.getElem_cons_succ,
        show h+1+(i:Int)=h+((i+1:Nat):Int) by omega,
        show h+1-1=h by omega,head] using e

private theorem bodyAlphabet {w : List Nat} (b : Body w) :
    ∀ x∈w, x=1 ∨ x=2 ∨ x=3 ∨ x=14 := by
  cases b with
  | new k =>
    intro x h
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · exact Or.inr (alphabet k x h)
  | earlier k =>
    intro x h
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · exact Or.inr (alphabet k x h)

theorem rosterAlphabet {w : List Nat} (r : Roster w) :
    ∀ x∈w, x=1 ∨ x=2 ∨ x=3 ∨ x=14 := by
  induction r with
  | last b => exact bodyAlphabet b
  | more b _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact bodyAlphabet b x h
    · rcases List.mem_cons.mp h with rfl|h
      · simp
      · exact ih x h

theorem forRoster {t : Int→Nat} {h : Int} {w : List Nat}
    (live : t h=1) (read : Reads t (h+1) w) (r : Roster w) :
    Reads (encode t) (h+1) (word true w) := by
  have e := readsWord read (rosterAlphabet r)
  simpa only [show h+1-1=h by omega,live,beq_self_eq_true] using e

end Z2DirectStockRosterPaint
#print axioms Z2DirectStockRosterPaint.readsWord
