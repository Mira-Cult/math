import Z2DirectStockHot
import Z2DirectStockCold
import Z2HeaderWave93Exact
namespace Z2DirectStockStrictPass
open Z2DirectStockHot (mark prep)
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold
open Z2HeaderWave93Exact (Mode Reads overlay overlayNil overlayCons rule pass)
local notation "raw17" => Z2DirectStockCold.raw

def shade (first : Bool) (a : Nat) : Nat :=
  if a=1 then 2 else if a=2 then 1 else if a=3 then
    (if first then 5 else 3) else if a=14 then 4 else a

def first : Mode → Bool
  | .first => true
  | _ => false

def assign : Mode → Nat
  | .first => 5
  | .off => 14
  | .on => 8

def word (f : Bool) : List Nat → List Nat
  | [] => []
  | x::xs => shade f x :: word (x==1) xs

@[simp] theorem word_length (f : Bool) (w : List Nat) : (word f w).length=w.length := by
  induction w generalizing f with
  | nil => rfl
  | cons x xs ih => simp [word,ih]

theorem localRule {m m' : Mode} {x y : Nat} (eq : rule m x=some (y,m')) :
    raw17 (assign m) (shade (first m) x)=some ⟨shade (first m) y,.right,.work (assign m'),none⟩ ∧
    (x==1)=first m' ∧ (y==1)=first m' := by
  cases m <;> by_cases a:x=1 <;> by_cases b:x=2 <;> by_cases c:x=3 <;>
    by_cases d:x=14 <;> simp [rule,a,b,c,d] at eq <;>
      rcases eq with ⟨rfl,rfl⟩ <;> (try subst x) <;> decide

private theorem markedRule (hot : Bool) {m m' : Mode} {x y : Nat}
    (eq : rule m x=some (y,m')) :
    raw17 (assign m) (mark hot (shade (first m) x))=some ⟨shade (first m) y,.right,.work (assign m'),none⟩ := by
  cases m <;> by_cases a:x=1 <;> by_cases b:x=2 <;> by_cases c:x=3 <;>
    by_cases d:x=14 <;> simp [rule,a,b,c,d] at eq <;>
      rcases eq with ⟨rfl,rfl⟩ <;> (try subst x) <;> cases hot <;> decide

/-- Active strict header pass with contextual R: initial body R is paint5
    but any noninitial body R is paint3. The same ordered logical header/INS
    plan is replayed; no monotonicity or permissive blanket read is assumed. -/
theorem passExact (hot : Bool) (t : Int→Nat) (h : Int) (m m' : Mode) (inWord outWord : List Nat)
    (read : Reads t h (word (first m) inWord)) (plan : pass m inWord=some (m',outWord)) :
    outWord.length=inWord.length ∧ Trace (C (assign m) h (prep hot t h (h+(inWord.length:Int)))) inWord.length
      (C (assign m') (h+(inWord.length:Int)) (overlay t h (word (first m) outWord))) [] := by
  induction inWord generalizing t h m m' outWord with
  | nil =>
    simp only [pass,Option.some.injEq,Prod.mk.injEq] at plan
    rcases plan with ⟨rfl,rfl⟩
    simp only [word,List.length_nil,Int.ofNat_zero,Int.add_zero,Z2DirectStockHot.empty,overlayNil,true_and]
    exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases eval : rule m x with
    | none => simp [pass,eval] at plan
    | some z =>
      obtain ⟨y,s⟩ := z
      cases tail : pass s xs with
      | none => simp [pass,eval,tail] at plan
      | some z =>
        obtain ⟨e,ys⟩ := z
        simp [pass,eval,tail] at plan
        rcases plan with ⟨rfl,rfl⟩
        obtain ⟨_,nx,ny⟩ := localRule eval
        have hr := read 0 (by simp)
        have hx : t h=shade (first m) x := by simpa [word] using hr
        have tick := one (T:=raw17)
          (Z2DirectStockHot.here hot (b:=h+(((x::xs).length:Nat):Int)) (by simp) hx)
          (markedRule hot eval)
        rw [Z2DirectStockHot.write,show h+(((x::xs).length:Nat):Int)=h+1+(xs.length:Int) by simp; omega] at tick
        have more : Reads (patch t h (shade (first m) y)) (h+1) (word (first s) xs) := by
          intro i hi
          have small : i<xs.length := by simpa only [word_length] using hi
          have suffix := read (i+1) (by simp; omega)
          simp only [word,List.getElem_cons_succ] at suffix
          simp only [nx] at suffix
          rw [patch,if_neg (show h+1+(i:Int)≠h by omega)]
          simpa only [show h+1+(i:Int)=h+((i+1:Nat):Int) by omega] using suffix
        obtain ⟨len,leg⟩ := ih _ _ _ _ _ more tail
        have run := tick.comp leg
        rw [overlayCons] at run
        have he : h+1+(xs.length:Int)=h+(((x::xs).length:Nat):Int) := by simp; omega
        rw [he,show 1+xs.length=(x::xs).length by simp; omega] at run
        exact ⟨by simp [len],by simpa only [word,ny,Option.toList_none,List.nil_append] using run⟩

end Z2DirectStockStrictPass
#print axioms Z2DirectStockStrictPass.passExact
