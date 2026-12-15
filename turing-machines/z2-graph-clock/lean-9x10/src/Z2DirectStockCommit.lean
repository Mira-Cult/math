import Z2DirectStockCold
import Z2DonorBody93Exact
namespace Z2DirectStockCommit
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold
open Z2DonorBody93Exact (Corridor rewriteRight rewriteRightOut)
local notation "raw17" => Z2DirectStockCold.raw
private theorem safeKick {q q' a b : Nat} {h : Int} {t : Int→Nat} {d : Direction}
    (rd : t h=a) (r : raw17 q a=some ⟨b,d,.work q',none⟩) :
    Trace (C q h t) 1 (C q' (d.move h) (patch t h b)) [] :=
  one rd r

private theorem idle (c : Config) : Trace c 0 c [] := ⟨rfl,rfl⟩

private theorem scan (q : Nat) (h : Int) (t : Int→Nat) (d : Direction) (n : Nat)
    (rows : ∀ i<n, let a:=t (atHead d h i); raw17 q a=some ⟨a,d,.work q,none⟩) :
    Trace (C q h t) n (C q (atHead d h n) t) [] := by
  induction n with
  | zero => cases d <;> simpa [atHead] using idle (C q h t)
  | succ n ih =>
    have begin := ih (fun i hi=>rows i (by omega))
    have row := rows n (by omega)
    have tick := safeKick (h:=atHead d h n) (t:=t) rfl row
    rw [atHead_succ,patch_self] at tick
    exact begin.comp tick

private theorem mapScan (q : Nat) (h : Int) (t : Int → Nat) (n : Nat)
    (f : Nat → Nat)
    (arms : ∀ i<n, let a := t (h+(i:Int)); raw17 q a=some ⟨f a,.right,.work q,none⟩) :
    Trace (C q h t) n (C q (h+(n:Int)) (rewriteRight t h n f)) [] := by
  induction n with
  | zero =>
    have same : rewriteRight t h 0 f=t := by
      funext x
      exact rewriteRightOut (by omega)
    rw [same,show h+((0:Nat):Int)=h by omega]
    exact idle _
  | succ n ih =>
    have a := ih (fun i hi => arms i (by omega))
    have rd : rewriteRight t h n f (h+(n:Int)) = t (h+(n:Int)) :=
      rewriteRightOut (Or.inr (by omega))
    have b := safeKick rd (arms n (by omega))
    have tape : patch (rewriteRight t h n f) (h+(n:Int)) (f (t (h+(n:Int)))) =
          rewriteRight t h (n+1) f := by
      funext x
      by_cases here:x=h+(n:Int)
      · subst x
        have both : h≤h+(n:Int) ∧ h+(n:Int)<h+(n.succ:Int) := by omega
        simp [patch,rewriteRight,both]
      · have same : (h≤x ∧ x<h+(n:Int)) ↔ (h≤x ∧ x<h+(n.succ:Int)) := by omega
        simp [patch,rewriteRight,here,same]
    rw [tape,show Direction.right.move (h+(n:Int))=h+(n.succ:Int) by simp [Direction.move]; omega] at b
    exact a.comp b


theorem finalCommit (t : Int → Nat) (h : Int) (n : Nat) (own : t h=5)
    (virgin : t (h+(n:Int)+1)=0)
    (safe : Corridor [1,2,3] t h (h+(n:Int)+1)) :
    ∃ b, Trace (C 7 h t) (n+1) (C 11 (h+(n:Int)+1) b) [] ∧
      b (h+(n:Int)+1)=0 ∧
      b h=7 ∧
      (∀ x, h<x → x<h+(n:Int)+1 → b x=if t x=2 then 7 else t x) ∧
      (∀ x, x<h ∨ h+(n:Int)+1≤x → b x=t x) := by
  let a := patch t h 7
  let f : Nat → Nat := fun v => if v=2 then 7 else v
  let b := rewriteRight a (h+1) n f
  have aRead (x : Int) (pos : h<x) : a x=t x := by
    simp [a,patch,show x≠h by omega]
  have s₀ : Trace (C 7 h t) 1 (C 11 (h+1) a) [] :=
    safeKick own (show raw17 7 5=some ⟨7,.right,.work 11,none⟩ by decide)
  have s₁ := mapScan 11 (h+1) a n f (by
    intro i hi
    let x := h+1+(i:Int)
    have l : h<x := by dsimp [x]; omega
    have r : x<h+(n:Int)+1 := by dsimp [x]; omega
    change raw17 11 (a x)=some ⟨f (a x),.right,.work 11,none⟩
    rw [aRead x l]
    have e := safe x l r
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with e|e|e <;> rw [e] <;> simp only [f] <;> decide)
  have whole := s₀.comp s₁
  rw [show (h+1+(n:Int))=h+(n:Int)+1 by omega,show 1+n=n+1 by omega] at whole
  refine ⟨b,whole,?_,?_,?_,?_⟩
  · change rewriteRight a (h+1) n f (h+(n:Int)+1)=0
    rw [rewriteRightOut (t:=a) (h:=h+1) (x:=h+(n:Int)+1) (n:=n) (f:=f) (Or.inr (by omega))]
    rw [aRead _ (by omega),virgin]
  · change rewriteRight a (h+1) n f h=7
    rw [rewriteRightOut (t:=a) (h:=h+1) (x:=h) (n:=n) (f:=f) (Or.inl (by omega))]
    simp [a,patch]
  · intro x l r
    have inRange : h+1≤x ∧ x<h+1+(n:Int) := by omega
    simp only [b,rewriteRight,if_pos inRange,aRead x l,f]
  · intro x out
    change rewriteRight a (h+1) n f x=t x
    rw [rewriteRightOut (t:=a) (h:=h+1) (x:=x) (n:=n) (f:=f) (by omega)]
    simp [a,patch,show x≠h by omega]


theorem suppressedR (t : Int→Nat) (h : Int) (s : t h=6) :
    Trace (C 7 h t) 1 (C 7 (h+1) (patch t h 3)) [] :=
  safeKick s (show raw17 7 6=some ⟨3,.right,.work 7,none⟩ by decide)
end Z2DirectStockCommit
#print axioms Z2DirectStockCommit.finalCommit
