import Z2Prelude94TraceAux
import Z2Prelude94Install
import Z2DonorBody93Exact
namespace Z2Prelude94DonorBody
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Prelude94Trace
open Z2DonorBody93Exact (rewriteRight rewriteRightOut Corridor)
theorem mapScanRightSafe (q : Nat) (h : Int) (t : Int → Nat) (n : Nat)
    (f : Nat → Nat) (other : q≠23)
    (arms : ∀ i<n, let a := t (h+(i:Int)); raw q a=some ⟨f a,.right,.work q,none⟩) :
    Trace (C q h t) n (C q (h+(n:Int)) (rewriteRight t h n f)) [] := by
  induction n with
  | zero =>
    have same : rewriteRight t h 0 f=t := by
      funext x
      exact rewriteRightOut (by omega)
    simp [same,Trace,Leg,Z2Prelude94Safety.SafeLeg,WordEventSystem.advance,WordEventSystem.wordFrom]
  | succ n ih =>
    have a := ih (fun i hi => arms i (by omega))
    have rd : rewriteRight t h n f (h+(n:Int)) = t (h+(n:Int)) :=
      rewriteRightOut (Or.inr (by omega))
    have b := safeOneElse rd (arms n (by omega)) other
    have tape : patch (rewriteRight t h n f) (h+(n:Int)) (f (t (h+(n:Int)))) =
          rewriteRight t h (n+1) f := by
      funext x
      by_cases here:x=h+(n:Int)
      · subst x
        have both : h≤h+(n:Int) ∧ h+(n:Int)<h+(n.succ:Int) := by omega
        rw [patch,if_pos (rfl : h+(n:Int)=h+(n:Int)),rewriteRight,if_pos both]
      · have same : (h≤x ∧ x<h+(n:Int)) ↔ (h≤x ∧ x<h+(n.succ:Int)) := by omega
        simp [patch,rewriteRight,here,same]
    rw [tape,show Direction.right.move (h+(n:Int))=h+(n.succ:Int) by simp [Direction.move]; omega] at b
    exact a.comp b


theorem ordinaryX (t : Int → Nat) (h : Int) (n : Nat) (atX : t h=2)
    (virgin : t (h+(n:Int)+1)=0)
    (safe : Corridor [1,2,3,5,14,31] t h (h+(n:Int)+1)) :
    Trace (C 23 h t) (2*n+3) (C 23 (h+1) (patch t (h+(n:Int)+1) 2)) [] := by
  apply Z2Prelude94Install.appendRefund 23 28 1 t h n 2 23 atX (by decide) virgin (by decide) (by decide) (span:=?_) (by decide) (by decide)
  intro x lo hi
  have e := safe x lo hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with e|e|e|e|e|e <;> rw [e] <;> decide

theorem ordinaryR (t : Int → Nat) (h : Int) (n : Nat) (atR : t h=3)
    (virgin : t (h+(n:Int)+1)=0)
    (safe : Corridor [1,2,3,5,14] t h (h+(n:Int)+1)) :
    Trace (C 23 h t) (2*n+3) (C 23 (h+1) (patch t (h+(n:Int)+1) 3)) [] := by
  apply Z2Prelude94Install.appendRefund 23 25 1 t h n 3 32 atR (by decide) virgin (by decide) (by decide) (span:=?_) (by decide) (by decide)
  intro x lo hi
  have e := safe x lo hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with e|e|e|e|e <;> rw [e] <;> decide

theorem suppressedR (t : Int → Nat) (h : Int) (own : t h=31) :
    Trace (C 23 h t) 1 (C 23 (h+1) (patch t h 3)) [] :=
  Z2Prelude94Trace.kick own (show raw 23 31=some ⟨3,.right,.work 23,none⟩ by decide) rfl

/-- The real rightward final copy pass changes temporary 1 into canonical
    6 while preserving payload. It does not execute q19/0 at its endpoint. -/
theorem finalCommit (t : Int → Nat) (h : Int) (n : Nat) (own : t h=5)
    (virgin : t (h+(n:Int)+1)=0)
    (safe : Corridor [1,2,3] t h (h+(n:Int)+1)) :
    ∃ b, Trace (C 23 h t) (n+1) (C 19 (h+(n:Int)+1) b) [] ∧
      b (h+(n:Int)+1)=0 ∧
      b h=6 ∧
      (∀ x, h<x → x<h+(n:Int)+1 → b x=if t x=1 then 6 else t x) ∧
      (∀ x, x<h ∨ h+(n:Int)+1≤x → b x=t x) := by
  let a := patch t h 6
  let f : Nat → Nat := fun v => if v=1 then 6 else v
  let b := rewriteRight a (h+1) n f
  have aRead (x : Int) (pos : h<x) : a x=t x := by
    simp [a,patch,show x≠h by omega]
  have s₀ : Trace (C 23 h t) 1 (C 19 (h+1) a) [] :=
    safeOneElse own (show raw 23 5=some ⟨6,.right,.work 19,none⟩ by decide) (by decide)
  have s₁ := mapScanRightSafe 19 (h+1) a n f (by decide) (by
    intro i hi
    let x := h+1+(i:Int)
    have l : h<x := by dsimp [x]; omega
    have r : x<h+(n:Int)+1 := by dsimp [x]; omega
    change raw 19 (a x)=some ⟨f (a x),.right,.work 19,none⟩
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
  · change rewriteRight a (h+1) n f h=6
    rw [rewriteRightOut (t:=a) (h:=h+1) (x:=h) (n:=n) (f:=f) (Or.inl (by omega))]
    simp [a,patch]
  · intro x l r
    have inRange : h+1≤x ∧ x<h+1+(n:Int) := by omega
    simp only [b,rewriteRight,if_pos inRange,aRead x l,f]
  · intro x out
    change rewriteRight a (h+1) n f x=t x
    rw [rewriteRightOut (t:=a) (h:=h+1) (x:=x) (n:=n) (f:=f) (by omega)]
    simp [a,patch,show x≠h by omega]


end Z2Prelude94DonorBody
#print axioms Z2Prelude94DonorBody.finalCommit
