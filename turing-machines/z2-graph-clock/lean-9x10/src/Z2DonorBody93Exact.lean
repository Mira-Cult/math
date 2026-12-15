import Z2Restart93Exact

namespace Z2DonorBody93Exact
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Restart93Exact

/-- Pointwise tape edits in an explicit rightward half-open window. -/
def rewriteRight (t : Int → Nat) (h : Int) (n : Nat) (f : Nat → Nat) : Int → Nat :=
  fun x => if h≤x ∧ x<h+(n:Int) then f (t x) else t x

theorem rewriteRightOut {t : Int → Nat} {h x : Int} {n : Nat} {f : Nat → Nat}
    (outside : x<h ∨ h+(n:Int)≤x) : rewriteRight t h n f x=t x := by
  simp [rewriteRight,show ¬ (h≤x ∧ x<h+(n:Int)) by omega]

theorem mapScanRight (T : Table) (q : Nat) (h : Int) (t : Int → Nat) (n : Nat)
    (f : Nat → Nat)
    (arms : ∀ i<n, let a := t (h+(i:Int)); T q a=some ⟨f a,.right,.work q,none⟩) :
    Leg T (C q h t) n (C q (h+(n:Int)) (rewriteRight t h n f)) [] := by
  induction n with
  | zero =>
    have same : rewriteRight t h 0 f=t := by
      funext x
      exact rewriteRightOut (by omega)
    simp [same,Leg,WordEventSystem.advance,WordEventSystem.wordFrom]
  | succ n ih =>
    have a := ih (fun i hi => arms i (by omega))
    have rd : rewriteRight t h n f (h+(n:Int)) = t (h+(n:Int)) :=
      rewriteRightOut (Or.inr (by omega))
    have b := one (T:=T) rd (arms n (by omega))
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

def Corridor (S : List Nat) (t : Int → Nat) (a b : Int) : Prop :=
  ∀ x, a<x → x<b → t x∈S

theorem ordinaryX (t : Int → Nat) (h : Int) (n : Nat) (atX : t h=2)
    (virgin : t (h+(n:Int)+1)=0)
    (safe : Corridor [1,2,3,5,14,31] t h (h+(n:Int)+1)) :
    Leg raw (C 23 h t) (2*n+3) (C 23 (h+1) (patch t (h+(n:Int)+1) 2)) [] := by
  apply appendRefund raw 23 28 1 t h n 2 23 atX (by decide) virgin (by decide) (by decide)
  intro x lo hi
  have e := safe x lo hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with e|e|e|e|e|e <;> rw [e] <;> decide

theorem ordinaryR (t : Int → Nat) (h : Int) (n : Nat) (atR : t h=3)
    (virgin : t (h+(n:Int)+1)=0)
    (safe : Corridor [1,2,3,5,14] t h (h+(n:Int)+1)) :
    Leg raw (C 23 h t) (2*n+3) (C 23 (h+1) (patch t (h+(n:Int)+1) 3)) [] := by
  apply appendRefund raw 23 25 1 t h n 3 32 atR (by decide) virgin (by decide) (by decide)
  intro x lo hi
  have e := safe x lo hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with e|e|e|e|e <;> rw [e] <;> decide

theorem suppressedR (t : Int → Nat) (h : Int) (own : t h=31) :
    Leg raw (C 23 h t) 1 (C 23 (h+1) (patch t h 3)) [] :=
  one own (show raw 23 31=some ⟨3,.right,.work 23,none⟩ by decide)

/-- The real rightward final copy pass changes temporary 1 into canonical
    6 while preserving payload. It does not execute q19/0 at its endpoint. -/
theorem finalCommit (t : Int → Nat) (h : Int) (n : Nat) (own : t h=5)
    (virgin : t (h+(n:Int)+1)=0)
    (safe : Corridor [1,2,3] t h (h+(n:Int)+1)) :
    ∃ b, Leg raw (C 23 h t) (n+1) (C 19 (h+(n:Int)+1) b) [] ∧
      b (h+(n:Int)+1)=0 ∧
      b h=6 ∧
      (∀ x, h<x → x<h+(n:Int)+1 → b x=if t x=1 then 6 else t x) ∧
      (∀ x, x<h ∨ h+(n:Int)+1≤x → b x=t x) := by
  let a := patch t h 6
  let f : Nat → Nat := fun v => if v=1 then 6 else v
  let b := rewriteRight a (h+1) n f
  have aRead (x : Int) (pos : h<x) : a x=t x := by
    simp [a,patch,show x≠h by omega]
  have s₀ : Leg raw (C 23 h t) 1 (C 19 (h+1) a) [] :=
    one own (show raw 23 5=some ⟨6,.right,.work 19,none⟩ by decide)
  have s₁ := mapScanRight raw 19 (h+1) a n f (by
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

/-- The narrower R corridor is an event guard, not just a convenience: a
    genuine 6 in a q25 transit would emit PRE; 31 has no q25 arm. -/
theorem unsafeRCorridor :
    raw 25 6=some ⟨6,.right,.work 0,some 0⟩ ∧ raw 25 31=none := by decide

#print axioms mapScanRight
#print axioms ordinaryX
#print axioms ordinaryR
#print axioms finalCommit
end Z2DonorBody93Exact
