import Z2DonorBody93Exact

namespace Z2DonorCredit93Exact
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DonorBody93Exact

def loanHeading (v : Nat) : Nat := if v=1 then 17 else v

def issued (t : Int → Nat) (h : Int) (n : Nat) : Int → Nat :=
  let E := h+(n:Int)+1
  patch (patch (rewriteRight (patch t h 23) (h+1) n loanHeading) E 2) (E+1) 2

def Admitted (t : Int → Nat) (h E : Int) : Prop :=
  Corridor [1,2,3,5,14] t h E

theorem issue (t : Int → Nat) (h : Int) (n : Nat)
    (take : t h=14) (virgin : t (h+(n:Int)+1)=0 ∧ t (h+(n:Int)+2)=0)
    (safe : Admitted t h (h+(n:Int)+1)) :
    Leg raw (C 23 h t) (n+3) (C 1 (h+(n:Int)+1) (issued t h n)) [] := by
  let E := h+(n:Int)+1
  let a := patch t h 23
  let b := rewriteRight a (h+1) n loanHeading
  have aEq (x : Int) (h₁ : h<x) : a x=t x := by simp [a,patch,show x≠h by omega]
  have s₀ : Leg raw (C 23 h t) 1 (C 27 (h+1) a) [] :=
    one take (show raw 23 14=some ⟨23,.right,.work 27,none⟩ by decide)
  have s₁ : Leg raw (C 27 (h+1) a) n (C 27 E b) [] := by
    have l := mapScanRight raw 27 (h+1) a n loanHeading (by
      intro i hi
      let x := h+1+(i:Int)
      have lo : h<x := by dsimp [x]; omega
      have up : x<E := by dsimp [x,E]; omega
      change raw 27 (a x)=some ⟨loanHeading (a x),.right,.work 27,none⟩
      rw [aEq x lo]
      have g := safe x lo up
      simp only [List.mem_cons,List.not_mem_nil,or_false] at g
      rcases g with g|g|g|g|g <;> rw [g] <;> decide)
    rw [show h+1+(n:Int)=E by dsimp [E]; omega] at l
    exact l
  have be : b E=0 := by
    change rewriteRight a (h+1) n loanHeading E=0
    rw [rewriteRightOut (x:=E) (Or.inr (by dsimp [E]; omega)),aEq E (by dsimp [E]; omega)]
    exact virgin.1
  have bnext : patch b E 2 (E+1)=0 := by
    have eq : E+1=h+(n:Int)+2 := by dsimp [E]; omega
    rw [patch,if_neg (show E+1≠E by omega)]
    change rewriteRight a (h+1) n loanHeading (E+1)=0
    rw [rewriteRightOut (x:=E+1) (Or.inr (by dsimp [E]; omega)),aEq (E+1) (by dsimp [E]; omega),eq]
    exact virgin.2
  have s₂ : Leg raw (C 27 E b) 1 (C 28 (E+1) (patch b E 2)) [] :=
    one be (show raw 27 0=some ⟨2,.right,.work 28,none⟩ by decide)
  have s₃ := one bnext (show raw 28 0=some ⟨2,.left,.work 1,none⟩ by decide)
  rw [show Direction.left.move (E+1)=E by simp [Direction.move]] at s₃
  have all := ((s₀.comp s₁).comp s₂).comp s₃
  rw [show 1+n+1+1=n+3 by omega] at all
  exact all

theorem issueSource (t : Int → Nat) (h : Int) (n : Nat) : issued t h n h=23 := by
  unfold issued
  rw [patch,if_neg (show h≠h+(n:Int)+1+1 by omega),
      patch,if_neg (show h≠h+(n:Int)+1 by omega),
      rewriteRightOut (x:=h) (Or.inl (by omega))]
  simp [patch]

theorem issueMiddle (t : Int → Nat) (h x : Int) (n : Nat)
    (between : h<x ∧ x<h+(n:Int)+1) : issued t h n x=loanHeading (t x) := by
  have mid : h+1≤x ∧ x<h+1+(n:Int) := by omega
  unfold issued
  rw [patch,if_neg (show x≠h+(n:Int)+1+1 by omega),
      patch,if_neg (show x≠h+(n:Int)+1 by omega),rewriteRight,if_pos mid,
      patch,if_neg (show x≠h by omega)]

theorem issueTwo (t : Int → Nat) (h : Int) (n : Nat) :
    issued t h n (h+(n:Int)+1)=2 ∧ issued t h n (h+(n:Int)+2)=2 := by
  have v : h+(n:Int)+1+1=h+(n:Int)+2 := by omega
  simp [issued,v,patch,show h+(n:Int)+1≠h+(n:Int)+2 by omega]

private theorem scanL (t : Int → Nat) (p : Int) (n : Nat)
    (safe : Admitted t p (p+(n:Int)+2)) :
    Leg raw (C 1 (p+(n:Int)) t) n (C 1 p t) [] := by
  have l := scan raw 1 (p+(n:Int)) t .left n (by
    intro i hi
    let x := atHead .left (p+(n:Int)) i
    have l : p<x := by dsimp [x,atHead]; omega
    have r : x<p+(n:Int)+2 := by dsimp [x,atHead]; omega
    change raw 1 (t x)=some ⟨t x,.left,.work 1,none⟩
    have e := safe x l r
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with e|e|e|e|e <;> rw [e] <;> decide)
  rw [show atHead .left (p+(n:Int)) n=p by simp [atHead]] at l
  exact l

/-- A single rightmost owned heading loan. The cursor is at E−2 and the
    nearest live 17 is p. Returning changes exactly p and the old EOF. -/
theorem refundRightmost (t : Int → Nat) (p : Int) (n : Nat) (atLoan : t p=17)
    (virgin : t (p+(n:Int)+2)=0) (safe : Admitted t p (p+(n:Int)+2)) :
    Leg raw (C 1 (p+(n:Int)) t) (2*n+3)
      (C 1 (p+(n:Int)+1) (patch (patch t p 1) (p+(n:Int)+2) 2)) [] := by
  let E := p+(n:Int)+2
  let a := patch t p 1
  have same (x : Int) (l : p<x) : a x=t x := by simp [a,patch,show x≠p by omega]
  have r₀ : Leg raw (C 1 p t) 1 (C 28 (p+1) a) [] :=
    one atLoan (show raw 1 17=some ⟨1,.right,.work 28,none⟩ by decide)
  have r₁ : Leg raw (C 28 (p+1) a) (n+1) (C 28 E a) [] := by
    have w := scan raw 28 (p+1) a .right (n+1) (by
      intro i hi
      let x := atHead .right (p+1) i
      have l : p<x := by dsimp [x,atHead]; omega
      have r : x<E := by dsimp [x,atHead,E]; omega
      change raw 28 (a x)=some ⟨a x,.right,.work 28,none⟩
      rw [same x l]
      have e := safe x l r
      simp only [List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with e|e|e|e|e <;> rw [e] <;> decide)
    rw [show atHead .right (p+1) (n+1)=E by simp [atHead,E]; omega] at w
    exact w
  have r₂ := one (show a E=0 by rw [same E (by dsimp [E]; omega)]; exact virgin)
    (show raw 28 0=some ⟨2,.left,.work 1,none⟩ by decide)
  rw [show Direction.left.move E=p+(n:Int)+1 by simp [E,Direction.move]; omega] at r₂
  have full := (((scanL t p n safe).comp r₀).comp r₁).comp r₂
  rw [show n+1+(n+1)+1=2*n+3 by omega] at full
  exact full

theorem refundSource (t : Int → Nat) (h : Int) (n : Nat) (atLoan : t h=23)
    (safe : Admitted t h (h+(n:Int)+2)) :
    Leg raw (C 1 (h+(n:Int)) t) (n+1) (C 23 (h+1) (patch t h 2)) [] :=
  (scanL t h n safe).comp
    (one atLoan (show raw 1 23=some ⟨2,.right,.work 23,none⟩ by decide))

#print axioms issue
#print axioms issueMiddle
#print axioms refundRightmost
#print axioms refundSource
end Z2DonorCredit93Exact
