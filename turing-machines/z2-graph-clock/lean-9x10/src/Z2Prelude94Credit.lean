import Z2Prelude94DonorBody
import Z2DonorLedger93Exact
namespace Z2Prelude94Credit
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Prelude94Trace
open Z2DonorBody93Exact (rewriteRight rewriteRightOut)
open Z2DonorCredit93Exact (Admitted issued loanHeading)
open Z2DonorLedger93Exact (Ledger refundTape settled headings issuedLedger creditedOutput creditedTape)

private theorem safeKick {q q' a b : Nat} {h : Int} {t : Int→Nat} {d : Direction}
    (read : t h=a) (row : raw q a=some ⟨b,d,.work q',none⟩)
    (right : (q,a)≠(1,27) := by decide) :
    Trace (C q h t) 1 (C q' (d.move h) (patch t h b)) [] :=
  Z2Prelude94Trace.kick read row rfl right
private theorem scan (q : Nat) (h : Int) (t : Int→Nat) (d : Direction) (n : Nat)
    (rows : ∀ i<n, let a:=t (atHead d h i); raw q a=some ⟨a,d,.work q,none⟩) :
    Trace (C q h t) n (C q (atHead d h n) t) [] := safeScanRows rows
theorem issue (t : Int → Nat) (h : Int) (n : Nat)
    (take : t h=14) (virgin : t (h+(n:Int)+1)=0 ∧ t (h+(n:Int)+2)=0)
    (safe : Admitted t h (h+(n:Int)+1)) :
    Trace (C 23 h t) (n+3) (C 1 (h+(n:Int)+1) (issued t h n)) [] := by
  let E := h+(n:Int)+1
  let a := patch t h 23
  let b := rewriteRight a (h+1) n loanHeading
  have aEq (x : Int) (h₁ : h<x) : a x=t x := by simp [a,patch,show x≠h by omega]
  have s₀ : Trace (C 23 h t) 1 (C 27 (h+1) a) [] :=
    safeKick take (show raw 23 14=some ⟨23,.right,.work 27,none⟩ by decide)
  have s₁ : Trace (C 27 (h+1) a) n (C 27 E b) [] := by
    have l := Z2Prelude94DonorBody.mapScanRightSafe 27 (h+1) a n loanHeading (by decide) (by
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
  have s₂ : Trace (C 27 E b) 1 (C 28 (E+1) (patch b E 2)) [] :=
    safeKick be (show raw 27 0=some ⟨2,.right,.work 28,none⟩ by decide)
  have s₃ := safeKick bnext (show raw 28 0=some ⟨2,.left,.work 1,none⟩ by decide)
  rw [show Direction.left.move (E+1)=E by simp [Direction.move]] at s₃
  have all := ((s₀.comp s₁).comp s₂).comp s₃
  rw [show 1+n+1+1=n+3 by omega] at all
  exact all


private theorem scanL (t : Int → Nat) (p : Int) (n : Nat)
    (safe : Admitted t p (p+(n:Int)+2)) :
    Trace (C 1 (p+(n:Int)) t) n (C 1 p t) [] := by
  have l := scan 1 (p+(n:Int)) t .left n (by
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
    Trace (C 1 (p+(n:Int)) t) (2*n+3)
      (C 1 (p+(n:Int)+1) (patch (patch t p 1) (p+(n:Int)+2) 2)) [] := by
  let E := p+(n:Int)+2
  let a := patch t p 1
  have same (x : Int) (l : p<x) : a x=t x := by simp [a,patch,show x≠p by omega]
  have r₀ : Trace (C 1 p t) 1 (C 28 (p+1) a) [] :=
    safeKick atLoan (show raw 1 17=some ⟨1,.right,.work 28,none⟩ by decide)
  have r₁ : Trace (C 28 (p+1) a) (n+1) (C 28 E a) [] := by
    have w := scan 28 (p+1) a .right (n+1) (by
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
  have r₂ := safeKick (show a E=0 by rw [same E (by dsimp [E]; omega)]; exact virgin)
    (show raw 28 0=some ⟨2,.left,.work 1,none⟩ by decide)
  rw [show Direction.left.move E=p+(n:Int)+1 by simp [E,Direction.move]; omega] at r₂
  have full := (((scanL t p n safe).comp r₀).comp r₁).comp r₂
  rw [show n+1+(n+1)+1=2*n+3 by omega] at full
  exact full

theorem refundSource (t : Int → Nat) (h : Int) (n : Nat) (atLoan : t h=23)
    (safe : Admitted t h (h+(n:Int)+2)) :
    Trace (C 1 (h+(n:Int)) t) (n+1) (C 23 (h+1) (patch t h 2)) [] :=
  (scanL t h n safe).comp
    (safeKick atLoan (show raw 1 23=some ⟨2,.right,.work 23,none⟩ by decide))

#print axioms issue
#print axioms refundRightmost
#print axioms refundSource

theorem repay {t : Int → Nat} {h E p : Int} {rest : List Int}
    (g : Ledger t h E (p::rest)) :
    ∃ n : Nat,
      Trace (C 1 (E-2) t) (2*n+3) (C 1 (E-1) (refundTape t p E)) [] ∧
      Ledger (refundTape t p E) h (E+1) rest ∧ (n:Int)=E-2-p := by
  have hb := g.bounds p (by simp)
  have order := List.pairwise_cons.mp g.ordered
  have atP : t p=17 := by simpa using g.cells p hb.1 (by omega)
  let n := (E-2-p).toNat
  have ne : (n:Int)=E-2-p := Int.toNat_of_nonneg (by omega)
  have safe : Admitted t p E := by
    intro x lo hi
    have noMem : x∉p::rest := by
      intro yes
      rcases List.mem_cons.mp yes with e|inside
      · omega
      · have less := order.1 x inside
        omega
    simpa only [if_neg noMem] using g.cells x (by omega) hi
  have pE : p+(n:Int)+2=E := by omega
  have native := refundRightmost t p n atP
  simp only [pE] at native
  have fst : p+(n:Int)=E-2 := by omega
  have leg := native (g.blank E (by omega)) safe
  rw [fst,show E-2+1=E-1 by omega] at leg
  refine ⟨n,leg,?_,ne⟩
  constructor
  · simp [refundTape,patch,show h≠E by omega,show h≠p by omega,g.origin]
  · omega
  · intro x hi
    simp [refundTape,patch,show x≠E by omega,show x≠p by omega,g.blank x (by omega)]
  · intro x hx
    obtain ⟨lo,hi⟩ := g.bounds x (List.mem_cons_of_mem p hx)
    exact ⟨lo,by omega⟩
  · exact order.2
  · intro x lo hi
    by_cases e:x=E
    · subst x
      have not : E∉rest := by
        intro inside
        have bound := g.bounds E (List.mem_cons_of_mem p inside)
        omega
      simp [refundTape,patch,not]
    by_cases a:x=p
    · subst x
      have not : p∉rest := by
        intro inside
        have absurd := order.1 p inside
        omega
      simp [refundTape,patch,show p≠E by omega,not]
    have e' : x∈p::rest ↔ x∈rest := by simp [a]
    have yes := g.cells x lo (by omega)
    simpa [refundTape,patch,e,a,e'] using yes


theorem drain {t : Int → Nat} {h E : Int} {loans : List Int}
    (g : Ledger t h E loans) :
    ∃ n, Trace (C 1 (E-2) t) n (C 23 (h+1) (settled t h E loans)) [] := by
  induction loans generalizing t E with
  | nil =>
    let n := (E-2-h).toNat
    have ne : (n:Int)=E-2-h := Int.toNat_of_nonneg (by have := g.edge; omega)
    have he : h+(n:Int)+2=E := by omega
    have hh : h+(n:Int)=E-2 := by omega
    have safe : Admitted t h E := by
      intro x lo hi
      simpa using g.cells x lo hi
    have leg := refundSource t h n g.origin
    rw [he] at leg
    have leg := leg safe
    rw [hh] at leg
    exact ⟨n+1,leg⟩
  | cons p rest ih =>
    obtain ⟨n,first,new,_⟩ := repay g
    obtain ⟨u,tail⟩ := ih new
    have same : E-1=E+1-2 := by omega
    rw [same] at first
    exact ⟨2*n+3+u,first.comp tail⟩


theorem creditedX (t : Int → Nat) (h : Int) (n : Nat) (take : t h=14)
    (blank : ∀ x, h+(n:Int)+1≤x → t x=0)
    (safe : Admitted t h (h+(n:Int)+1)) :
    ∃ k, Trace (C 23 h t) k
      (C 23 (h+1) (settled (issued t h n) h (h+(n:Int)+3) (headings t h n))) [] := by
  have a := issue t h n take ⟨blank _ (by omega),blank _ (by omega)⟩ safe
  obtain ⟨u,b⟩ := drain (issuedLedger t h n blank safe)
  rw [show h+(n:Int)+3-2=h+(n:Int)+1 by omega] at b
  exact ⟨n+3+u,a.comp b⟩


theorem creditedExact (t : Int → Nat) (h : Int) (n : Nat) (take : t h=14)
    (blank : ∀ x, h+(n:Int)+1≤x → t x=0)
    (safe : Admitted t h (h+(n:Int)+1)) :
    ∃ k, Trace (C 23 h t) k (C 23 (h+1) (creditedOutput t h n)) [] ∧
      ∀ i < k, Paid raw ((system raw 22).advance (C 23 h t) i) := by
  obtain ⟨k,leg⟩ := creditedX t h n take blank safe
  have eq : settled (issued t h n) h (h+(n:Int)+3) (headings t h n)
        = creditedOutput t h n := funext (creditedTape t h n blank safe)
  rw [eq] at leg
  exact ⟨k,leg,fun _ hi => leg.1.paid_before rfl hi⟩


end Z2Prelude94Credit
#print axioms Z2Prelude94Credit.creditedExact
