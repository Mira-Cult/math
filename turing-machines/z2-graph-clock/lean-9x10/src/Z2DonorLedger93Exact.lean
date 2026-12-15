import Z2DonorCredit93Exact

namespace Z2DonorLedger93Exact
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DonorBody93Exact Z2DonorCredit93Exact

/-- Outstanding 17 cells are precisely the provided finite descending
    roster, not a nonexecuting count. It covers the whole active corridor. -/
structure Ledger (t : Int → Nat) (h E : Int) (loans : List Int) : Prop where
  origin : t h=23
  edge : h+2≤E
  blank : ∀ x, E≤x → t x=0
  bounds : ∀ p∈loans, h<p ∧ p≤E-2
  ordered : loans.Pairwise (fun a b => b<a)
  cells : ∀ x, h<x → x<E →
    if x∈loans then t x=17 else t x∈[1,2,3,5,14]

def refundTape (t : Int → Nat) (p E : Int) := patch (patch t p 1) E 2

theorem repay {t : Int → Nat} {h E p : Int} {rest : List Int}
    (g : Ledger t h E (p::rest)) :
    ∃ n : Nat,
      Leg raw (C 1 (E-2) t) (2*n+3) (C 1 (E-1) (refundTape t p E)) [] ∧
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

def settled (t : Int → Nat) (h E : Int) : List Int → Int → Nat
  | [] => patch t h 2
  | p::rest => settled (refundTape t p E) h (E+1) rest

/-- All physical debt shrinks, one rightmost header per exact copied X.
    The final source refund consumes its own 23, not a remaining 17. -/
theorem drain {t : Int → Nat} {h E : Int} {loans : List Int}
    (g : Ledger t h E loans) :
    ∃ n, Leg raw (C 1 (E-2) t) n (C 23 (h+1) (settled t h E loans)) [] := by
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

/-- Enumerate exactly the old literal heading1 coordinates, right-to-left.
    No proof-supplied list or natural count remains in the credited step. -/
def headings (t : Int → Nat) (h : Int) : Nat → List Int
  | 0 => []
  | n+1 => let p := h+(n:Int)+1
            if t p=1 then p::headings t h n else headings t h n

theorem headingsMem (t : Int → Nat) (h x : Int) (n : Nat) :
    x∈headings t h n ↔ h<x ∧ x<h+(n:Int)+1 ∧ t x=1 := by
  induction n with
  | zero =>
    simp [headings] <;> omega
  | succ n ih =>
    let p := h+(n:Int)+1
    by_cases here:x=p
    · subst x
      have none : p∉headings t h n := by rw [ih]; dsimp [p]; omega
      have hi : h<p ∧ p<h+((n+1:Nat):Int)+1 := by dsimp [p]; omega
      change p∈(if t p=1 then p::headings t h n else headings t h n) ↔ _
      by_cases ink:t p=1
      · simp only [if_pos ink,List.mem_cons,true_or,true_iff]
        exact ⟨hi.1,hi.2,ink⟩
      · simp [ink,none]
    · have range : (h<x ∧ x<h+(n:Int)+1) ↔ (h<x ∧ x<h+((n+1:Nat):Int)+1) := by
        dsimp [p] at here
        omega
      by_cases ink : t p=1
      · simp [headings,show t (h+(n:Int)+1)=1 from ink,show x≠h+(n:Int)+1 from here,ih,← and_assoc,range]
      · simp [headings,show t (h+(n:Int)+1)≠1 from ink,ih,← and_assoc,range]

theorem headingsOrdered (t : Int → Nat) (h : Int) (n : Nat) :
    (headings t h n).Pairwise (fun a b => b<a) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    dsimp only [headings]
    split
    · apply List.pairwise_cons.mpr
      exact ⟨fun x hx => ((headingsMem t h x n).mp hx).2.1,ih⟩
    · exact ih

theorem issuedLedger (t : Int → Nat) (h : Int) (n : Nat)
    (blank : ∀ x, h+(n:Int)+1≤x → t x=0)
    (safe : Admitted t h (h+(n:Int)+1)) :
    Ledger (issued t h n) h (h+(n:Int)+3) (headings t h n) := by
  constructor
  · exact issueSource t h n
  · omega
  · intro x hi
    unfold issued
    rw [patch,if_neg (show x≠h+(n:Int)+1+1 by omega),patch,
      if_neg (show x≠h+(n:Int)+1 by omega),
      rewriteRightOut (x:=x) (Or.inr (by omega)),patch,if_neg (show x≠h by omega)]
    exact blank x (by omega)
  · intro p hp
    have b := (headingsMem t h p n).mp hp
    exact ⟨b.1,by omega⟩
  · exact headingsOrdered t h n
  · intro x lo up
    by_cases early : x<h+(n:Int)+1
    · rw [issueMiddle t h x n ⟨lo,early⟩]
      by_cases ink:t x=1
      · rw [if_pos ((headingsMem t h x n).mpr ⟨lo,early,ink⟩)]
        simp [loanHeading,ink]
      · have no : x∉headings t h n := by intro p; exact ink ((headingsMem t h x n).mp p).2.2
        rw [if_neg no]
        simpa [loanHeading,ink] using safe x lo early
    · have no : x∉headings t h n := by intro p; exact early ((headingsMem t h x n).mp p).2.1
      rw [if_neg no]
      have two := issueTwo t h n
      by_cases atE:x=h+(n:Int)+1
      · rw [atE,two.1]
        simp
      · have atNext : x=h+(n:Int)+2 := by omega
        rw [atNext,two.2]
        simp

theorem creditedX (t : Int → Nat) (h : Int) (n : Nat) (take : t h=14)
    (blank : ∀ x, h+(n:Int)+1≤x → t x=0)
    (safe : Admitted t h (h+(n:Int)+1)) :
    ∃ k, Leg raw (C 23 h t) k
      (C 23 (h+1) (settled (issued t h n) h (h+(n:Int)+3) (headings t h n))) [] := by
  have a := issue t h n take ⟨blank _ (by omega),blank _ (by omega)⟩ safe
  obtain ⟨u,b⟩ := drain (issuedLedger t h n blank safe)
  rw [show h+(n:Int)+3-2=h+(n:Int)+1 by omega] at b
  exact ⟨n+3+u,a.comp b⟩

/-- Exact extensional effect of draining: original nonloans are untouched,
    and each actual restored heading contributes one appended X. -/
theorem drainTape {t : Int → Nat} {h E : Int} {loans : List Int}
    (g : Ledger t h E loans) (x : Int) :
    settled t h E loans x =
      if x=h then 2 else if x∈loans then 1
      else if E≤x ∧ x<E+(loans.length:Int) then 2 else t x := by
  induction loans generalizing t E with
  | nil =>
    simp [settled,patch,show ¬ (E≤x ∧ x<E) by omega]
  | cons p rest ih =>
    obtain ⟨_,_,new,_⟩ := repay g
    have atp := g.bounds p (by simp)
    rw [settled,ih new]
    by_cases a:x=h
    · simp [a]
    by_cases b:x=p
    · subst x
      have not : p∉rest := by
        intro inside
        have contra := (List.pairwise_cons.mp g.ordered).1 p inside
        omega
      have before : ¬ E+1≤p := by omega
      simp [a,not,before,refundTape,patch,show p≠E by omega]
    by_cases c:x∈rest
    · simp [a,c]
    by_cases atE:x=E
    · subst x
      simp [a,b,c,refundTape,patch] <;> omega
    have range : (E+1≤x ∧ x<E+1+(rest.length:Int)) ↔
        (E≤x ∧ x<E+((p::rest).length:Int)) := by simp; omega
    simp [a,b,c,atE,range,refundTape,patch]

theorem issuedOutside (t : Int → Nat) (h x : Int) (n : Nat)
    (out : x<h ∨ h+(n:Int)+3≤x) : issued t h n x=t x := by
  unfold issued
  rw [patch,if_neg (show x≠h+(n:Int)+1+1 by omega),
      patch,if_neg (show x≠h+(n:Int)+1 by omega),
      rewriteRightOut (x:=x) (by omega),patch,if_neg (show x≠h by omega)]

theorem creditedTape (t : Int → Nat) (h : Int) (n : Nat)
    (blank : ∀ x, h+(n:Int)+1≤x → t x=0)
    (safe : Admitted t h (h+(n:Int)+1)) (x : Int) :
    settled (issued t h n) h (h+(n:Int)+3) (headings t h n) x =
      if x=h then 2 else
      if h+(n:Int)+1≤x ∧ x<h+(n:Int)+3+((headings t h n).length:Int)
      then 2 else t x := by
  let E := h+(n:Int)+1
  let L := headings t h n
  have g := issuedLedger t h n blank safe
  rw [drainTape g]
  by_cases a:x=h
  · simp [a]
  by_cases inL:x∈L
  · have this := (headingsMem t h x n).mp inL
    have before : ¬ E≤x := by dsimp [E]; omega
    simp [a,show x∈headings t h n from inL,show ¬ h+(n:Int)+1≤x from before,this.2.2]
  have no : x∉headings t h n := inL
  by_cases old:x<E
  · have older : ¬ h+(n:Int)+3≤x := by dsimp [E] at old; omega
    simp only [a,if_false,if_neg no,if_neg (show ¬ (h+(n:Int)+1≤x ∧ x<h+(n:Int)+3+((headings t h n).length:Int)) by dsimp [E] at old; omega),
      if_neg (show ¬ (h+(n:Int)+3≤x ∧ x<h+(n:Int)+3+((headings t h n).length:Int)) by omega)]
    by_cases left:x<h
    · exact issuedOutside t h x n (Or.inl left)
    · have ink : t x≠1 := by
        intro y
        exact inL ((headingsMem t h x n).mpr ⟨by omega,old,y⟩)
      rw [issueMiddle t h x n ⟨by omega,old⟩]
      simp [loanHeading,ink]
  by_cases added : x<h+(n:Int)+3
  · have xE : x=E ∨ x=E+1 := by dsimp [E] at *; omega
    have top : x<h+(n:Int)+3+((headings t h n).length:Int) := by omega
    simp only [a,if_false,if_neg no,
      if_neg (show ¬ (h+(n:Int)+3≤x ∧ x<h+(n:Int)+3+((headings t h n).length:Int)) by omega),
      if_pos (show h+(n:Int)+1≤x ∧ x<h+(n:Int)+3+((headings t h n).length:Int) from ⟨by omega,top⟩)]
    have two := issueTwo t h n
    rcases xE with q|q
    · exact q ▸ two.1
    · have hh : E+1=h+(n:Int)+2 := by dsimp [E]; omega
      rw [q,hh]; exact two.2
  · have e : issued t h n x=t x := issuedOutside t h x n (Or.inr (by omega))
    have same : (h+(n:Int)+3≤x ∧ x<h+(n:Int)+3+((headings t h n).length:Int)) ↔
        (h+(n:Int)+1≤x ∧ x<h+(n:Int)+3+((headings t h n).length:Int)) := by omega
    simp only [a,if_false,if_neg no,e,same]

def creditedOutput (t : Int → Nat) (h : Int) (n : Nat) (x : Int) : Nat :=
  if x=h then 2 else
  if h+(n:Int)+1≤x ∧ x<h+(n:Int)+3+((headings t h n).length:Int)
  then 2 else t x

theorem creditedExact (t : Int → Nat) (h : Int) (n : Nat) (take : t h=14)
    (blank : ∀ x, h+(n:Int)+1≤x → t x=0)
    (safe : Admitted t h (h+(n:Int)+1)) :
    ∃ k, Leg raw (C 23 h t) k (C 23 (h+1) (creditedOutput t h n)) [] ∧
      ∀ i<k, Paid raw ((system raw 22).advance (C 23 h t) i) := by
  obtain ⟨k,leg⟩ := creditedX t h n take blank safe
  have eq : settled (issued t h n) h (h+(n:Int)+3) (headings t h n)
        = creditedOutput t h n := funext (creditedTape t h n blank safe)
  rw [eq] at leg
  exact ⟨k,leg,fun _ hi => leg.paid_before rfl hi⟩

#print axioms creditedExact
#print axioms creditedTape
#print axioms drainTape
#print axioms headingsMem
#print axioms creditedX
#print axioms repay
#print axioms drain
end Z2DonorLedger93Exact
