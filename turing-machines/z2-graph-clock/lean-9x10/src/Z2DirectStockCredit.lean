import Z2DirectStockCold
import Z2DonorBody93Exact
namespace Z2DirectStockCredit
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

def Admitted (t : Int→Nat) (l e : Int) : Prop := Corridor [1,2,3,4,5] t l e
def loanHeading (a : Nat) := if a=2 then 16 else a
def issued (t : Int→Nat) (h : Int) (n : Nat) : Int→Nat :=
  let a := patch t h 8
  let b := rewriteRight a (h+1) n loanHeading
  patch (patch b (h+(n:Int)+1) 1) (h+(n:Int)+2) 1

theorem issue (t : Int→Nat) (h : Int) (n : Nat)
    (take : t h=4) (virgin : t (h+(n:Int)+1)=0 ∧ t (h+(n:Int)+2)=0)
    (safe : Admitted t h (h+(n:Int)+1)) :
    Trace (C 7 h t) (n+3) (C 3 (h+(n:Int)+1) (issued t h n)) [] := by
  let E := h+(n:Int)+1
  let a := patch t h 8
  let b := rewriteRight a (h+1) n loanHeading
  have aEq (x : Int) (h₁ : h<x) : a x=t x := by simp [a,patch,show x≠h by omega]
  have s₀ : Trace (C 7 h t) 1 (C 16 (h+1) a) [] :=
    safeKick take (show raw17 7 4=some ⟨8,.right,.work 16,none⟩ by decide)
  have s₁ : Trace (C 16 (h+1) a) n (C 16 E b) [] := by
    have l := mapScan 16 (h+1) a n loanHeading (by
      intro i hi
      let x := h+1+(i:Int)
      have lo : h<x := by dsimp [x]; omega
      have up : x<E := by dsimp [x,E]; omega
      change raw17 16 (a x)=some ⟨loanHeading (a x),.right,.work 16,none⟩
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
  have bnext : patch b E 1 (E+1)=0 := by
    have eq : E+1=h+(n:Int)+2 := by dsimp [E]; omega
    rw [patch,if_neg (show E+1≠E by omega)]
    change rewriteRight a (h+1) n loanHeading (E+1)=0
    rw [rewriteRightOut (x:=E+1) (Or.inr (by dsimp [E]; omega)),aEq (E+1) (by dsimp [E]; omega),eq]
    exact virgin.2
  have s₂ : Trace (C 16 E b) 1 (C 2 (E+1) (patch b E 1)) [] :=
    safeKick be (show raw17 16 0=some ⟨1,.right,.work 2,none⟩ by decide)
  have s₃ := safeKick bnext (show raw17 2 0=some ⟨1,.left,.work 3,none⟩ by decide)
  rw [show Direction.left.move (E+1)=E by simp [Direction.move]] at s₃
  have all := ((s₀.comp s₁).comp s₂).comp s₃
  rw [show 1+n+1+1=n+3 by omega] at all
  rw [show E+1=h+(n:Int)+2 by dsimp [E]; omega] at all
  exact all


private theorem scanL (t : Int → Nat) (p : Int) (n : Nat)
    (safe : Admitted t p (p+(n:Int)+2)) :
    Trace (C 3 (p+(n:Int)) t) n (C 3 p t) [] := by
  have l := scan 3 (p+(n:Int)) t .left n (by
    intro i hi
    let x := atHead .left (p+(n:Int)) i
    have l : p<x := by dsimp [x,atHead]; omega
    have r : x<p+(n:Int)+2 := by dsimp [x,atHead]; omega
    change raw17 3 (t x)=some ⟨t x,.left,.work 3,none⟩
    have e := safe x l r
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with e|e|e|e|e <;> rw [e] <;> decide)
  rw [show atHead .left (p+(n:Int)) n=p by simp [atHead]] at l
  exact l

/-- A single rightmost owned heading loan. The cursor is at E−2 and the
    nearest live heading loan 16 is p. Returning changes exactly p and the old EOF. -/
theorem refundRightmost (t : Int → Nat) (p : Int) (n : Nat) (atLoan : t p=16)
    (virgin : t (p+(n:Int)+2)=0) (safe : Admitted t p (p+(n:Int)+2)) :
    Trace (C 3 (p+(n:Int)) t) (2*n+3)
      (C 3 (p+(n:Int)+1) (patch (patch t p 2) (p+(n:Int)+2) 1)) [] := by
  let E := p+(n:Int)+2
  let a := patch t p 2
  have same (x : Int) (l : p<x) : a x=t x := by simp [a,patch,show x≠p by omega]
  have r₀ : Trace (C 3 p t) 1 (C 2 (p+1) a) [] :=
    safeKick atLoan (show raw17 3 16=some ⟨2,.right,.work 2,none⟩ by decide)
  have r₁ : Trace (C 2 (p+1) a) (n+1) (C 2 E a) [] := by
    have w := scan 2 (p+1) a .right (n+1) (by
      intro i hi
      let x := atHead .right (p+1) i
      have l : p<x := by dsimp [x,atHead]; omega
      have r : x<E := by dsimp [x,atHead,E]; omega
      change raw17 2 (a x)=some ⟨a x,.right,.work 2,none⟩
      rw [same x l]
      have e := safe x l r
      simp only [List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with e|e|e|e|e <;> rw [e] <;> decide)
    rw [show atHead .right (p+1) (n+1)=E by simp [atHead,E]; omega] at w
    exact w
  have r₂ := safeKick (show a E=0 by rw [same E (by dsimp [E]; omega)]; exact virgin)
    (show raw17 2 0=some ⟨1,.left,.work 3,none⟩ by decide)
  rw [show Direction.left.move E=p+(n:Int)+1 by simp [E,Direction.move]; omega] at r₂
  have full := (((scanL t p n safe).comp r₀).comp r₁).comp r₂
  rw [show n+1+(n+1)+1=2*n+3 by omega] at full
  exact full

theorem refundSource (t : Int → Nat) (h : Int) (n : Nat) (atLoan : t h=8)
    (safe : Admitted t h (h+(n:Int)+2)) :
    Trace (C 3 (h+(n:Int)) t) (n+1) (C 7 (h+1) (patch t h 1)) [] :=
  (scanL t h n safe).comp
    (safeKick atLoan (show raw17 3 8=some ⟨1,.right,.work 7,none⟩ by decide))



theorem issueSource (t : Int → Nat) (h : Int) (n : Nat) : issued t h n h=8 := by
  unfold issued
  rw [patch,if_neg (show h≠h+(n:Int)+2 by omega),
      patch,if_neg (show h≠h+(n:Int)+1 by omega),
      rewriteRightOut (x:=h) (Or.inl (by omega))]
  simp [patch]

theorem issueMiddle (t : Int → Nat) (h x : Int) (n : Nat)
    (between : h<x ∧ x<h+(n:Int)+1) : issued t h n x=loanHeading (t x) := by
  have mid : h+1≤x ∧ x<h+1+(n:Int) := by omega
  unfold issued
  rw [patch,if_neg (show x≠h+(n:Int)+2 by omega),
      patch,if_neg (show x≠h+(n:Int)+1 by omega),rewriteRight,if_pos mid,
      patch,if_neg (show x≠h by omega)]

theorem issueTwo (t : Int → Nat) (h : Int) (n : Nat) :
    issued t h n (h+(n:Int)+1)=1 ∧ issued t h n (h+(n:Int)+2)=1 := by
  simp [issued,patch,show h+(n:Int)+1≠h+(n:Int)+2 by omega]


/-- Outstanding internal 0 cells are precisely the provided finite descending
    roster, not a nonexecuting count. It covers the whole active corridor. -/
structure Ledger (t : Int → Nat) (h E : Int) (loans : List Int) : Prop where
  origin : t h=8
  edge : h+2≤E
  blank : ∀ x, E≤x → t x=0
  bounds : ∀ p∈loans, h<p ∧ p≤E-2
  ordered : loans.Pairwise (fun a b => b<a)
  cells : ∀ x, h<x → x<E →
    if x∈loans then t x=16 else t x∈[1,2,3,4,5]

def refundTape (t : Int → Nat) (p E : Int) := patch (patch t p 2) E 1

theorem repay {t : Int → Nat} {h E p : Int} {rest : List Int}
    (g : Ledger t h E (p::rest)) :
    ∃ n : Nat,
      Trace (C 3 (E-2) t) (2*n+3) (C 3 (E-1) (refundTape t p E)) [] ∧
      Ledger (refundTape t p E) h (E+1) rest ∧ (n:Int)=E-2-p := by
  have hb := g.bounds p (by simp)
  have order := List.pairwise_cons.mp g.ordered
  have atP : t p=16 := by simpa using g.cells p hb.1 (by omega)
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
  | [] => patch t h 1
  | p::rest => settled (refundTape t p E) h (E+1) rest

/-- All physical debt shrinks, one rightmost header per exact copied X.
    The final source refund consumes its own ink3, not a remaining ink7. -/
theorem drain {t : Int → Nat} {h E : Int} {loans : List Int}
    (g : Ledger t h E loans) :
    ∃ n, Trace (C 3 (E-2) t) n (C 7 (h+1) (settled t h E loans)) [] := by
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

/-- Enumerate exactly the old literal heading4 coordinates, right-to-left.
    No proof-supplied list or natural count remains in the credited step. -/
def headings (t : Int → Nat) (h : Int) : Nat → List Int
  | 0 => []
  | n+1 => let p := h+(n:Int)+1
            if t p=2 then p::headings t h n else headings t h n

theorem headingsMem (t : Int → Nat) (h x : Int) (n : Nat) :
    x∈headings t h n ↔ h<x ∧ x<h+(n:Int)+1 ∧ t x=2 := by
  induction n with
  | zero =>
    simp [headings]; omega
  | succ n ih =>
    let p := h+(n:Int)+1
    by_cases here:x=p
    · subst x
      have none : p∉headings t h n := by rw [ih]; dsimp [p]; omega
      have hi : h<p ∧ p<h+((n+1:Nat):Int)+1 := by dsimp [p]; omega
      change p∈(if t p=2 then p::headings t h n else headings t h n) ↔ _
      by_cases ink:t p=2
      · simp only [if_pos ink,List.mem_cons,true_or,true_iff]
        exact ⟨hi.1,hi.2,ink⟩
      · simp [ink,none]
    · have range : (h<x ∧ x<h+(n:Int)+1) ↔ (h<x ∧ x<h+((n+1:Nat):Int)+1) := by
        dsimp [p] at here
        omega
      by_cases ink : t p=2
      · simp [headings,show t (h+(n:Int)+1)=2 from ink,show x≠h+(n:Int)+1 from here,ih,← and_assoc,range]
      · simp [headings,show t (h+(n:Int)+1)≠2 from ink,ih,← and_assoc,range]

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
    rw [patch,if_neg (show x≠h+(n:Int)+2 by omega),patch,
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
      by_cases ink:t x=2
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

theorem creditedX (t : Int → Nat) (h : Int) (n : Nat) (take : t h=4)
    (blank : ∀ x, h+(n:Int)+1≤x → t x=0)
    (safe : Admitted t h (h+(n:Int)+1)) :
    ∃ k, Trace (C 7 h t) k
      (C 7 (h+1) (settled (issued t h n) h (h+(n:Int)+3) (headings t h n))) [] := by
  have a := issue t h n take ⟨blank _ (by omega),blank _ (by omega)⟩ safe
  obtain ⟨u,b⟩ := drain (issuedLedger t h n blank safe)
  rw [show h+(n:Int)+3-2=h+(n:Int)+1 by omega] at b
  exact ⟨n+3+u,a.comp b⟩

/-- Exact extensional effect of draining: original nonloans are untouched,
    and each actual restored heading contributes one appended X. -/
theorem drainTape {t : Int → Nat} {h E : Int} {loans : List Int}
    (g : Ledger t h E loans) (x : Int) :
    settled t h E loans x =
      if x=h then 1 else if x∈loans then 2
      else if E≤x ∧ x<E+(loans.length:Int) then 1 else t x := by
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
      simp [a,b,c,refundTape,patch]
    have range : (E+1≤x ∧ x<E+1+(rest.length:Int)) ↔
        (E≤x ∧ x<E+((p::rest).length:Int)) := by simp; omega
    simp [a,b,c,atE,range,refundTape,patch]

theorem issuedOutside (t : Int → Nat) (h x : Int) (n : Nat)
    (out : x<h ∨ h+(n:Int)+3≤x) : issued t h n x=t x := by
  unfold issued
  rw [patch,if_neg (show x≠h+(n:Int)+2 by omega),
      patch,if_neg (show x≠h+(n:Int)+1 by omega),
      rewriteRightOut (x:=x) (by omega),patch,if_neg (show x≠h by omega)]

theorem creditedTape (t : Int → Nat) (h : Int) (n : Nat)
    (blank : ∀ x, h+(n:Int)+1≤x → t x=0)
    (safe : Admitted t h (h+(n:Int)+1)) (x : Int) :
    settled (issued t h n) h (h+(n:Int)+3) (headings t h n) x =
      if x=h then 1 else
      if h+(n:Int)+1≤x ∧ x<h+(n:Int)+3+((headings t h n).length:Int)
      then 1 else t x := by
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
    · have ink : t x≠2 := by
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
  if x=h then 1 else
  if h+(n:Int)+1≤x ∧ x<h+(n:Int)+3+((headings t h n).length:Int)
  then 1 else t x

theorem creditedExact (t : Int → Nat) (h : Int) (n : Nat) (take : t h=4)
    (blank : ∀ x, h+(n:Int)+1≤x → t x=0)
    (safe : Admitted t h (h+(n:Int)+1)) :
    ∃ k, Trace (C 7 h t) k (C 7 (h+1) (creditedOutput t h n)) [] ∧
      ∀ i<k, Paid raw17 ((system raw17 22).advance (C 7 h t) i) := by
  obtain ⟨k,leg⟩ := creditedX t h n take blank safe
  have eq : settled (issued t h n) h (h+(n:Int)+3) (headings t h n)
        = creditedOutput t h n := funext (creditedTape t h n blank safe)
  rw [eq] at leg
  exact ⟨k,leg,fun _ hi => leg.paid_before rfl hi⟩



end Z2DirectStockCredit
#print axioms Z2DirectStockCredit.creditedExact
