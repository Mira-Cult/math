import FiniteOrderAnalysis.Internal.ApertureDiagramTotal
import FiniteOrderAnalysis.Internal.ApertureDiagramEquivalent

/-! Standard agreement and a necessary escape condition. A bad
history stream must actually leave the standard values somewhere
within standard finite distance of *each* starting index. -/
namespace Aperture.Names
open Bridge Formula Z3Source Z3Source.Diagram Descent
variable {k n : Nat} {M : Henkin k} {p : PR 2} {G : Nat}

def numeral : Nat → NumTm
  | 0 => .zero
  | n+1 => (numeral n).succ

theorem numeralInjective (g : 2 ≤ k) {i j : Nat}
    (h : Equal M (numeral i) (numeral j)) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact (notZero M g _ (Equal.symm g h)).elim
  | succ i ih =>
    cases j with
    | zero => exact (notZero M g _ h).elim
    | succ j => exact congrArg Nat.succ (ih (Equal.before g h))

def quoteVec (xs : Fin n → Nat) : Terms n := fun i => numeral (xs i)

theorem quoteCons (x : Nat) (xs : Fin n → Nat) :
    quoteVec (cons x xs) = terms (numeral x) (quoteVec xs) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem agrees (M : Henkin k) (g : 2 ≤ k) (p : PR n) (xs : Fin n → Nat) :
    Graph M p (quoteVec xs) (numeral (p.eval xs)) := by
  induction p with
  | zero | succ | proj => exact Equal.refl g _
  | comp p ps a c =>
    rw [PR.eval,compGraph g]
    exact ⟨quoteVec (fun i => (ps i).eval xs),fun i => c i xs,a _⟩
  | @recN n b f a c =>
    let ys : Fin n → Nat := fun i => xs i.succ
    have split : xs = cons (xs 0) ys := by
      funext i; cases i using Fin.cases <;> rfl
    let w := Nat.rec (motive := fun _ => Nat) (b.eval ys)
      (fun j r => f.eval (cons r (cons j ys)))
    rw [split,quoteCons]
    change Rec M b f (quoteVec ys) (numeral (xs 0)) (numeral (w (xs 0)))
    generalize xs 0 = i
    induction i with
    | zero => exact Rec.start g (a ys)
    | succ j ih =>
      have v := c (cons (w j) (cons j ys))
      rw [quoteCons,quoteCons] at v
      exact Rec.advance g ih v

theorem numericGraph (g : 2 ≤ k) (p : PR n) (xs : Fin n → Nat) (y : Nat) :
    Graph M p (quoteVec xs) (numeral y) ↔ y = p.eval xs := by
  refine ⟨fun h => numeralInjective g (unique g h (agrees M g p xs)),?_⟩
  rintro rfl
  exact agrees M g p xs

theorem standardLink (g : 2 ≤ k) (p : PR 2) (x y : Nat) :
    M.truth (relation p (numeral y) (numeral x)) ↔ test p y x = 1 := by
  have h := numericGraph (M := M) g p (cons y (cons x Fin.elim0)) 1
  have u : quoteVec Fin.elim0 = Fin.elim0 := by funext j; exact Fin.elim0 j
  rw [quoteCons,quoteCons,u,eq_comm] at h
  exact h

def advance (i : NumTm) : Nat → NumTm
  | 0 => i
  | n+1 => (advance i n).succ

def StandardAt (M : Henkin k) (G : Nat) (i : NumTm) :=
  ∃ x : Nat, ∃ t, M.truth (record G i t) ∧ Equal M t (numeral x)

def Escapes (M : Henkin k) (G : Nat) :=
  ∀ i, ∃ n : Nat, ¬ StandardAt M G (advance i n)

theorem escape (g : 2 ≤ k) (E : Order)
    (same : ∀ y x, test p y x = if E.lt y x then 1 else 0)
    (h : Chain M p G) : Escapes M G := by
  intro i
  apply Classical.byContradiction
  intro never
  have st (n : Nat) : StandardAt M G (advance i n) :=
    Classical.byContradiction (fun no => never ⟨n,no⟩)
  have impossible (x : Nat) : ∀ (n : Nat) t, M.truth (record G (advance i n) t) →
      Equal M t (numeral x) → False := by
    induction x using E.wf.induction with
    | h x ih =>
      intro n t a b
      obtain ⟨y,u,c,d⟩ := st (n+1)
      have w : Graph M p (terms u (terms t Fin.elim0)) (numeral 1) :=
        h.2 _ t u a c
      have e := Graph.input w g (Coequal.cons d (Coequal.cons b (Coequal.refl g _)))
      have l := (standardLink (M := M) g p x y).mp e
      rw [same] at l
      split at l
      · rename_i f; exact ih y f (n+1) u c d
      · contradiction
  obtain ⟨x,t,a,b⟩ := st 0
  exact impossible x 0 t a b

theorem historyEscape (d : Nat) {M : Henkin 3} (h : Chain M (Code.program d) G) :
    Escapes M G :=
  escape (by decide) (Code.historyOrder d) (Code.decides d) h

theorem missesTailEscape : (¬Code.CofinalProofs) ↔
    ∃ n, ∀ d ≥ n, ∃ M : Henkin 3, ∃ G, Chain M (Code.program d) G ∧ Escapes M G := by
  rw [missesTail]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n,fun d g => ?_⟩
    obtain ⟨M,G,a⟩ := h d g
    exact ⟨M,G,a,historyEscape d a⟩
  · rintro ⟨n,h⟩
    refine ⟨n,fun d g => ?_⟩
    obtain ⟨M,G,a,_⟩ := h d g
    exact ⟨M,G,a⟩

end Aperture.Names
