import Std

/-! Arithmetic-only upper bound for the dry schedule. The worksheet is
a finite list of exact headers with ordered, strictly lower rank children.
No witness material, source authority or Native clock is defined here. -/
namespace StockRankPlanQuote

def reserve (shell fanout : Nat) : Nat → Nat
  | 0 => shell
  | k+1 => shell + fanout * reserve shell fanout k

theorem head_le (shell fanout i : Nat) : shell ≤ reserve shell fanout i := by
  cases i <;> simp [reserve]

theorem grows (shell fanout : Nat) : ∀ i,
    reserve shell fanout i ≤ reserve shell fanout (i+1) := by
  intro i
  induction i with
  | zero => exact head_le shell fanout 1
  | succ i ih =>
    change shell+fanout*reserve shell fanout i ≤ shell+fanout*reserve shell fanout (i+1)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _

theorem monotone (shell fanout : Nat) {i j : Nat} (h : i ≤ j) :
    reserve shell fanout i ≤ reserve shell fanout j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (grows shell fanout _)

theorem sum_le_length {q : List Nat} {w : Nat} (H : ∀ n ∈ q, n ≤ w) :
    q.sum ≤ q.length*w := by
  induction q with
  | nil => simp
  | cons h q ih =>
    have A := H h (List.Mem.head _)
    have B := ih (fun n e => H n (List.Mem.tail _ e))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Indices distinguish all explicit ordered holes; even an identical
child charge must occur once for each allocated header. -/
inductive Envelope (shell fanout : Nat) : Nat → Nat → Prop where
  | row {r own : Nat} {children : List (Nat × Nat)} :
    own ≤ shell → children.length ≤ fanout →
    (∀ c ∈ children, c.1 < r) →
    (∀ c ∈ children, Envelope shell fanout c.1 c.2) →
    Envelope shell fanout r (own+(children.map Prod.snd).sum)

theorem sufficient {shell fanout r v : Nat} (h : Envelope shell fanout r v) :
    v ≤ reserve shell fanout r := by
  induction h with
  | @row r own children localCount branches low down ih =>
    cases r with
    | zero =>
      have clean : children = [] := by
        cases children with
        | nil => rfl
        | cons x tail => exact False.elim (Nat.not_lt_zero _ (low x (List.Mem.head _)))
      simpa [reserve,clean] using localCount
    | succ r =>
      have individual : ∀ n ∈ children.map Prod.snd, n ≤ reserve shell fanout r := by
        intro n used
        obtain ⟨c,seen,rfl⟩ := List.mem_map.mp used
        exact Nat.le_trans (ih c seen) (monotone shell fanout (Nat.le_of_lt_succ (low c seen)))
      have H := sum_le_length individual
      rw [List.length_map] at H
      exact Nat.add_le_add localCount (Nat.le_trans H (Nat.mul_le_mul_right _ branches))

/-- A different audit tariff may be composed on the covered output units.
This statement does not assert that the audit runs in constant time. -/
theorem withFixedCheck {shell fanout r v : Nat} (h : Envelope shell fanout r v)
    (check : Nat → Nat) (mono : ∀ x y, x ≤ y → check x ≤ check y) :
    v + check v ≤ reserve shell fanout r + check (reserve shell fanout r) :=
  Nat.add_le_add (sufficient h) (mono _ _ (sufficient h))

#print axioms sufficient
#print axioms withFixedCheck

end StockRankPlanQuote
