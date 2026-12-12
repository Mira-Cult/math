import PAReindex
/-! A primitive-recursive bijection onto a predicate that contains
all triangular numbers. Fix other members; rank nonmembers and triangular
numbers together by natural order and send this rank to a triangular number. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib.Rows

open Aperture.Bridge Aperture.Code Aperture.Batch

def slot (i : Nat) := encode i 0

theorem rise (i : Nat) : slot i + 1 ≤ slot (i+1) := by
  simp only [slot,encode,Nat.add_zero,tri];omega

theorem slotCut (i : Nat) : Coeff.cut (slot i) = 0 := Coeff.cut_pair i 0
theorem slotHead (i : Nat) : Coeff.head (slot i) = i := Coeff.head_pair i 0

variable (q : PR 1)

def reserve : PR 1 := chooseZero q (inc .zero)
    (chooseZero (one second (.proj 0)) (inc .zero) .zero)

def count : PR 1 := .recN .zero (chooseZero (one (reserve q) (.proj 1))
    (.proj 0) (inc (.proj 0)))

def image : PR 1 := chooseZero (reserve q) (.proj 0) (one triangle (count q))

def special (x : Nat) := unary (reserve q) x ≠ 0

theorem reserve_iff (x : Nat) : special q x ↔ unary q x = 0 ∨ Coeff.cut x = 0 := by
  unfold special reserve unary
  rw [runChoose,runInc,runChoose,runOne,runSecond,runInc]
  change (if unary q x = 0 then 1 else if Coeff.cut x = 0 then 1 else 0) ≠ 0 ↔ _
  by_cases p : unary q x = 0 <;> by_cases t : Coeff.cut x = 0 <;> simp_all [unary]

theorem reserved (i : Nat) : special q (slot i) :=
  (reserve_iff q _).mpr (.inr (slotCut _))

abbrev tally (x : Nat) := unary (count q) x

theorem step (x : Nat) :
    tally q (x+1) = if unary (reserve q) x = 0 then tally q x else tally q x + 1 := by
  change (chooseZero (one (reserve q) (.proj 1)) (.proj 0) (inc (.proj 0)) : PR 2).eval
    (cons (tally q x) (cons x Fin.elim0)) = _
  rw [runChoose,runOne,runInc]
  rfl

theorem charged {x : Nat} (h : special q x) : tally q (x+1) = tally q x + 1 := by
  rw [step,ite_eq_right h]

theorem higher {x y : Nat} (h : x ≤ y) : tally q x ≤ tally q y := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [step]; split <;> omega

theorem equal {x y : Nat} (h : special q x) (k : special q y)
    (s : tally q x = tally q y) : x=y := by
  rcases Nat.lt_trichotomy x y with xy|z|yx
  · have l := higher q xy; rw [charged q h] at l; omega
  · exact z
  have l := higher q yx; rw [charged q k] at l; omega

theorem lower (i : Nat) : i ≤ tally q (slot i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have t := higher q (rise i)
    rw [charged q (reserved q i)] at t
    omega

theorem exactCount (m i : Nat) (l : i < tally q m) :
    ∃ x, x < m ∧ special q x ∧ tally q x = i := by
  induction m with
  | zero => exact (Nat.not_lt_zero _ l).elim
  | succ m ih =>
    by_cases b : i < tally q m
    · obtain ⟨x,h,n,r⟩ := ih b
      exact ⟨x, by omega, n, r⟩
    rw [step] at l
    split at l
    · contradiction
    next h => exact ⟨m,Nat.lt_succ_self m,h,by omega⟩

theorem moved {x : Nat} (h : special q x) :
    unary (image q) x = slot (tally q x) := by
  unfold image unary
  unfold special unary at h
  rw [runChoose,ite_eq_right h,runOne,runTriangle]
  rfl

theorem fixed {x : Nat} (h : ¬ special q x) :
    unary (image q) x = x := by
  have a : (reserve q).eval (cons x Fin.elim0) = 0 := Decidable.byContradiction h
  unfold image unary
  rw [runChoose,ite_eq_left a]
  rfl

theorem lands (ok : ∀ i, unary q (slot i) ≠ 0) (x : Nat) :
    unary q (unary (image q) x) ≠ 0 := by
  by_cases p : special q x
  · rw [moved q p]; exact ok _
  rw [fixed q p]
  exact fun l => p ((reserve_iff q _).mpr (.inl l))

theorem injective (x y : Nat) (e : unary (image q) x = unary (image q) y) : x=y := by
  by_cases p : special q x
  · rw [moved q p] at e
    by_cases r : special q y
    · rw [moved q r] at e
      exact equal q p r (by simpa only [slotHead] using congrArg Coeff.head e)
    rw [fixed q r] at e
    exact (r (e ▸ reserved q _)).elim
  rw [fixed q p] at e
  by_cases r : special q y
  · rw [moved q r] at e
    exact (p (e.symm ▸ reserved q _)).elim
  rwa [fixed q r] at e

theorem hits (y : Nat) (h : unary q y ≠ 0) : ∃ x, unary (image q) x = y := by
  by_cases p : special q y
  · have t := ((reserve_iff q y).mp p).resolve_left h
    have w : slot (Coeff.head y) = y := by
      unfold slot;rw [← t]; exact encoded y
    obtain ⟨x,_,r,c⟩ := exactCount q _ (Coeff.head y) (lower q (Coeff.head y+1))
    exact ⟨x,by rw [moved q r,c,w]⟩
  exact ⟨y,fixed q p⟩

#print axioms image
#print axioms injective
#print axioms hits
end PALogic.Spec.PA.Unary.Fib.Rows
