import GradedClocks.Internal.ApertureBridge
import GradedClocks.Internal.ApertureKBAdapter

/-! A concrete, ordered comparison, not just a comparison of heights.
Scan 0,...,x for record minima among the E-positions at least x. -/
namespace Aperture.Records
open Descent KB

variable (E : Descent.Order)

def allows : Option Nat → Nat → Bool
  | none, _ => true
  | some j, i => decide (E.lt i j)

def chooseAt (p : Option Nat) (x i : Nat) :=
  allows E p i && decide (x = i ∨ E.lt x i)

def scan (p : Option Nat) (x i : Nat) : Nat → Word
  | 0 => []
  | fuel+1 =>
    if chooseAt E p x i then i :: scan (some i) x (i+1) fuel
    else scan p x (i+1) fuel

def word (x : Nat) := scan E none x 0 (x+1)

noncomputable def seat : Option Nat → Tree Nat
  | none => descent E
  | some p => check E p

theorem possible (p : Option Nat) (x i n : Nat) :
    valid (seat E p) (scan E p x i n) = true := by
  induction n generalizing p i with
  | zero => simp [scan,valid]
  | succ n ih =>
    rw [scan]
    split
    · rename_i a
      have next := ih (some i) (i+1)
      cases p with
      | none => exact next
      | some j =>
        have h : E.lt i j ∧ (x=i ∨ E.lt x i) := by simpa [chooseAt,allows] using a
        rw [seat,checkEq,valid,ite_eq_left h.1]
        exact next
    · exact ih _ _

theorem validWord (x : Nat) : valid (descent E) (word E x) = true :=
  possible E none x 0 (x+1)

theorem independent {p : Option Nat} {x i : Nat} (h : allows E p x = true)
    (skip : ¬chooseAt E p x i = true) : x ≠ i := by
  intro a
  subst i
  simp [chooseAt,h] at skip

theorem nonempty (p : Option Nat) (x i n : Nat)
    (hp : allows E p x = true) (lo : i ≤ x) (endAt : i+n=x+1) :
    scan E p x i n ≠ [] := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [scan]
    split
    · simp
    · rename_i no
      have e := independent E hp no
      exact ih (i+1) (by omega) (by omega)

theorem leftOnly (u : Word) (p : Option Nat) (i x j n : Nat) (lt : i < j) :
    before (i::u) (scan E p x j n) = true := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [scan]
    split
    · simp [before,lt]
    · exact ih (j+1) (by omega)

theorem compared (p : Option Nat) (x y i m n : Nat) (lt : E.lt x y)
    (hp : allows E p x = true) (hq : allows E p y = true)
    (xi : i ≤ x) (yi : i ≤ y) (mx : i+m=x+1) (ny : i+n=y+1) :
    before (scan E p x i m) (scan E p y i n) = true := by
  induction m generalizing p i n with
  | zero => omega
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [scan,scan]
      by_cases right : chooseAt E p y i = true
      · have a : allows E p i = true ∧ (y=i ∨ E.lt y i) := by
          simpa [chooseAt] using right
        have b : E.lt x i := a.2.elim (fun e => e ▸ lt) (fun e => E.trans lt e)
        have left : chooseAt E p x i = true := by simp [chooseAt,a.1,b]
        have neq : x ≠ i := fun e => E.irrefl i (e ▸ b)
        rw [ite_eq_left left,ite_eq_left right]
        simp only [before,Nat.lt_irrefl,decide_false,beq_self_eq_true,Bool.true_and,Bool.false_or]
        have low : allows E (some i) x = true := by simp [allows,b]
        rcases a.2 with eq|less
        · have stop : n=0 := by omega
          rw [stop,scan]
          have present := nonempty E (some i) x (i+1) m low (by omega) (by omega)
          cases w : scan E (some i) x (i+1) m with
          | nil => exact absurd w present
          | cons => rfl
        · have diff : y ≠ i := fun e => E.irrefl i (e ▸ less)
          exact ih _ (i+1) n low (by simp [allows,less]) (by omega) (by omega)
            (by omega) (by omega)
      · rw [ite_eq_right right]
        split
        · exact leftOnly E _ _ _ _ _ _ (Nat.lt_succ_self _)
        · rename_i left
          have xe := independent E hp left
          have ye := independent E hq right
          exact ih _ (i+1) n hp hq (by omega) (by omega) (by omega) (by omega)

theorem monotone {x y : Nat} (e : E.lt x y) : before (word E x) (word E y) = true :=
  compared E none x y 0 _ _ e rfl rfl (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_add _) (Nat.zero_add _)

theorem exactOrder (x y : Nat) :
    before (word E x) (word E y) = true ↔ E.lt x y := by
  refine ⟨fun h => ?_,monotone E⟩
  rcases E.total x y with eq|lt|gt
  · subst y; simp [irr] at h
  · exact lt
  · have b := chain h (monotone E gt)
    simp [irr] at b

theorem reflects (x y : Nat) :
    (KB.order (descent E)).lt (pack (word E x)) (pack (word E y)) ↔ E.lt x y := by
  change earlier (descent E) _ _ = true ↔ E.lt x y
  simp [earlier,unpack_pack,validWord,exactOrder]

#print axioms validWord
#print axioms exactOrder
#print axioms reflects
end Aperture.Records
