import BeeperPA.Worm.Process

/-!
# Shared Definitions for the 26-State Staircase Transition Beeper (`Stair26`)

Defines the smoothness predicate (`isSmoothFrom`, `isSmooth`) and staircase restart word
(`stair r := Worm.truncStream (fun idx => idx + 1) 0 (r - 1)`) shared between:
- `BeeperPA.Stair26.OrdinalEngine` (smoothed normal-form `< ε₀` termination and `100L` Hardy growth),
- `BeeperPA.Machine26Stair` (physical 26-state Turing machine simulation from blank tape).
-/

set_option autoImplicit false

namespace BeeperPA.Stair26

open BeeperPA.Worm

/-- A word `W` is smooth starting from previous digit `prev` when each step increases by at most `1`. -/
def isSmoothFrom (prev : Nat) : Worm → Bool
  | [] => true
  | w :: ws => decide (w ≤ prev + 1) && isSmoothFrom w ws

/-- Smoothness from the implicit initial digit `0` (`w_0 ≤ 1` and `w_{i+1} ≤ w_i + 1`). -/
def isSmooth (W : Worm) : Bool :=
  isSmoothFrom 0 W

/-- Staircase restart word `stair r` of exact `wormSize = r` (for `1 ≤ r`):
    longest chronological prefix of `(1, 2, 3, ...)` of glyph budget `r - 1`,
    with its final digit clipped if needed (`stair 1 = [0]`, `stair 3 = [1, 0]`, `stair 6 = [1, 2, 0]`). -/
def stair (r : Nat) : Worm :=
  truncStream (fun idx => idx + 1) 0 (r - 1)

theorem stair_ne_nil (r : Nat) : stair r ≠ [] :=
  truncStream_ne_nil _ 0 (r - 1)

theorem wormSize_stair {r : Nat} (hr : 1 ≤ r) : wormSize (stair r) = r := by
  unfold stair
  rw [wormSize_truncStream]
  omega

@[simp] theorem stair_one : stair 1 = [0] := by
  unfold stair
  change truncStream (fun idx => idx + 1) 0 0 = [0]
  rw [truncStream]
  simp

theorem isSmoothFrom_append (prev : Nat) : (U V : Worm) →
    isSmoothFrom prev (U ++ V) =
      (isSmoothFrom prev U && isSmoothFrom (if U.isEmpty then prev else lastVal U) V)
  | [], V => by simp [isSmoothFrom]
  | [u], V => by simp [isSmoothFrom, lastVal]
  | u :: u2 :: us, V => by
    have ih := isSmoothFrom_append u (u2 :: us) V
    simp only [List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, lastVal] at ih ⊢
    conv => lhs; rw [isSmoothFrom.eq_2]
    conv => rhs; arg 1; rw [isSmoothFrom.eq_2]
    rw [ih, Bool.and_assoc]

theorem isSmoothFrom_mono {a b : Nat} (hab : a ≤ b) : (W : Worm) →
    isSmoothFrom a W = true → isSmoothFrom b W = true
  | [], _ => rfl
  | w :: ws, h => by
    simp only [isSmoothFrom, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨by omega, h.2⟩

theorem isSmoothFrom_replicate_zero (prev z : Nat) :
    isSmoothFrom prev (List.replicate z 0) = true := by
  induction z generalizing prev with
  | zero => rfl
  | succ z ih =>
    simp only [List.replicate_succ, isSmoothFrom, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.zero_le _, ih 0⟩

private theorem isSmoothFrom_truncStream_stair : (idx n : Nat) →
    isSmoothFrom idx (truncStream (fun i => i + 1) idx n) = true
  | idx, n => by
    rw [truncStream]
    by_cases h : n ≤ idx + 1
    · simp [h, isSmoothFrom]
    · have hdec : n - (idx + 1 + 1) < n := by omega
      have ih := isSmoothFrom_truncStream_stair (idx + 1) (n - (idx + 1 + 1))
      simp [h, isSmoothFrom, ih]
termination_by _ n => n

/-- Every `stair r` is smooth (`isSmooth (stair r) = true`). -/
theorem isSmooth_stair (r : Nat) : isSmooth (stair r) = true :=
  isSmoothFrom_truncStream_stair 0 (r - 1)

end BeeperPA.Stair26
