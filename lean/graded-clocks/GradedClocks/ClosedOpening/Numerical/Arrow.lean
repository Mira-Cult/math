import GradedClocks.ArrowFloor.Rule
import GradedClocks.ClosedOpening.Numerical.Interface

/-!
# Arrow-only constituent of the fixed-width word test

Search terms · arrow Build residues | unbounded launch fuel | terminal digit |
raw transition override | partial recognizer

At positive Build fuel the last two residues consume the current digit and
return the blocked state. The very next step returns no state. In particular
the override must leave the fuel-zero selection rule untouched.
-/
set_option autoImplicit false

namespace Aperture.Graded.Port.Numerical
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code
open Graded.Code

def arrowNext (d a : Nat) : State Nat Nat → Option (State Nat Nat)
  | .run x (i :: k) => some (step (Arrow.board d) x k a i)
  | _ => none

theorem arrowPlay_cons (d a : Nat) (s : State Nat Nat) (w : List Nat) :
    Arrow.play (Arrow.board d) s (a :: w) =
      (arrowNext d a s).bind (fun t => Arrow.play (Arrow.board d) t w) := by
  cases s with
  | blocked => rfl
  | run x k => cases k <;> rfl

/-- The two implementations agree on the entire selection function,
including zero fuel and arbitrary pool lengths. -/
theorem arrowBoard (d : Nat) : Arrow.board d = ArrowFloor.arrowClock d := by
  have eq : Arrow.select = fun p l a => if p != 0 && decide (3 ≤ a % 5) then
      .pick l else (clock 0 d).select p l a := by
    funext p l a
    cases p with
    | zero => rfl
    | succ p =>
      rcases show a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 by omega with e|e|e|e|e <;>
        simp [Arrow.select, clock, e]
  unfold Arrow.board
  rw [eq]
  rfl

/-- Keep the public numerical program unchanged, so the same graph can
be used both in the arrow proof and as a constituent of the union. -/
def arrowNextPR := ArrowFloor.transition

theorem arrowNextPR_exact (d : Nat) (s : State Nat Nat) (a : Nat) :
    test (arrowNextPR d) (Graded.Code.state s) a =
      ((arrowNext d a s).map (fun t => Graded.Code.state t + 1)).getD 0 := by
  cases s with
  | blocked => exact ArrowFloor.blockedExact d a
  | run x k =>
    cases k with
    | nil => exact ArrowFloor.doneExact d x a
    | cons i k =>
      rw [arrowNext, arrowBoard]
      exact ArrowFloor.moveExact d x k i a

/-- All launch digits, including those larger than the width, survive
as the fuel of the first Build. -/
theorem arrow_launch (d a : Nat) :
    test (arrowNextPR d) (state start) a =
      state (.run .dot [.build a [wrap d .dot], .observe]) + 1 := by
  rw [arrowNextPR_exact]
  rfl

/-- A forbidden positive-fuel Build consumes one last digit. Its result
is a real state, but the state admits no continuation. -/
theorem arrow_refusal (d n a b : Nat) (x : Arrow.V) (l : List Arrow.V) (k : List Arrow.I)
    (h : a % 5 = 3 ∨ a % 5 = 4) :
    test (arrowNextPR d) (state (.run x (.build (n+1) l :: k))) a = state .blocked + 1 ∧
    test (arrowNextPR d) (state .blocked) b = 0 := by
  rw [arrowNextPR_exact,arrowNextPR_exact,arrowNext,Arrow.breach d n a l x k h]
  exact ⟨rfl,rfl⟩

end Aperture.Graded.Port.Numerical
