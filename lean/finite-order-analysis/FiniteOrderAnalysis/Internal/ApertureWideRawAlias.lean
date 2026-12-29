import Lean.Meta.Tactic.Simp.RegisterCommand
import GradedClocks.Internal.AperturePrimitive
import GradedClocks.Internal.ApertureBatch
import GradedClocks.Internal.AperturePointers
import GradedClocks.Internal.AperturePR
import GradedClocks.Internal.ApertureBridge
import GradedClocks.Internal.ApertureKBAdapter
import GradedClocks.Internal.ApertureHistoryAdapter
import GradedClocks.Internal.ApertureCompare
import GradedClocks.Internal.ApertureRecognizer
import GradedClocks.Internal.ApertureNumeric
import GradedClocks.Internal.ApertureLinkCode
import GradedClocks.Internal.ApertureGradedRank
import GradedClocks.Internal.ApertureGradedLinkCode
import GradedClocks.Internal.ApertureGradedBoxCode
import GradedClocks.Internal.ApertureGradedStateCode
import GradedClocks.Internal.ApertureGradedFaces
import GradedClocks.Internal.ApertureGradedWireCode
import GradedClocks.Internal.ApertureGradedTransition
import GradedClocks.Internal.ApertureOrder
import GradedClocks.Internal.ApertureGradedRecognizer
import GradedClocks.Internal.ApertureWideMap
import GradedClocks.Internal.ApertureWideStep
import GradedClocks.Internal.ApertureWideKernel
import GradedClocks.Internal.ApertureWideProgram

/-! Ordered lift of every physical alias to a higher grade.
Collapsing repeated hit digits by taking their residue alone would
not suffice: the source KB order distinguishes those digits. -/
namespace Aperture.Graded.Wide
open Aperture.KB hiding legal legalExact

def stripe (g u : Nat) := (g+3)*u + u%(g+1)

theorem stripeMod (g u : Nat) : stripe g u % (g+3) = u%(g+1) := by
  rw [stripe,Nat.mul_add_mod,Nat.mod_eq_of_lt]
  have : u % (g+1) < g+1 := Nat.mod_lt u (Nat.succ_pos g)
  omega

theorem stripeLt {i j : Nat} (g : Nat) (h : i < j) : stripe g i < stripe g j := by
  have x := Nat.mul_le_mul_left (g+3) h
  rw [Nat.mul_succ] at x
  have y : i % (g+1) < g+1 := Nat.mod_lt i (Nat.succ_pos g)
  unfold stripe
  omega

def alias (g : Nat) : I → Nat → Nat
  | .wire 0 _ _, u+1 => stripe g u + 1
  | .wire (_+1) _ _, u+3 => stripe g u + 3
  | _, i => i

theorem aliasLt (g : Nat) (op : I) {i j : Nat} (h : i < j) :
    alias g op i < alias g op j := by
  cases op with
  | wire n z r =>
    cases n with
    | zero =>
      match i, j with
      | 0, 0 | _+1, 0 => omega
      | 0, _+1 => exact Nat.zero_lt_succ _
      | i+1, j+1 => exact Nat.succ_lt_succ (stripeLt g (Nat.lt_of_succ_lt_succ h))
    | succ n =>
      match i, j with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => exact h
      | 0, _+3 | 1, _+3 | 2, _+3 => simp only [alias] <;> omega
      | _+3, 0 | _+3, 1 | _+3, 2 => omega
      | i+3, j+3 => exact Nat.add_lt_add_right (stripeLt g (by omega : i < j)) 3
  | _ => exact h

theorem aliasStep (g d : Nat) (x k op a) :
    step (clock g d) x k a op = step (clock (g+2) d) x k (alias g op a) op := by
  cases op with
  | wire h z r =>
    cases h with
    | zero =>
      cases a with
      | zero => rfl
      | succ a => simp [alias,step,clock,stripeMod]
    | succ h =>
      match a with
      | 0 | 1 | 2 => rfl
      | a+3 => simp [alias,step,clock,stripeMod]
  | loop n => cases n <;> rfl
  | _ => rfl

def raise (g d : Nat) : State Nat Nat → Word → Word
  | .run x (op::k), i::w =>
    alias g op i :: raise g d (step (clock g d) x k i op) w
  | _, w => w

theorem raiseNil (g d : Nat) (s : State Nat Nat) : raise g d s [] = [] := by
  cases s with
  | blocked => rfl
  | run x k => cases k <;> rfl

theorem legalRaised (g d : Nat) (s : State Nat Nat) (w : Word) :
    Code.legal (g+2) d s (raise g d s w) = Code.legal g d s w := by
  induction w generalizing s with
  | nil => rw [raiseNil]; simp [Code.legal]
  | cons a w ih =>
    cases s with
    | blocked => rfl
    | run x k =>
      cases k with
      | nil => rfl
      | cons op k =>
        rw [raise,Code.legal,Code.legal,←aliasStep]
        exact ih _

theorem orderedRaised (g d : Nat) (s : State Nat Nat) (w z : Word) (h : before w z = true) :
    before (raise g d s w) (raise g d s z) = true := by
  induction w generalizing s z with
  | nil => simp [before] at h
  | cons a w ih =>
    cases s with
    | blocked => cases z <;> exact h
    | run x k =>
      cases k with
      | nil => cases z <;> exact h
      | cons op k =>
        cases z with
        | nil => rw [raiseNil,raise]; rfl
        | cons b z =>
          simp only [raise]
          simp [before] at h
          rcases h with h|⟨e,h⟩
          · simp [before,aliasLt g op h]
          · subst b
            simpa [before] using ih (step (clock g d) x k a op) z h

def promote (g : Nat) : Word → Word
  | [] => []
  | d::w => d :: raise g d start w

theorem validPromote (g : Nat) (w : Word) :
    valid (board (g+2)) (promote g w) = valid (board g) w := by
  cases w with
  | nil => rfl
  | cons d w =>
    have eq (k : Nat) (z : Word) : valid (cap k d true) z = Code.legal k d start z :=
      (Code.legalExact k d start (accessible (clockStops k d)) z).symm
    rw [promote,board,board,valid,valid,eq,eq,legalRaised]

theorem beforePromote (g : Nat) (u v : Word) (h : before u v = true) :
    before (promote g u) (promote g v) = true := by
  cases u with
  | nil => simp [before] at h
  | cons i u =>
    cases v with
    | nil => rfl
    | cons j v =>
      simp [before] at h
      rcases h with h|⟨e,h⟩
      · simp [promote,before,h]
      · subst j
        simpa [promote,before] using orderedRaised g i start u v h

#print axioms validPromote
#print axioms beforePromote

end Aperture.Graded.Wide
