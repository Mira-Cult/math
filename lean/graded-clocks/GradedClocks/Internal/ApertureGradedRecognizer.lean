import GradedClocks.Internal.ApertureGradedTransition
import GradedClocks.Internal.ApertureOrder

namespace Aperture.Graded.Code
open Aperture.Bridge
open Aperture.Batch hiding bit
open Aperture.KB hiding legal legalExact
open Aperture.Code hiding base flags link liftCode liftExact gapCode gapExact testFlag lookup
  liftedLookup lookupExact getCode getExact Transition legalLoop legalCode legalCodeExact

open Aperture.Descent Aperture.Tree

/-! No selector here: each program compares the full histories of
one graded aperture, invalid codes first in their numerical order. -/

def legal (g d : Nat) : State Nat Nat → Word → Bool
  | _, [] => true
  | .blocked, _::_ | .run _ [], _::_ => false
  | .run x (op::k), a::w => legal g d (step (clock g d) x k a op) w

theorem legalExact (g d : Nat) (s : State Nat Nat) (acc : Acc (Edge (clock g d)) s) (w : Word) :
    legal g d s w = valid (branch (fun _ => true) s acc) w := by
  induction w generalizing s with
  | nil => simp [legal,valid]
  | cons a w ih =>
    cases s with
    | blocked => cases acc; rfl
    | run x k =>
      cases k with
      | nil => cases acc; rfl
      | cons op k =>
        rw [unfoldBranch]
        exact ih _ _

variable {g d : Nat} (T : Transition g d)

theorem legalLoop (i w : Nat) (h : w ≤ i) (s : State Nat Nat) :
    unary liveTest (loop (unary (advance T.code)) i (encode w (T.state s + 1))) =
      if legal g d s (unpack w) then 1 else 0 := by
  induction i generalizing w s with
  | zero =>
    have : w = 0 := by omega
    simp [this,loop,livePair,unpack,legal]
  | succ i ih =>
    cases w with
    | zero =>
      have e : unary (advance T.code) (encode 0 (T.state s + 1)) =
          encode 0 (T.state s + 1) := by simp [runAdvance]
      rw [frozen e]
      simp [livePair,unpack,legal]
    | succ w =>
      rw [loopStep,runAdvance,unpack]
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      cases s with
      | blocked => rw [T.blocked,failed]; rfl
      | run x k =>
        cases k with
        | nil => rw [T.done,failed]; rfl
        | cons op k =>
          rw [T.move,legal]
          exact ih _ (by have := small w; omega) _

def initial : Nat := state Graded.start

def legalCode (g d : Nat) : PR 1 :=
  one liveTest (two (iterate (advance (transitionCode g d))) (.proj 0)
    (pair (.proj 0) (constant (initial + 1))))

theorem legalCodeExact (g d w : Nat) :
    unary (legalCode g d) w = if legal g d Graded.start (unpack w) then 1 else 0 := by
  unfold unary legalCode
  rw [runOne,runTwo,runPair,runConstant,runIterate]
  have h := legalLoop (transition g d) w w (Nat.le_refl _) Graded.start
  simp only [transition] at h
  exact h

def program (g d : Nat) : PR 2 :=
  let y : PR 2 := .proj 0
  let x : PR 2 := .proj 1
  let a := one (legalCode g d)
  chooseZero (a y) (chooseZero (a x) (ltIf y x (inc .zero) .zero) (inc .zero))
    (chooseZero (a x) .zero compareWords)

noncomputable def historyOrder (g d : Nat) := order (Graded.cap g d true)

theorem decides (g d y x : Nat) : test (program g d) y x =
    if (historyOrder g d).lt y x then 1 else 0 := by
  unfold test program
  simp only [runChoose,runOne,legalCodeExact,runLt,runInc]
  change (if (if legal g d Graded.start (unpack y) then 1 else 0 : Nat) = 0 then
    (if (if legal g d Graded.start (unpack x) then 1 else 0 : Nat) = 0 then
      (if y < x then 1 else 0) else 1) else
    (if (if legal g d Graded.start (unpack x) then 1 else 0 : Nat) = 0 then 0
      else test compareWords y x)) =
    if earlier (Graded.cap g d true) y x then 1 else 0
  rw [compareExact]
  have e (w : Word) : legal g d Graded.start w = valid (Graded.cap g d true) w :=
    legalExact g d Graded.start (Graded.accessible (clockStops g d)) w
  rw [e, e]
  cases hy : valid (Graded.cap g d true) (unpack y) <;>
    cases hx : valid (Graded.cap g d true) (unpack x) <;> simp [earlier,hx,hy]

theorem historyStrict (g d : Nat) :
    Graded.cap g d true ≼ descent (historyOrder g d) ∧ Earlier (Graded.cap g d true) (descent (historyOrder g d)) := by
  have sub := compareRanks (historyOrder g d) (labelBound (labels (Graded.cap g d true)))
    (checkCovers (historyOrder g d) (label []))
  exact ⟨Tree.trans sub (child _ _),fun rev =>
    strict (check (historyOrder g d)) (label []) (Tree.trans rev sub)⟩

#print axioms transition
#print axioms legalCodeExact
#print axioms decides
#print axioms historyStrict
end Aperture.Graded.Code
