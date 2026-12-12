import ApertureCompare

namespace Aperture.Code
open Bridge Batch KB

def constant {n : Nat} : Nat → PR n
  | 0 => .zero
  | k+1 => inc (constant k)

theorem runConstant {n} (k : Nat) (xs : Fin n → Nat) :
    (constant k).eval xs = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [constant,runInc,ih]

-- One transition operates on a state and a digit. Its result is zero
-- exactly when the source had no outgoing edge. Even a transition TO
-- blocked is an edge, with a positive code for the resulting state.
structure Transition (d : Nat) where
  state : State Nat Nat → Nat
  code : PR 2
  blocked : ∀ a, test code (state .blocked) a = 0
  done : ∀ x a, test code (state (.run x [])) a = 0
  move : ∀ x k op a, test code (state (.run x (op::k))) a =
    state (step (clock d) x k a op) + 1

-- Pair the unconsumed word with zero for failure or a successor state code.
def advance (f : PR 2) : PR 1 :=
  let input : PR 1 := .proj 0
  let word := one first input
  let live := one second input
  chooseZero word input (chooseZero live input
    (pair (tl word) (two f (one pred live) (hd word))))

theorem runAdvance (f : PR 2) (w s : Nat) :
    unary (advance f) (encode w s) =
      if w = 0 then encode w s else if s = 0 then encode w s else
      encode (decode (w-1)).2 (test f (s-1) (decode (w-1)).1) := by
  unfold unary
  simp only [advance,runChoose,runOne,runFirst,runSecond,runPair,runTl,runHd,runTwo,runPred]
  simp [PR.eval,cons,decoded]

def liveTest : PR 1 := chooseZero (one second (.proj 0)) .zero (inc .zero)

theorem livePair (w s : Nat) : unary liveTest (encode w s) = if s = 0 then 0 else 1 := by
  unfold unary
  simp only [liveTest,runChoose,runOne,runSecond,runInc]
  simp [PR.eval,cons,decoded]

theorem failed (f : PR 2) (w i : Nat) :
    unary liveTest (loop (unary (advance f)) i (encode w 0)) = 0 := by
  have h : unary (advance f) (encode w 0) = encode w 0 := by simp [runAdvance]
  rw [frozen h,livePair,ite_eq_left rfl]

variable {d : Nat} (T : Transition d)

theorem legalLoop (i w : Nat) (h : w ≤ i) (s : State Nat Nat) :
    unary liveTest (loop (unary (advance T.code)) i (encode w (T.state s + 1))) =
      if legal d s (unpack w) then 1 else 0 := by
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

def legalCode : PR 1 :=
  one liveTest (two (iterate (advance T.code)) (.proj 0)
    (pair (.proj 0) (constant (T.state start + 1))))

theorem legalCodeExact (w : Nat) :
    unary (legalCode T) w = if legal d start (unpack w) then 1 else 0 := by
  unfold unary legalCode
  rw [runOne,runTwo,runPair,runConstant,runIterate]
  exact legalLoop T w w (Nat.le_refl _) _

abbrev Family := ∀ d, Transition d
variable (F : Family)

def acceptCode : Nat → PR 1
  | 0 => legalCode (F 0)
  | d+1 =>
    let w : PR 1 := .proj 0
    chooseZero w (inc .zero) (chooseZero (hd w)
      (one (acceptCode d) (tl w)) (one (legalCode (F (d+1))) (tl w)))

theorem acceptCodeExact (d w : Nat) :
    unary (acceptCode F d) w = if accept d (unpack w) then 1 else 0 := by
  induction d generalizing w with
  | zero => exact legalCodeExact _ _
  | succ d ih =>
    unfold unary
    rw [acceptCode]
    simp only [runChoose,runInc,runHd,runOne,runTl,ih,legalCodeExact]
    cases w with
    | zero => rw [unpack]; rfl
    | succ w =>
      rw [unpack,accept]
      change (if w+1 = 0 then 1 else if (decode w).1 = 0 then _ else _) = _
      by_cases e : (decode w).1 = 0 <;> simp [PR.eval,cons,e] <;> rfl

def checkerCode (d : Nat) : PR 2 :=
  let y : PR 2 := .proj 0
  let x : PR 2 := .proj 1
  let a := one (acceptCode F d)
  chooseZero (a y) (chooseZero (a x) (ltIf y x (inc .zero) .zero) (inc .zero))
    (chooseZero (a x) .zero compareWords)

theorem checkerCodeExact (d y x : Nat) :
    test (checkerCode F d) y x = checker d y x := by
  unfold test checkerCode
  simp only [runChoose,runOne,acceptCodeExact,runLt,runInc]
  change (if (if accept d (unpack y) then 1 else 0 : Nat) = 0 then
    (if (if accept d (unpack x) then 1 else 0 : Nat) = 0 then
      (if y < x then 1 else 0) else 1) else
    (if (if accept d (unpack x) then 1 else 0 : Nat) = 0 then 0 else test compareWords y x)) = _
  rw [compareExact]
  cases hy : accept d (unpack y) <;> cases hx : accept d (unpack x) <;>
    simp [checker,hx,hy]

#print axioms checkerCodeExact
end Aperture.Code
