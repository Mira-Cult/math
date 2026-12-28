import GradedClocks.Internal.AperturePR
import GradedClocks.Internal.ApertureHistory
namespace Aperture.Code
open Bridge Batch KB

def skip : PR 1 :=
  let s : PR 1 := .proj 0
  let y := one first s
  let x := one second s
  chooseZero y s (chooseZero x s (eqIf (hd y) (hd x) (pair (tl y) (tl x)) s))

def finalTest : PR 1 :=
  let s : PR 1 := .proj 0
  let y := one first s
  let x := one second s
  chooseZero y .zero (chooseZero x (inc .zero) (ltIf (hd y) (hd x) (inc .zero) .zero))

theorem skipPair (y x : Nat) :
    unary skip (encode y x) =
      if y = 0 then encode y x else if x = 0 then encode y x else
      if (decode (y-1)).1 = (decode (x-1)).1 then
        encode (decode (y-1)).2 (decode (x-1)).2 else encode y x := by
  unfold unary
  simp only [skip,runChoose,runEq,runPair,runHd,runTl,runOne,runFirst,runSecond]
  simp [PR.eval,cons,decoded]

theorem finalPair (y x : Nat) :
    unary finalTest (encode y x) =
      if y = 0 then 0 else if x = 0 then 1 else
      if (decode (y-1)).1 < (decode (x-1)).1 then 1 else 0 := by
  unfold unary
  simp only [finalTest,runChoose,runLt,runHd,runOne,runFirst,runSecond,runInc]
  simp [PR.eval,cons,decoded]

-- Stripping a common head strictly decreases the first word's code.
-- On disagreement or exhaustion the encoded pair is stationary.
theorem compareLoop (i y x : Nat) (h : y ≤ i) :
    unary finalTest (loop (unary skip) i (encode y x)) =
      if before (unpack y) (unpack x) then 1 else 0 := by
  induction i generalizing y x with
  | zero =>
    have : y = 0 := by omega
    simp [this,loop,finalPair,unpack,before]
  | succ i ih =>
    cases y with
    | zero =>
      have e : unary skip (encode 0 x) = encode 0 x := by simp [skipPair]
      rw [frozen e]
      simp [finalPair,unpack,before]
    | succ y =>
      cases x with
      | zero =>
        have e : unary skip (encode (y+1) 0) = encode (y+1) 0 := by simp [skipPair]
        rw [frozen e]
        simp [finalPair,unpack,before]
      | succ x =>
        by_cases eq : (decode y).1 = (decode x).1
        · rw [loopStep,skipPair]
          simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,eq,ite_true]
          rw [ih _ _ (by have := small y; omega)]
          simp [unpack,before,eq]
        · have e : unary skip (encode (y+1) (x+1)) = encode (y+1) (x+1) := by simp [skipPair,eq]
          rw [frozen e]
          simp [finalPair,unpack,before,beq_eq_false_iff_ne.mpr eq]

def compareWords : PR 2 :=
  one finalTest (two (iterate skip) (.proj 0) (pair (.proj 0) (.proj 1)))

theorem compareExact (y x : Nat) :
    test compareWords y x = if before (unpack y) (unpack x) then 1 else 0 := by
  unfold test compareWords
  rw [runOne,runTwo,runPair,runIterate]
  exact compareLoop y y x (Nat.le_refl _)

#print axioms compareExact
end Aperture.Code
