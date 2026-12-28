import ArithmeticCoding.Primitive
import ArithmeticCoding.Pairing

/-! Closed primitive-recursive programs for arithmetic and pairing. These are terms of the same PR language used in the WO formula. -/
namespace Aperture.Code
open Bridge Batch
variable {n : Nat}

def one (f : PR 1) (x : PR n) : PR n := .comp f (fun _ => x)
def two (f : PR 2) (x y : PR n) : PR n := .comp f (Fin.cases x (fun _ => y))
def inc (x : PR n) := one .succ x

def unary (f : PR 1) (x : Nat) := f.eval (cons x Fin.elim0)

theorem runOne (f : PR 1) (x : PR n) (xs) :
    (one f x).eval xs = unary f (x.eval xs) := by
  unfold one unary
  rw [PR.eval]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

theorem runTwo (f : PR 2) (x y : PR n) (xs) :
    (two f x y).eval xs = test f (x.eval xs) (y.eval xs) := by
  unfold two test
  rw [PR.eval]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    rfl

theorem runInc (x : PR n) (xs) : (inc x).eval xs = x.eval xs + 1 := rfl

def pred : PR 1 := .recN .zero (.proj 1)
def plus : PR 2 := .recN (.proj 0) (inc (.proj 0))
def minus : PR 2 := .recN (.proj 0) (one pred (.proj 0))
def chooseZero (x y z : PR n) : PR n :=
  .comp (.recN (.proj (0 : Fin 2)) (.proj 3)) (Fin.cases x (Fin.cases y (fun _ => z)))

theorem runPred (i : Nat) : unary pred i = i-1 := by cases i <;> rfl

theorem runPlus (i j : Nat) : test plus i j = j+i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Nat.succ ih

theorem runMinus (i j : Nat) : test minus i j = j-i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change unary pred (test minus i j) = _
    rw [runPred,ih,Nat.sub_sub]

theorem runChoose (x y z : PR n) (xs) :
    (chooseZero x y z).eval xs = if x.eval xs = 0 then y.eval xs else z.eval xs := by
  unfold chooseZero
  rw [PR.eval,PR.eval]
  simp only [Fin.cases_zero]
  cases x.eval xs <;> rfl

def add (x y : PR n) := two plus y x
def sub (x y : PR n) := two minus y x
def eqIf (x y u v : PR n) := chooseZero (add (sub x y) (sub y x)) u v
def ltIf (x y u v : PR n) := chooseZero (sub y x) v u

theorem runAdd (x y : PR n) (xs) : (add x y).eval xs = x.eval xs + y.eval xs := by
  rw [add,runTwo,runPlus]

theorem runSub (x y : PR n) (xs) : (sub x y).eval xs = x.eval xs - y.eval xs := by
  rw [sub,runTwo,runMinus]

theorem runEq (x y u v : PR n) (xs) :
    (eqIf x y u v).eval xs = if x.eval xs = y.eval xs then u.eval xs else v.eval xs := by
  rw [eqIf,runChoose,runAdd,runSub,runSub]
  split <;> split <;> omega

theorem runLt (x y u v : PR n) (xs) :
    (ltIf x y u v).eval xs = if x.eval xs < y.eval xs then u.eval xs else v.eval xs := by
  rw [ltIf,runChoose,runSub]
  split <;> split <;> omega

def triangle : PR 1 := .recN .zero (inc (add (.proj 0) (.proj 1)))
theorem runTriangle (i : Nat) : unary triangle i = tri i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (inc (add (.proj 0) (.proj 1)) : PR 2).eval
      (cons (unary triangle i) (cons i Fin.elim0)) = _
    rw [runInc,runAdd,tri,← ih]
    rfl

def pair (x y : PR n) := add (one triangle (add x y)) y
theorem runPair (x y : PR n) (xs) :
    (pair x y).eval xs = encode (x.eval xs) (y.eval xs) := by
  rw [pair,runAdd,runOne,runAdd,runTriangle,encode]

-- Along a diagonal, the second projection increases until its next
-- triangular number equals the new code. Then the diagonal restarts.
def second : PR 1 := .recN .zero
  (eqIf (one triangle (inc (.proj 0))) (inc (.proj 1)) .zero (inc (.proj 0)))

theorem triMono (a b : Nat) (h : a ≤ b) : tri a ≤ tri b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [tri]; omega

theorem runSecond (i : Nat) : unary second i = (decode i).2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (eqIf (one triangle (inc (.proj 0))) (inc (.proj 1)) .zero
      (inc (.proj 0)) : PR 2).eval (cons (unary second i) (cons i Fin.elim0)) = _
    rw [runEq,runOne,runTriangle,runInc,runInc,ih]
    change (if tri ((decode i).2 + 1) = i+1 then 0 else (decode i).2 + 1) = _
    have e := encoded i
    rw [decode]
    cases h : decode i with
    | mk a b =>
      rw [h] at e
      cases a with
      | zero => simp [encode] at e; simp [tri,e]
      | succ a =>
        have le := triMono (b+1) (a+1+b) (by omega)
        simp only [encode] at e
        simp only
        split <;> omega

def first : PR 1 := .recN .zero
  (chooseZero (one second (inc (.proj 1))) (inc (one second (.proj 1))) (one pred (.proj 0)))

theorem runFirst (i : Nat) : unary first i = (decode i).1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (chooseZero (one second (inc (.proj 1))) (inc (one second (.proj 1)))
      (one pred (.proj 0)) : PR 2).eval (cons (unary first i) (cons i Fin.elim0)) = _
    rw [runChoose,runOne,runInc,runInc,runOne,runOne,runPred,runSecond,runSecond,ih]
    change (if (decode (i+1)).2 = 0 then (decode i).2 + 1 else (decode i).1 - 1) = _
    rw [decode]
    cases decode i with | mk a b => cases a <;> rfl

#print axioms runFirst
#print axioms runSecond
end Aperture.Code
