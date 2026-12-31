import OrdinalAnalysisMathlib.LimitPosition
import ArithmeticCoding.Numeric

/-! Literal two-input primitive-recursive code for the numerical pivot
order. The bounded machine test is a supplied unary-stage PR verifier;
no unbounded evaluator enters the comparator. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.LimitPosition
open Aperture Bridge Code Batch
variable {k : Nat}

def half : PR 1 := .recN .zero
  (eqIf (two remainder (.proj 1) (constant 2)) (constant 1)
    (inc (.proj 0)) (.proj 0))

theorem runHalf (n : Nat) : unary half n = n / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (eqIf (two remainder (.proj 1) (constant 2)) (constant 1)
      (inc (.proj 0)) (.proj 0) : PR 2).eval
        (cons (unary half n) (cons n Fin.elim0)) = _
    rw [runEq,runTwo,runRem,runConstant,runConstant,runInc]
    change (if n % 2 = 1 then unary half n + 1 else unary half n) = _
    rw [ih]
    split <;> omega

def haltTest (h : PR 2) : Halt := fun e n => decide (test h e n ≠ 0)

def tagCode (h : PR 2) (e n : PR k) : PR k :=
  eqIf n .zero .zero <| eqIf n (constant 1) (constant 1) <|
    eqIf (two remainder n (constant 2)) (constant 1)
      (chooseZero (two h e (one half n)) .zero (constant 2)) (constant 3)

theorem runTagCode (h : PR 2) (e n : PR k) (xs : Fin k → Nat) :
    (tagCode h e n).eval xs = tag (haltTest h) (e.eval xs) (n.eval xs) := by
  simp only [tagCode,runEq,runTwo,runConstant,runRem,runChoose,runOne,runHalf,PR.eval]
  unfold tag haltTest
  split <;> simp_all

def rowCode (h : PR 2) (e n : PR k) : PR k :=
  let tag := tagCode h e n
  eqIf tag (constant 3)
    (add (one first (one half (sub n (constant 2)))) (constant 3)) tag

def colCode (h : PR 2) (e n : PR k) : PR k :=
  eqIf (tagCode h e n) (constant 3)
    (one second (one half (sub n (constant 2)))) n

theorem runRowCode (h : PR 2) (e n : PR k) (xs : Fin k → Nat) :
    (rowCode h e n).eval xs = (rowcol (haltTest h) (e.eval xs) (n.eval xs)).1 := by
  simp only [rowCode,runEq,runTagCode,runConstant,runAdd,runOne,runFirst,runHalf,runSub,rowcol]
  split <;> simp_all

theorem runColCode (h : PR 2) (e n : PR k) (xs : Fin k → Nat) :
    (colCode h e n).eval xs = (rowcol (haltTest h) (e.eval xs) (n.eval xs)).2 := by
  simp only [colCode,runEq,runTagCode,runConstant,runOne,runSecond,runHalf,runSub,rowcol]
  split <;> simp_all

def comparator (h : PR 2) : PR 2 :=
  let e := one first (.proj 0 : PR 2)
  let f := one first (.proj 1 : PR 2)
  let n := one second (.proj 0 : PR 2)
  let m := one second (.proj 1 : PR 2)
  ltIf e f (constant 1) <| eqIf e f
    (ltIf (rowCode h e n) (rowCode h f m) (constant 1) <|
      eqIf (rowCode h e n) (rowCode h f m)
        (ltIf (colCode h e n) (colCode h f m) (constant 1) .zero) .zero) .zero

instance decideBefore (H : Halt) (a b : Nat) : Decidable (before H a b) := by
  unfold before lex
  infer_instance

theorem comparatorYes (h : PR 2) (a b : Nat) :
    test (comparator h) a b = 1 ↔ before (haltTest h) a b := by
  simp only [comparator,test,runLt,runEq,runConstant,runRowCode,runColCode,
    runOne,runFirst,runSecond,PR.eval,cons,Fin.cases_zero]
  rw [show Fin.cases a (cons b Fin.elim0) (1 : Fin 2) = b from rfl]
  unfold before key lex
  cases ea : decode a with
  | mk i n =>
    cases eb : decode b with
    | mk j m =>
      simp only
      repeat' first | split <;> simp_all | omega

theorem comparatorBit (h : PR 2) (a b : Nat) :
    test (comparator h) a b = 0 ∨ test (comparator h) a b = 1 := by
  simp only [comparator,test,runLt,runEq,runConstant,runRowCode,runColCode,
    runOne,runFirst,runSecond,PR.eval,cons,Fin.cases_zero]
  repeat' first | exact Or.inl rfl | exact Or.inr rfl | split

theorem comparatorExact (h : PR 2) (a b : Nat) :
    test (comparator h) a b = if before (haltTest h) a b then 1 else 0 := by
  by_cases lt : before (haltTest h) a b
  · rw [ite_eq_left lt]
    exact (comparatorYes h a b).mpr lt
  · rw [ite_eq_right lt]
    rcases comparatorBit h a b with z|one
    · exact z
    · exact False.elim (lt ((comparatorYes h a b).mp one))

#print axioms runHalf
#print axioms comparatorExact
end OrdinalProperties.LimitPosition
