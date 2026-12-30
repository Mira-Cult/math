import GradedClocks.Internal.AperturePR
import GentzenQuietSourceFuel

namespace Aperture.Pure.Oracle.EagerPairIngress.CostQuotePR
open Aperture.Bridge
open Aperture.Code

def const {n : Nat} : Nat → PR n
  | 0 => .zero
  | k+1 => inc (const k)

theorem constEval {n : Nat} (a : Nat) (xs : Fin n → Nat) :
    (const a).eval xs = a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [const,runInc,ih]

def times : PR 2 := .recN .zero (add (.proj 0) (.proj 2))
theorem timesEval (a b : Nat) : test times a b = a*b := by
  induction a with
  | zero => exact (Nat.zero_mul b).symm
  | succ a ih =>
    change (add (.proj 0) (.proj 2) : PR 3).eval (cons (test times a b)
      (cons a (cons b Fin.elim0))) = (a+1)*b
    rw [runAdd]
    change test times a b + b = (a+1)*b
    rw [ih,Nat.succ_mul]

def mult {n : Nat} (a b : PR n) : PR n := two times a b
theorem multEval {n : Nat} (a b : PR n) (xs : Fin n → Nat) :
    (mult a b).eval xs = a.eval xs*b.eval xs := by
  rw [mult,runTwo,timesEval]

def loopCode (f : PR 1) : PR 2 := .recN (.proj 0) (one f (.proj 0))
theorem loopEval (f : PR 1) (a b : Nat) :
    test (loopCode f) a b = iterateNat (unary f) a b := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change (one f (.proj 0) : PR 3).eval (cons (test (loopCode f) a b)
      (cons a (cons b Fin.elim0))) = unary f (iterateNat (unary f) a b)
    rw [runOne]
    exact congrArg (unary f) ih

def expandCode : PR 1 := mult (mult (const 2) (.proj 0)) (.proj 0)
theorem expandEval (x : Nat) : unary expandCode x = expandOne x := by
  simp only [unary,expandCode,multEval,constEval,PR.eval,cons,Fin.cases_zero]
  rfl
def growthCode : PR 1 := two (loopCode expandCode) (.proj 0) (.proj 0)
theorem growthEval (x : Nat) : unary growthCode x = growth x := by
  unfold unary growthCode growth
  rw [runTwo,loopEval]
  change iterateNat (unary expandCode) x x = iterateNat expandOne x x
  rw [show unary expandCode = expandOne from funext expandEval]

def boundCode : PR 2 := loopCode growthCode
theorem boundEval (d n : Nat) : test boundCode d n = sourceCeiling d n := by
  rw [boundCode,loopEval,sourceCeiling,show unary growthCode = growth from funext growthEval]

def pow32 : PR 1 := .recN (const 1) (mult (.proj 0) (const 32))
theorem powerEval (n : Nat) : unary pow32 n = 32^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (mult (.proj 0) (const 32) : PR 2).eval (cons (unary pow32 n)
        (cons n Fin.elim0)) = 32^(n+1)
    rw [multEval,constEval]
    change unary pow32 n * 32 = 32^(n+1)
    rw [ih,Nat.pow_succ]

def sizeQuote : PR 2 :=
  two boundCode (add (mult (const 4) (.proj 0)) (const 8))
    (mult (const 4) (one pow32 (.proj 1)))

theorem sizeQuoteEval (μ L : Nat) :
    test sizeQuote μ L = sourceCeiling (4*μ+8) (4*32^L) := by
  unfold test sizeQuote
  rw [runTwo,boundEval,runAdd,multEval,multEval,runOne,powerEval]
  simp only [constEval, PR.eval,cons,Fin.cases_zero]
  rfl

#print axioms sizeQuoteEval
end Aperture.Pure.Oracle.EagerPairIngress.CostQuotePR
