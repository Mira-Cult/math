import ArithmeticCoding.Numeric
set_option autoImplicit false
namespace Aperture.Code
open Bridge

/-- Ordinary multiplication, by recursion on the first argument. -/
def productProgram : PR 2 := .recN .zero (add (.proj 0) (.proj 2))

theorem productProgramExact (a b : Nat) : test productProgram a b=a*b := by
  induction a with
  | zero=>exact (Nat.zero_mul b).symm
  | succ a ih =>
    change (add (.proj (0:Fin 3)) (.proj 2)).eval (cons (test productProgram a b) (cons a (cons b Fin.elim0)))=_
    rw [runAdd]
    change test productProgram a b+b=_
    rw [ih,Nat.succ_mul]

/-- Exponentiation takes the exponent first and the base second, so
the recursion has the fixed base as its one parameter. -/
def powerProgram : PR 2 := .recN (constant 1)
  (two productProgram (.proj 0) (.proj 2))

theorem powerProgramExact (n x : Nat) : test powerProgram n x=x^n := by
  induction n with
  | zero=>rfl
  | succ n ih =>
    change (two productProgram (.proj (0:Fin 3)) (.proj 2)).eval
      (cons (test powerProgram n x) (cons n (cons x Fin.elim0)))=_
    rw [runTwo,productProgramExact]
    change test powerProgram n x*x=_
    rw [ih,Nat.pow_succ]

/-- The quotient counts positive multiples of the divisor crossed so far.
For divisor zero, the existing remainder program returns its dividend,
and the count never advances. This agrees with Lean's Nat division. -/
def quotientProgram : PR 2 := .recN .zero
  (eqIf (two remainder (inc (.proj 1)) (.proj 2)) .zero (inc (.proj 0)) (.proj 0))

theorem quotientProgramExact (a b : Nat) : test quotientProgram a b=a/b := by
  induction a with
  | zero=>exact (Nat.zero_div _).symm
  | succ a ih =>
    change (eqIf (two remainder (inc (.proj (1:Fin 3))) (.proj 2)) .zero
      (inc (.proj 0)) (.proj 0)).eval
      (cons (test quotientProgram a b) (cons a (cons b Fin.elim0)))=_
    rw [runEq,runTwo,runRem,runInc,runInc]
    change (if (a+1)%b=0 then test quotientProgram a b+1 else test quotientProgram a b)=_
    rw [ih,Nat.succ_div]
    by_cases h : (a+1)%b=0
    · have hd : b ∣ a+1 := Nat.dvd_iff_mod_eq_zero.mpr h
      simp [h,hd]
    · have hd : ¬b ∣ a+1 := fun hd=>h (Nat.dvd_iff_mod_eq_zero.mp hd)
      simp [h,hd]
#print axioms productProgramExact
#print axioms powerProgramExact
#print axioms quotientProgramExact
end Aperture.Code
