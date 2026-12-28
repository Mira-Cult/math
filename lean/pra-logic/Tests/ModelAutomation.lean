import PRALogic.ModelAutomation

namespace PRALogic.ModelAutomation.Tests
open Aperture.Bridge Aperture.Code Aperture.PRA
variable {M : Type} [Ops M] [Model M] {k : Nat}

-- Original PRALogic.ModelArithmetic.oneE: 6 proof lines -> 2.
theorem oneReplacement (f : PR 1) (x : PR k) (v : Fin k → M) :
    eval (one f x) v = at1 f (eval x v) := by
  simpa only [Expr.compileUn, Expr.compile, Expr.valueUn, Expr.value] using
    Expr.compileExact (Expr.un f (.raw x)) v

-- Original twoE: 6 proof lines -> 2; exact code, not value-only re-encoding.
theorem twoReplacement (f : PR 2) (x y : PR k) (v : Fin k → M) :
    eval (two f x y) v = at2 f (eval x v) (eval y v) := by
  simpa only [Expr.compileBin, Expr.compile, Expr.valueBin, Expr.value] using
    Expr.compileExact (Expr.bin f (.raw x) (.raw y)) v

-- Original chooseE: 7 proof lines -> 2.
theorem chooseReplacement (x y z : PR k) (v : Fin k → M) :
    eval (chooseZero x y z) v = cond (eval x v) (eval y v) (eval z v) := by
  simpa only [Expr.compileChoose, Expr.compile, Expr.valueChoose, Expr.value] using
    Expr.compileExact (Expr.choose (.raw x) (.raw y) (.raw z)) v

-- Original numeric constant readback: actual fixed literal and arbitrary model.
theorem constReplacement (n : Nat) (v : Fin k → M) : eval (constant n) v = lit n := by
  simpa only [Expr.compileNumeral, Expr.valueNumeral] using Expr.compileExact (Expr.numeral n) v

-- A single high-level primitive recursion generates both exact model clauses.
def plusRecipe : Recurrence 1 := ⟨.var 0, Expr.inc (.var 0)⟩
theorem plusRecipe_exact : plusRecipe.program = plus := rfl

theorem addZeroReplacement (a : M) : a ⊕ₚ Z = a := by
  exact Recurrence.zero (M := M) plusRecipe (push a Fin.elim0)

theorem addSuccReplacement (a b : M) : a ⊕ₚ S b = S (a ⊕ₚ b) := by
  simpa only [plusRecipe, Recurrence.read, Expr.valueInc, Expr.value, plusM, at2, Recurrence.program, Expr.compileInc, Expr.compile, push, Fin.cases_zero, plus] using
    (Recurrence.succ (M := M) plusRecipe b (push a Fin.elim0))

-- Genuine mathematical induction goal: from one matrix description, exactly
-- base and successor proof obligations. QF syntactic premise generated.
def leftZeroMatrix : Matrix 1 := .eq (Expr.bin plus (.var 0) (Expr.numeral 0)) (.var 0)

theorem addLeftZeroReplacement (a : M) : Z ⊕ₚ a = a := by
  model_induction leftZeroMatrix, Fin.elim0, a
  · exact addZ _
  · intro x ih
    rw [addS, ih]

#print axioms Expr.compileExact
#print axioms Expr.substCompile
#print axioms Expr.valueTerm
#print axioms Recurrence.zero
#print axioms Recurrence.succ
#print axioms Matrix.inductionOn
#print axioms RecordCodec.fieldAt
#print axioms RecordCodec.nodeField

#print axioms oneReplacement
#print axioms twoReplacement
#print axioms chooseReplacement
#print axioms constReplacement
#print axioms plusRecipe_exact
#print axioms addZeroReplacement
#print axioms addSuccReplacement
#print axioms addLeftZeroReplacement
end PRALogic.ModelAutomation.Tests
