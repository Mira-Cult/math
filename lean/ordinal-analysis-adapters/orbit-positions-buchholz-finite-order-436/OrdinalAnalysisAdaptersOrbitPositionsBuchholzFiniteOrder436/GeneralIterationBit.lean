import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralIterationDefs
import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralIndexEval
set_option autoImplicit false
namespace ClassicalBuchholz.GeneralNumeric
open Aperture.Bridge Aperture.Code

theorem iterateRawBit (n a b : Nat) :
    test (iteratePrograms n).raw a b=0 ∨ test (iteratePrograms n).raw a b=1 := by
  cases n with
  | zero =>
    change test omegaRawCmp a b=0 ∨ test omegaRawCmp a b=1
    rw [omegaRawCmpEval]
    repeat' first | split | decide
  | succ n =>
    change test (collapsedRawCmp (iteratePrograms n).prepend.padded) a b=0 ∨
      test (collapsedRawCmp (iteratePrograms n).prepend.padded) a b=1
    rw [collapsedRawCmpEval]
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr rfl
      · rw [comparePRExact]
        split <;> simp
#print axioms iterateRawBit
end ClassicalBuchholz.GeneralNumeric
