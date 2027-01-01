import ParameterFreeReaders.VeblenWitness.TypedSource
import ArithmeticCoding.PrimitiveOps

namespace ParameterFreeReaders.VeblenWitness
open Aperture.Bridge Aperture.Code Aperture.Batch

/-- Literal PR AST of the fixed recurring numerical dispatcher. -/
def recurringPR : PR 2 := one first (.proj 0)
def recurringOp : Op := fun _ x y => test recurringPR x y

theorem recurringExact (c i y : Nat) :
    recurringOp c i y = (decode i).1 := by
  unfold recurringOp recurringPR test
  rw [runOne,runFirst]
  rfl

theorem recurringUnbounded (j bound : Nat) :
    ∃ i > bound, recurringOp 0 i 0 = j := by
  refine ⟨encode j (bound+1), ?_, ?_⟩
  · unfold encode
    omega
  · rw [recurringExact,decoded]

theorem gammaActualAccessible : Acc (Step recurringOp)
    (.eval gammaProgram.term [] .done) := gammaAccessible recurringOp

theorem gammaSuccActualAccessible : Acc (Step recurringOp)
    (.eval gammaSuccProgram.term [] .done) := gammaSuccAccessible recurringOp

#print axioms recurringExact
#print axioms recurringUnbounded
#print axioms gammaActualAccessible
#print axioms gammaSuccActualAccessible
end ParameterFreeReaders.VeblenWitness
