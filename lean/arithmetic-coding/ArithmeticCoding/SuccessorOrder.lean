import ArithmeticCoding.PrimitiveOps

/-! The maximal-point extension of a binary numerical relation.
Code 0 represents the new greatest point, and each previous code n
is represented by n+1. Shared by object-theory adapters. -/
namespace Aperture.Code
open Aperture.Bridge

def adjoinTop (p : PR 2) : PR 2 :=
  chooseZero (.proj 0) .zero
    (chooseZero (.proj 1) (inc .zero) (two p (one pred (.proj 0)) (one pred (.proj 1))))

theorem adjoinTopExact (p : PR 2) (y x : Nat) :
    test (adjoinTop p) y x = if y=0 then 0 else if x=0 then 1 else
      test p (y-1) (x-1) := by
  unfold adjoinTop test
  simp only [runChoose,runInc,runTwo,runOne,runPred]
  rfl

#print axioms adjoinTopExact
end Aperture.Code
