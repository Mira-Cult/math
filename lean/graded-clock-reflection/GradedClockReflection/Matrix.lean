import GradedClockReflection.Driver
import GradedClocks.Internal.ApertureWideLiteral

/-! The explicit primitive-recursive numerical matrix of the
controlled termination sentences. The seed and stage parameters
are allowed to range over all natural numbers. -/
namespace GradedClockReflection.Matrix
open Aperture.Bridge Aperture.Batch Aperture.Code
open Aperture.Graded
open GradedClockReflection.Driver
open Aperture.Graded.PrimitiveDescent.Encoded
noncomputable section

def fixedTest (g : Nat) : PR 2 :=
  one (Wide.legalCode g) (inc Aperture.Graded.PrimitiveDescent.Encoded.fixed)

theorem fixedTestExact (g b n : Nat) :
    test (fixedTest g) n b = unary (Wide.legalCode g) (fixedAddress b n) := by
  unfold fixedTest test fixedAddress
  rw [runOne,runInc]
  rfl

def rejectMatrix (g : Nat) : PR 2 := eqIf (fixedTest g) .zero (constant 1) .zero

theorem rejectExact (g b n : Nat) :
    test (rejectMatrix g) n b = 1 ↔ ¬passes g b n := by
  unfold rejectMatrix
  rw [test,runEq,runConstant]
  change (if test (fixedTest g) n b = 0 then 1 else 0) = 1 ↔ _
  rw [fixedTestExact]
  unfold passes
  rw [Wide.legalCodeExact]
  cases Aperture.KB.valid (Wide.board g) (Aperture.KB.unpack (fixedAddress b n)) <;> decide

def gradeMatrix (g : Nat) : PR 2 :=
  eqIf (one first (one second (.proj 1))) (constant g)
    (rejectMatrix g) (constant 1)

theorem gradeExact (g b n : Nat) :
    test (gradeMatrix g) n b = 1 ↔ seedGrade b ≠ g ∨ ¬passes g b n := by
  unfold test gradeMatrix
  rw [runEq,runOne,runFirst,runOne,runSecond,runConstant,runConstant]
  change (if seedGrade b = g then test (rejectMatrix g) n b else 1) = 1 ↔ _
  by_cases h : seedGrade b = g <;> simp [h,rejectExact]

def unionMatrix : PR 2 :=
  eqIf (one Wide.literalValid allGrades) .zero (constant 1) .zero

theorem allGradesExact (b n : Nat) :
    test allGrades n b = encode (seedGrade b) (fixedAddress b n) := by
  unfold test allGrades
  rw [runPair,runOne,runFirst,runOne,runSecond,runInc]
  rfl

theorem unionTestExact (b n : Nat) :
    unary Wide.literalValid (test allGrades n b) =
      unary (Wide.legalCode (seedGrade b)) (fixedAddress b n) := by
  rw [allGradesExact,Wide.literalValid,Wide.Dynamic.legalSpec,leftEq,rightEq,varEq,decoded]

theorem unionExact (b n : Nat) :
    test unionMatrix n b = 1 ↔ ¬passes (seedGrade b) b n := by
  unfold test unionMatrix
  rw [runEq,runOne,runConstant]
  change (if unary Wide.literalValid (test allGrades n b) = 0 then 1 else 0) = 1 ↔ _
  rw [unionTestExact]
  unfold passes
  rw [Wide.legalCodeExact]
  cases Aperture.KB.valid (Wide.board (seedGrade b)) (Aperture.KB.unpack (fixedAddress b n)) <;> decide

theorem fixedPi2Truth (g : Nat) : ∀ b, ∃ n, test (gradeMatrix g) n b = 1 := by
  intro b
  obtain ⟨n,h⟩ := gradeTruth g b
  exact ⟨n,(gradeExact g b n).mpr h⟩

theorem unionPi2Truth : ∀ b, ∃ n, test unionMatrix n b = 1 := by
  intro b
  obtain ⟨n,h⟩ := unionTruth b
  exact ⟨n,(unionExact b n).mpr h⟩

#print axioms gradeExact
#print axioms unionExact
#print axioms fixedPi2Truth
#print axioms unionPi2Truth
end
end GradedClockReflection.Matrix
