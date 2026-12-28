import GradedClocks.Numerical

/- Tiny fixed-width and literal-union computation checks. Rewriting via the
   exact compiler correctness theorem avoids an enormous generic PR interpreter
   reduction. The finite word/readback equations use kernel computation. -/
namespace GradedClocks.ComparatorWorkload
open Aperture
open Aperture.Graded
open Aperture.Bridge
open Aperture.KB

private theorem word0 : unpack 0 = [] := by
  exact unpack_pack []
private theorem word1 : unpack 1 = [0] := by
  exact unpack_pack [0]
private theorem word3 : unpack 3 = [0,0] := by
  exact unpack_pack [0,0]
private theorem validNil (t : Tree Nat) : valid t [] = true := by
  cases t <;> rfl

-- Fixed grade 0, width 0: chronological first launch digit, against empty root.
theorem fixedLaunch : Aperture.Code.unary (Graded.Code.legalCode 0 0) 1 = 1 := by
  rw [Graded.Code.legalCodeExact,word1]
  rfl

private theorem launchTree : valid (cap 0 0 true) [0] = true := by
  have h := Graded.Code.legalExact 0 0 start (accessible (clockStops 0 0)) [0]
  exact h.symm.trans (by rfl)

theorem fixedEarlier : test (Graded.Code.program 0 0) 1 0 = 1 := by
  rw [Graded.Code.decides]
  apply ite_eq_left
  change earlier (cap 0 0 true) 1 0 = true
  simp [earlier,word1,word0,launchTree,validNil,before]

theorem fixedReverse : test (Graded.Code.program 0 0) 0 1 = 0 := by
  rw [Graded.Code.decides]
  apply ite_eq_right
  change ¬ earlier (cap 0 0 true) 0 1 = true
  simp [earlier,word0,word1,launchTree,validNil,before]

-- Root-stripped literal codes 0 and 2 denote [0] and [0,0].
theorem literalValidGrade : Aperture.Code.unary Graded.Wide.literalValid 0 = 1 := by
  rw [Graded.Wide.literalValidEq]
  simp [word1,capOmega,valid]

theorem literalValidWidth : Aperture.Code.unary Graded.Wide.literalValid 2 = 1 := by
  rw [Graded.Wide.literalValidEq]
  simp [word3,capOmega,valid,validNil]

theorem literalEarlier : test Graded.Wide.literal 2 0 = 1 := by
  rw [Graded.Wide.literalSpec]
  apply ite_eq_left
  change earlier (capOmega true) 3 1 = true
  simp [earlier,word1,word3,capOmega,valid,validNil,before]

theorem literalReverse : test Graded.Wide.literal 0 2 = 0 := by
  rw [Graded.Wide.literalSpec]
  apply ite_eq_right
  change ¬ earlier (capOmega true) 1 3 = true
  simp [earlier,word1,word3,capOmega,valid,validNil,before]

#print axioms fixedLaunch
#print axioms fixedEarlier
#print axioms fixedReverse
#print axioms literalValidGrade
#print axioms literalValidWidth
#print axioms literalEarlier
#print axioms literalReverse
end GradedClocks.ComparatorWorkload
