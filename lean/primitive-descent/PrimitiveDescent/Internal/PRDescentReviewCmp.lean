import PrimitiveDescent.Internal.PRDescentUniform

/-! Purely finite comparison audit, including arbitrary malformed seeds. -/
namespace DescentReview.Cmp
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Levels
open Aperture.Graded Aperture.Graded.PrimitiveDescent
open Aperture.Code (E unary zeroEq constEq hdEq tlEq varEq leftEq rightEq runPair runOne
  runTwo runLt runInc runChoose runFirst runSecond compareExact)

theorem validAt (g i : Nat) :
    unary Wide.literalValid (encode g i) = unary (Wide.legalCode g) i := by
  simp only [Wide.literalValid,Wide.Dynamic.legal,Wide.legalCode,zeroEq,constEq,dynamicAccept,
    headerAccept,leftEq,rightEq,hdEq,tlEq,varEq,decoded]

theorem grade (g i j : Nat) :
    test Wide.literal (encode g i) (encode g j) = test (Wide.program g) i j := by
  unfold test Wide.literal Wide.program
  simp only [runChoose,runOne,runLt,runInc,runTwo]
  change (if unary Wide.literalValid (encode g i) = 0 then
    (if unary Wide.literalValid (encode g j) = 0 then
      (if encode g i < encode g j then 1 else 0) else 1) else
    (if unary Wide.literalValid (encode g j) = 0 then 0 else
      test Aperture.Code.compareWords (encode g i+1) (encode g j+1))) =
    (if unary (Wide.legalCode g) i = 0 then
    (if unary (Wide.legalCode g) j = 0 then (if i < j then 1 else 0) else 1)
    else (if unary (Wide.legalCode g) j = 0 then 0 else test Aperture.Code.compareWords i j))
  have lt : encode g i < encode g j ↔ i < j := by
    simpa only [Wide.row,Nat.succ_lt_succ_iff] using Wide.rowLt g i j
  have first : before (unpack (encode g i+1)) (unpack (encode g j+1)) = before (unpack i) (unpack j) := by
    rw [show encode g i+1 = Wide.row g i from rfl,show encode g j+1 = Wide.row g j from rfl,
      Wide.rowWord,Wide.rowWord,before]
    simp
  simp only [validAt,lt,compareExact,first]

theorem bare (g y x : Nat) :
    test (Widths.bare g) y x =
      if (decode y).1 < (decode x).1 then 1 else if (decode y).1 = (decode x).1 then
        test (Wide.program g) (y+1) (x+1) else 0 := by
  unfold test Widths.bare Widths.fork Omega.along
  rw [runLt,Aperture.Code.runEq,Omega.keyCode,Omega.keyCode,runTwo,runInc,runOne,runOne]
  rfl

theorem compareAll (g y x : Nat) :
    Encoded.compareAt g y x = test (Widths.bare g) y x := by
  rw [Encoded.compareSpec,bare,grade]

def seedGrade (z : Nat) := (decode (decode z).2).1

theorem liftStage (z n : Nat) :
    test Encoded.allGrades n z = encode (seedGrade z) (test Encoded.fixed n z + 1) := by
  unfold test Encoded.allGrades
  rw [runPair,runOne,runFirst,runOne,runSecond,runInc]
  rfl

theorem keepWidth (z n : Nat) :
    (decode (test Encoded.fixed n z)).1 = (decode z).1 := by
  unfold test Encoded.fixed
  rw [runPair,runOne,runFirst,decoded]
  rfl

/-- Even a malformed alleged seed gives the same numerical comparison
    in both presentations at all pairs of stages. This does not say that
    the shared answer is 1, or that such a seed is safe. -/
theorem agreeOnRuns (z t u : Nat) :
    test Wide.literal (test Encoded.allGrades t z) (test Encoded.allGrades u z) =
    test (Widths.bare (seedGrade z)) (test Encoded.fixed t z) (test Encoded.fixed u z) := by
  rw [liftStage,liftStage,grade,bare,keepWidth,keepWidth]
  simp

/-- A width-varying insertion is *not* an order embedding on all codes.
    First width 0, empty history; second width 1, four zero digits.
    Three moves launch, select the token and observe it; a fourth is illegal. -/
theorem widthCounterexample (g : Nat) :
    let i := encode 0 (pack [])
    let j := encode 1 (pack [0,0,0,0])
    test (Widths.bare g) i j = 1 ∧
    test Wide.literal (encode g (i+1)) (encode g (j+1)) = 0 := by
  dsimp only
  constructor
  · rw [bare,decoded,decoded];rfl
  · rw [grade]
    have ok : unary (Wide.legalCode g) (Wide.row 0 (pack [])) = 1 := headerLegal (g:=g) (d:=0) (w:=[]) rfl
    have bad : unary (Wide.legalCode g) (Wide.row 1 (pack [0,0,0,0])) = 0 := by
      simp only [Wide.legalCode,zeroEq,varEq,constEq,Wide.row,Nat.succ_ne_zero,ite_false,
        headerAccept,hdEq,tlEq,Nat.add_sub_cancel,decoded,unpack_pack]
      rfl
    unfold test Wide.program
    simp only [runChoose,runOne]
    change (if unary (Wide.legalCode g) (Wide.row 0 (pack [])) = 0 then _
      else if unary (Wide.legalCode g) (Wide.row 1 (pack [0,0,0,0])) = 0 then 0 else _) = _
    rw [ok,bad]
    rfl

#print axioms compareAll
#print axioms agreeOnRuns
#print axioms widthCounterexample
end DescentReview.Cmp
