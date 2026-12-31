import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.WideGradeHostNumeric
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA

theorem flatCutValidEval (r : PR 3) (tail : PR 2) (p i w : Nat) :
    at2 (cutValid noSeparator (validSum (Codes.omega.valid r) tail)) p (encode i w)=
      if i=0 then 1 else if i=2 then at2 tail p w else 0 := by
  rw [cutValidNat,validSumNat]
  by_cases h:i=0
  · simp [h,omegaValid]
  · by_cases h1:i=1
    · simp [h,h1]
    · simp [h,h1]

theorem flatCutSupportEval (tail : PR 2) (a i w : Nat) :
    at2 (supportSum Codes.omega.support tail) a (encode i w)=if i=2 then at2 tail a w else 0 := by
  rw [supportSumNat]
  by_cases h:i=0
  · simp [h,omegaSupport]
  · simp [h]

theorem flatGradeValidEval (g : Nat) (r : PR 3) (p i w : Nat) :
    at2 ((Codes.flatGrade g).valid r) p (encode i w)=if i=0 then 1 else if i=2 then at2 (gradeValid g r) p w else 0 :=
  flatCutValidEval r (gradeValid g r) p i w

theorem flatMasterValidEval (r : PR 3) (p i w : Nat) :
    at2 (Codes.flatMaster.valid r) p (encode i w)=if i=0 then 1 else if i=2 then at2 (masterValid r) p w else 0 :=
  flatCutValidEval r (masterValid r) p i w

theorem flatGradeSupportEval (g a i w : Nat) :
    at2 (Codes.flatGrade g).support a (encode i w)=
      if i=2 then at2 (indexSupport Codes.flatPayload.support) a w else 0 :=
  flatCutSupportEval (indexSupport Codes.flatPayload.support) a i w

theorem flatMasterSupportEval (a i w : Nat) :
    at2 Codes.flatMaster.support a (encode i w)=
      if i=2 then at2 (indexSupport (indexSupport Codes.flatPayload.support)) a w else 0 :=
  flatCutSupportEval (indexSupport (indexSupport Codes.flatPayload.support)) a i w

#print axioms flatMasterValidEval
#print axioms flatGradeSupportEval
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

