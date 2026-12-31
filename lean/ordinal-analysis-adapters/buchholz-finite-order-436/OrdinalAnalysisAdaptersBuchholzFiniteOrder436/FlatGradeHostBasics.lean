import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FlatClockTagHost
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ClockCutRecode
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA
open OrdinalAnalysis FiniteTrace.ClockNative
open ClassicalBuchholz.DecoratedWordNumeric.Host
attribute [local irreducible] admitted before gradeValid widePayloadValid wideHistoryValid
variable (K : Codes) (G : Grammar K)

abbrev GradeLabel (g : Nat) := ((clockOperator g).obj (A1 K G)).Carrier

def gradeEncode (g : Nat) (w : GradeLabel K G g) : Nat :=
  match w with
  | ⟨⟨false⟩,x⟩=>encode 0 x.down
  | ⟨⟨true⟩,⟨d,x⟩⟩=>encode 2 (encode d.down (payloadEncode K G g d.down x))

theorem gradeEncodeValid (g : Nat) (w : GradeLabel K G g) :
    at2 ((Codes.flatGrade g).valid (rbase K)) 0 (gradeEncode K G g w)=1 := by
  rcases w with ⟨⟨b⟩,x⟩
  cases b with
  | false =>
    change at2 ((Codes.flatGrade g).valid (rbase K)) 0 (encode 0 x.down)=1
    exact (flatGradeValidEval g (rbase K) 0 0 x.down).trans rfl
  | true =>
    rcases x with ⟨d,x⟩
    change at2 ((Codes.flatGrade g).valid (rbase K)) 0
      (encode 2 (encode d.down (payloadEncode K G g d.down x)))=1
    exact (flatGradeValidEval g (rbase K) 0 2 (encode d.down (payloadEncode K G g d.down x))).trans
      ((gradeValidNat g (rbase K) 0 d.down (payloadEncode K G g d.down x)).trans (payloadValid K G g d.down x))


theorem gradeEncodeSupport (g : Nat) (w : GradeLabel K G g) (a : Nat) :
    at2 (Codes.flatGrade g).support a (gradeEncode K G g w)=1↔
      ∃ x∈(clockOperatorDilator g).support.support (A1 K G) w,x.val=a := by
  rcases w with ⟨⟨b⟩,x⟩
  cases b with
  | false =>
    change at2 (Codes.flatGrade g).support a (encode 0 x.down)=1↔ ∃ x∈([] : List (A1 K G).Carrier),x.val=a
    rw [flatGradeSupportEval g a 0 x.down]
    simp only [Nat.reduceEqDiff,ite_false,Nat.zero_ne_one,List.not_mem_nil,IsEmpty.exists_iff, false_and, exists_false]
  | true =>
    rcases x with ⟨d,x⟩
    change at2 (Codes.flatGrade g).support a (encode 2 (encode d.down (payloadEncode K G g d.down x)))=1↔_
    have eq := (flatGradeSupportEval g a 2 (encode d.down (payloadEncode K G g d.down x))).trans
      (indexSupportNat Codes.flatPayload.support a d.down (payloadEncode K G g d.down x))
    exact (Iff.of_eq (congrArg (fun z : Nat=>z=1) eq)).trans (payloadSupport K G g d.down x a)



#print axioms gradeEncodeValid
#print axioms gradeEncodeSupport
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

