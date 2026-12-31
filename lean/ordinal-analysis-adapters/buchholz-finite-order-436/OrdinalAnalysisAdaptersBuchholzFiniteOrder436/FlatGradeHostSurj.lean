import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FlatGradeHostBefore
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ClockCutRecode
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA
open OrdinalAnalysis FiniteTrace.ClockNative
open ClassicalBuchholz.DecoratedWordNumeric.Host
attribute [local irreducible] admitted before gradeValid widePayloadValid wideHistoryValid at2
variable (K : Codes) (G : Grammar K)

theorem gradePayloadSurj (g d p : Nat)
    (hv : at2 ((Codes.flatGrade g).valid (rbase K)) 0 (encode 2 (encode d p))=1)
    (hs : ∀ a,at2 (Codes.flatGrade g).support a (encode 2 (encode d p))=1→admitted K a) :
    ∃ x : Payload K G g d,payloadEncode K G g d x=p := by
  have hvEq : at2 ((Codes.flatGrade g).valid (rbase K)) 0 (encode 2 (encode d p))=
      at2 ((block g d).valid (rbase K)) 0 p :=
    (flatGradeValidEval g (rbase K) 0 2 (encode d p)).trans (gradeValidNat g (rbase K) 0 d p)
  have hsEq (a : Nat) : at2 (Codes.flatGrade g).support a (encode 2 (encode d p))=at2 (block g d).support a p :=
    (flatGradeSupportEval g a 2 (encode d p)).trans (indexSupportNat Codes.flatPayload.support a d p)
  exact payloadSurj K G g d p (hvEq.symm.trans hv) (fun a ha=>hs a ((hsEq a).trans ha))

theorem gradeEncodeSurj (g c : Nat) (hv : at2 ((Codes.flatGrade g).valid (rbase K)) 0 c=1)
    (hs : ∀ a,at2 (Codes.flatGrade g).support a c=1→admitted K a) :
    ∃ p : GradeLabel K G g,gradeEncode K G g p=c := by
  let i:Nat:=(decode c).1
  let w:Nat:=(decode c).2
  have e:encode i w=c:=encoded c
  by_cases h0:i=0
  · refine ⟨⟨⟨false⟩,⟨w⟩⟩,?_⟩
    change encode 0 w=c
    exact (congrArg (fun j=>encode j w) h0.symm).trans e
  · by_cases h2:i=2
    · let d:=(decode w).1
      let p:=(decode w).2
      have we:encode d p=w:=encoded w
      have ce:encode 2 (encode d p)=c:=(congrArg (encode 2) we).trans ((congrArg (fun j=>encode j w) h2.symm).trans e)
      have hvc : at2 ((Codes.flatGrade g).valid (rbase K)) 0 (encode 2 (encode d p))=1 :=
        (congrArg (at2 ((Codes.flatGrade g).valid (rbase K)) 0) ce).trans hv
      have hsc (a:Nat) : at2 (Codes.flatGrade g).support a (encode 2 (encode d p))=1→admitted K a :=
        fun h=>hs a ((congrArg (at2 (Codes.flatGrade g).support a) ce).symm.trans h)
      obtain ⟨x,hx⟩:=gradePayloadSurj K G g d p hvc hsc
      refine ⟨⟨⟨true⟩,⟨⟨d⟩,x⟩⟩,?_⟩
      change encode 2 (encode d (payloadEncode K G g d x))=c
      exact (congrArg (fun z=>encode 2 (encode d z)) hx).trans ce
    · have he:at2 ((Codes.flatGrade g).valid (rbase K)) 0 (encode i w)=1 :=
        (congrArg (at2 ((Codes.flatGrade g).valid (rbase K)) 0) e).trans hv
      have h:0=1 := (ite_eq_right h2).symm.trans ((ite_eq_right h0).symm.trans ((flatGradeValidEval g (rbase K) 0 i w).symm.trans he))
      exact False.elim (Nat.zero_ne_one h)

#print axioms gradeEncodeSurj
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

