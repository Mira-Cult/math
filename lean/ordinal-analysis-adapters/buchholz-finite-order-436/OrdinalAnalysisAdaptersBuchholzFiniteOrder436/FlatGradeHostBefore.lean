import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FlatGradeHostBasics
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

theorem gradeIndexedBefore (g : Nat) (d e : ULift.{0,0} Nat)
    (x : Payload K G g d.down) (y : Payload K G g e.down) :
    at3 ((Codes.flatGradeBlocks g).before (rbase K)) 0 (encode d.down (payloadEncode K G g d.down x))
      (encode e.down (payloadEncode K G g e.down y))=1↔
    PSigma.Lex RelationalOrder.natural.lt (fun i=>((payloadF g i.down).obj (A1 K G)).lt) ⟨d,x⟩ ⟨e,y⟩ := by
  let Q : ULift.{0,0} Nat→Nat→Nat→Prop := fun _ a b=>at3 (Codes.flatPayload.before (rbase K)) 0 a b=1
  let en : (i : ULift.{0,0} Nat)→Payload K G g i.down→Nat := fun i=>payloadEncode K G g i.down
  have h := indexBeforeIff (Codes.flatPayload.before (rbase K)) 0 d.down e.down (en d x) (en e y)
  have h1 : d.down=e.down↔d=e := ⟨ULift.ext,fun h=>congrArg ULift.down h⟩
  have h2 : (d.down<e.down∨d.down=e.down∧Q d (en d x) (en e y))↔
      (d.down<e.down∨d=e∧Q d (en d x) (en e y)) := or_congr Iff.rfl (and_congr h1 Iff.rfl)
  have h3 := @sigmaCodeLex (ULift.{0,0} Nat) (fun i=>Payload K G g i.down)
    (fun i j=>i.down<j.down) (fun i=>((payloadF g i.down).obj (A1 K G)).lt)
    en Q (fun i=>payloadBefore K G g i.down) d e x y
  exact h.trans (h2.trans h3)

theorem gradeEncodeBefore (g : Nat) (w v : GradeLabel K G g) :
    at3 ((Codes.flatGrade g).before (rbase K)) 0 (gradeEncode K G g w) (gradeEncode K G g v)=1↔
    ((clockOperator g).obj (A1 K G)).lt w v := by
  rcases w with ⟨⟨b⟩,w⟩
  rcases v with ⟨⟨c⟩,v⟩
  cases b <;> cases c
  · change at3 (beforeSum (Codes.omega.before (rbase K)) _) 0 (encode 0 w.down) (encode 0 v.down)=1↔_
    rw [beforeSumNat]
    simp only [Nat.lt_irrefl,ite_false,ite_true]
    rw [omegaBefore]
    constructor
    · intro h;exact PSigma.Lex.right _ h
    · intro h;cases h with
      | left _ _ h=>exact False.elim (Bool.noConfusion h.2)
      | right _ h=>exact h
  · rcases v with ⟨d,x⟩
    change at3 (beforeSum (Codes.omega.before (rbase K)) _) 0 (encode 0 w.down)
      (encode 2 (encode d.down (payloadEncode K G g d.down x)))=1↔_
    rw [beforeSumNat]
    simp only [Nat.reduceLT,ite_true]
    exact ⟨fun _=>PSigma.Lex.left _ _ ⟨rfl,rfl⟩,fun _=>True.intro⟩
  · rcases w with ⟨d,x⟩
    change at3 (beforeSum (Codes.omega.before (rbase K)) _) 0
      (encode 2 (encode d.down (payloadEncode K G g d.down x))) (encode 0 v.down)=1↔_
    rw [beforeSumNat]
    simp only [Nat.reduceLT,Nat.reduceEqDiff,ite_false]
    constructor
    · intro h;contradiction
    · intro h;cases h with
      | left _ _ h=>exact False.elim (Bool.noConfusion h.1)
  · rcases w with ⟨d,x⟩
    rcases v with ⟨e,y⟩
    change at3 (beforeSum (Codes.omega.before (rbase K)) _) 0
      (encode 2 (encode d.down (payloadEncode K G g d.down x)))
      (encode 2 (encode e.down (payloadEncode K G g e.down y)))=1↔_
    rw [beforeSumNat]
    simp only [Nat.lt_irrefl,Nat.reduceEqDiff,ite_false,ite_true]
    constructor
    · intro h;exact PSigma.Lex.right _ ((gradeIndexedBefore K G g d e x y).mp h)
    · intro h;cases h with
      | left _ _ h=>exact False.elim (Bool.noConfusion h.1)
      | right _ h=>exact (gradeIndexedBefore K G g d e x y).mpr h


#print axioms gradeEncodeBefore
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

