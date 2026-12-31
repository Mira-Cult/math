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

def flattenCut (n c : Nat) : Option Nat :=
  let i:=(decode c).1
  let w:=(decode c).2
  if i=0 then some c else if i=2 then
    (blockDecode n w).map (fun d=>encode 2 (encode d.1.val d.2))
  else none

theorem flattenGradeExact (g n : Nat) (x : JLabel K G g n) :
    flattenCut n (clockEncode K G g n x)=
      some (gradeEncode K G g (((fixedToGrade g n).component (A1 K G)).embed x)) := by
  rcases x with ⟨⟨b⟩,x⟩
  cases b with
  | false=>
    change flattenCut n (encode 0 x.down)=some (encode 0 x.down)
    unfold flattenCut
    rw [decoded];rfl
  | true=>
    rcases x with ⟨d,x⟩
    change flattenCut n (encode 2 (blockCode n d.down (payloadEncode K G g d.down.val x)))=
      some (encode 2 (encode d.down.val (payloadEncode K G g d.down.val x)))
    unfold flattenCut
    rw [decoded]
    simp only [Nat.reduceEqDiff,ite_false,ite_true,blockDecodeEncode,Option.map_some]

#print axioms flattenGradeExact
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

