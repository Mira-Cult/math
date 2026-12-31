import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FlatMasterBlockSupport
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ClockCutRecode
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA
open OrdinalAnalysis FiniteTrace.ClockNative
open ClassicalBuchholz.DecoratedWordNumeric.Host
attribute [local irreducible] admitted before masterValid masterRowValid dynamicPayloadValid dynamicHistoryValid dynamicAccept at2
variable (K : Codes) (G : Grammar K)

theorem masterPayloadSupports (d g p : Nat)
    (hs : ∀ a,at2 Codes.flatMaster.support a (encode 2 (encode d (encode g p)))=1→admitted K a) :
    ∀ a,at2 (block g (d-g)).support a p=1→admitted K a := by
  intro a ha
  rw [blockSupportCodeEq] at ha
  exact hs a ((masterPayloadSupportEq d g p a).trans ha)

#print axioms masterPayloadSupports
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

