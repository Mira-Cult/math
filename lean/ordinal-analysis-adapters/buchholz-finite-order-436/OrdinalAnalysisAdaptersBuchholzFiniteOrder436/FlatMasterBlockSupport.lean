import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FlatMasterHostPayload
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ClockCutRecode
set_option autoImplicit false
set_option maxHeartbeats 30000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA
open OrdinalAnalysis FiniteTrace.ClockNative
open ClassicalBuchholz.DecoratedWordNumeric.Host
attribute [local irreducible] admitted before masterValid masterRowValid dynamicPayloadValid dynamicHistoryValid dynamicAccept at2
variable (K : Codes) (G : Grammar K)

theorem prefixedSupportCode (A C : Codes) : (Codes.prefixed A C).support = supportSum A.support C.support := rfl
theorem historySupportCode (g d : Nat) : (Codes.history g d).support = ClassicalBuchholz.DecoratedWordNumeric.supportPR := rfl
theorem blockSupportCodeEq (g d : Nat) : (block g d).support = Codes.flatPayload.support := by
  unfold Codes.flatPayload
  rw [prefixedSupportCode,prefixedSupportCode,historySupportCode,historySupportCode]
#print axioms blockSupportCodeEq
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

