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

theorem masterPayloadBounds (K : Codes) (d g p : Nat)
    (hv : at2 (Codes.flatMaster.valid (rbase K)) 0 (encode 2 (encode d (encode g p)))=1) :
    ¬ (d < g) ∧ at2 ((block g (d-g)).valid (rbase K)) 0 p=1 := by
  have he := (masterPayloadValidEq K d g p).symm.trans hv
  by_cases hh : d < g
  · exact False.elim (Nat.zero_ne_one ((ite_eq_left hh).symm.trans he))
  · exact ⟨hh,(ite_eq_right hh).symm.trans he⟩

#print axioms masterPayloadBounds
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

