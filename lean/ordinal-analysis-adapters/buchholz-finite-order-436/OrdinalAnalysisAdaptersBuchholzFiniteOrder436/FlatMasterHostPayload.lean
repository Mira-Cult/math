import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FlatMasterHostBasics
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ClockCutRecode
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
set_option linter.defProp false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA
open OrdinalAnalysis FiniteTrace.ClockNative
open ClassicalBuchholz.DecoratedWordNumeric.Host
attribute [local irreducible] admitted before masterValid masterRowValid dynamicPayloadValid dynamicHistoryValid dynamicAccept at2
variable (K : Codes) (G : Grammar K)

theorem masterPayloadValidEq (K : Codes) (d g p : Nat) :
    at2 (Codes.flatMaster.valid (rbase K)) 0 (encode 2 (encode d (encode g p)))=
      (if d < g then 0 else at2 ((block g (d-g)).valid (rbase K)) 0 p) :=
    (flatMasterValidEval (rbase K) 0 2 (encode d (encode g p))).trans (masterValidNat (rbase K) 0 d g p)

def masterPayloadSupportEq (d g p a : Nat) :=
    (flatMasterSupportEval a 2 (encode d (encode g p))).trans ((indexSupportNat (indexSupport Codes.flatPayload.support) a d (encode g p)).trans (indexSupportNat Codes.flatPayload.support a g p))


#print axioms masterPayloadValidEq
#print axioms masterPayloadSupportEq
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

