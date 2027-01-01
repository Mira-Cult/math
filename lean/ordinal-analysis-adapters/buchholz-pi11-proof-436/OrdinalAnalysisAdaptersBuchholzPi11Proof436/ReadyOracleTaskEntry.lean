import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyDeriveOracleCases
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 2048
set_option warning.simp.otherHead false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge
attribute [local simp] bitSpecSubst shiftCancel shiftPredAt shiftPredRename
@[local simp] theorem oracleShiftAtReady (W : Formula) (v : NTerm) : W.shiftParams.subst (subLift (argSub v))=W := by rw [Formula.shiftParams,shiftPredRename]; exact shiftPredAt _ _
derive_ready_relative numEqProof
derive_ready_relative bitTotal
#print axioms bitTotal_ready
end ParameterFreeReaders.Buchholz.ID.ND
