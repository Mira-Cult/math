import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RelativeReadySupport
set_option maxRecDepth 8192
set_option maxHeartbeats 250000
namespace ParameterFreeReaders.Buchholz.ID
attribute [local simp] Formula.neg Formula.neg_neg Formula.shiftParams_at_var ND.stableRowAt ND.accessibilityOperatorAt Formula.replace Formula.shiftParams Formula.rename Formula.at Formula.subst NTerm.rename NTerm.subst
derive_ready_relative ND.rowStableProgressAt
derive_ready_relative ND.rowEqualityAt
end ParameterFreeReaders.Buchholz.ID
