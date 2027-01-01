import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RowStableReady
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
namespace ParameterFreeReaders.Buchholz.ID
attribute [local simp] Formula.neg_neg Formula.shiftParams_at_var ND.leastWitnessFailure ND.leastWitnessShift
theorem closureFailureBadAtNeg (B : Bank) (i r : Nat) (Bad : Formula)
    (hB : B.operator i=ND.accessibilityOperatorAt i r) :
    B.closureFailure i Bad.neg=(ND.persistentBadAt r Bad).neg := by
  have h := congrArg Formula.neg (ND.closureFailureBadAt (B:=B) i r Bad hB)
  simpa only [Formula.neg_neg] using h
attribute [local simp] closureFailureBadAtNeg
derive_ready_relative ND.natAccBaseAt
derive_ready_relative ND.natAccStepAt
derive_ready_relative ND.natAccAllAt
derive_ready_relative ND.leastNumberAt
end ParameterFreeReaders.Buchholz.ID
