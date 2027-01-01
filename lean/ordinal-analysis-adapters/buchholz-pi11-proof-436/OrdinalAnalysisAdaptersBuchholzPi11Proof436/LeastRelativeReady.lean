import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RelativeReadySupport
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
namespace ParameterFreeReaders.Buchholz.ID
@[local simp] theorem subArgZero (u : NTerm) : (NTerm.var 0).subst (argSub u)=u := rfl
attribute [local simp] ND.minRelBad Formula.neg Formula.neg_neg ND.badRelSubst ND.shiftCancel Formula.at Formula.subst
derive_ready_relative ND.leastRelConflict
derive_ready_relative ND.leastRelUnique
end ParameterFreeReaders.Buchholz.ID
