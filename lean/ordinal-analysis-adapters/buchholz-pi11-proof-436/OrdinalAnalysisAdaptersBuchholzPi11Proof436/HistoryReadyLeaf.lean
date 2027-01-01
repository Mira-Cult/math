import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryReadyDerive
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
open Aperture.Bridge ParameterFreeReaders.Numeric ParameterFreeReaders.Buchholz.ID
variable {B : Bank} {truth : Nat→List Nat→Bool}
theorem goodPoint (p : PR 3) (t : ParameterFreeReaders.Term) (h z : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.goodPoint (B:=B) (truth:=truth) p t h z) := by
  unfold ND.goodPoint
  apply PRAReady.weaken
  apply PRAReady.ex
  strip_ready_cast
  all_goals first | (apply PRAReady.conj <;> apply PRAReady.weaken <;> apply PRAReady.identity) | (cases h <;> cases z <;> rfl)
theorem branchConeClause (parity : PRSource.GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (h z j w : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.branchConeClause (B:=B) parity p t h z j w) := by
  unfold ND.branchConeClause
  apply PRAReady.clause
  exact branchConePRA p t h z j w
theorem branchValidClause (parity : PRSource.GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (h z j w : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.branchValidClause (B:=B) parity p t h z j w) := by
  unfold ND.branchValidClause
  apply PRAReady.clause
  exact branchValidPRA p t h z j w
#print axioms goodPoint
#print axioms branchConeClause
#print axioms branchValidClause
end ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
