import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryReadyDerive
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
open Aperture.Bridge ParameterFreeReaders.Buchholz.ID
variable {B : Bank} {truth : Nat→List Nat→Bool} {history : PR 2} {op : PR 3}
theorem downwardAll (i r : Nat) (hB : B.operator i=ND.accessibilityOperatorAt i r) (hi : i<B.operators.length) (x : NTerm) :
    PRAReady history op (ND.downwardAll (truth:=truth) i r hB hi x) := by
  unfold ND.downwardAll
  apply PRAReady.cut
  · apply PRAReady.weaken
    apply PRAReady.least
  · apply PRAReady.weaken
    try strip_ready_cast
    all_goals repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | assumption | rfl | simp only [ND.accessibilityOperatorAt,Formula.replace,Formula.neg,Formula.rename,Formula.shiftParams,renLift,NTerm.rename,Formula.at,List.map_cons,List.map_nil,hB] | split_history_term

theorem downwardPoint (i r : Nat) (hB : B.operator i=ND.accessibilityOperatorAt i r) (hi : i<B.operators.length) (x y : NTerm) :
    PRAReady history op (ND.downwardPoint (truth:=truth) i r hB hi x y) := by
  cases x <;> cases y <;> unfold ND.downwardPoint <;> (apply PRAReady.cut) <;>
    (repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | assumption | rfl | simp only [Formula.neg_neg,Formula.neg_subst,Formula.neg_rename])
#print axioms downwardAll
#print axioms downwardPoint
end ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
