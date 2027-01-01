import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryReadyPoints
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
open Aperture.Bridge ParameterFreeReaders.Buchholz.ID ParameterFreeReaders.Numeric
variable {B : Bank} {truth : Nat→List Nat→Bool}
theorem padBeforePoint (p : PR 3) (t : ParameterFreeReaders.Term) (lt : Nat) (z y : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.padBeforePoint (B:=B) (truth:=truth) p t lt z y) := by
  unfold ND.padBeforePoint
  apply PRAReady.weaken
  apply PRAReady.ex
  strip_ready_cast
  · cases z <;> cases y <;> rfl
  · apply PRAReady.conj
    · apply PRAReady.weaken; apply PRAReady.identity
    · apply PRAReady.conj
      · apply PRAReady.weaken; apply PRAReady.identity
      · apply PRAReady.conj <;> apply PRAReady.weaken <;> apply PRAReady.identity

theorem padPredecessor (parity : PRSource.GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : ND.HistParity truth p t) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (z y : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.padPredecessor (B:=B) parity p t hHist ltSymbol hLt z y) := by
  unfold ND.padPredecessor
  apply PRAReady.cut
  · apply PRAReady.weaken; apply PRAReady.clause; exact padPositivePRA p t z y
  · apply PRAReady.cut
    · apply PRAReady.weaken; apply PRAReady.clause; exact padValidPRA p t z y
    · apply PRAReady.cut
      · apply PRAReady.weaken; apply PRAReady.clause; exact padLtPRA p t z y
      · apply PRAReady.weaken; apply padBeforePoint

theorem padStep (parity : PRSource.GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : ND.HistParity truth p t) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hB : B.operator 0=ND.accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) (z : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.padStep parity p t hHist ltSymbol hLt hB hi z) := by
  unfold ND.padStep
  repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | rfl | rw [hB] | simp only [List.map_cons,List.map_nil,Formula.neg_rename,ND.beforePadRename,ND.relationRename,Formula.rename,NTerm.rename] | split_history_term

theorem padAllDirect (parity : PRSource.GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : ND.HistParity truth p t) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hB : B.operator 0=ND.accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) (z : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.padAllDirect parity p t hHist ltSymbol hLt hB hi z) := by
  unfold ND.padAllDirect
  repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | rfl | rw [ND.shiftPad] | rw [ND.shiftEmpty] | intro_ready_aux | split_history_term

theorem padPointDirect (parity : PRSource.GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : ND.HistParity truth p t) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hB : B.operator 0=ND.accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) (z : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.padPointDirect parity p t hHist ltSymbol hLt hB hi z) := by
  unfold ND.padPointDirect
  repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | rfl
#print axioms padPointDirect
end ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
