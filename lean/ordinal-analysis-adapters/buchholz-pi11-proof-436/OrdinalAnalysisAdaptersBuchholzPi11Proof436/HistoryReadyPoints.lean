import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryReadyLeaf
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryReadyDownward
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
open Aperture.Bridge ParameterFreeReaders.Numeric ParameterFreeReaders.Buchholz.ID
variable {B : Bank} {truth : Nat→List Nat→Bool}
theorem childPoint (p : PR 3) (t : ParameterFreeReaders.Term) (h i w : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.childPoint (B:=B) (truth:=truth) p t h i w) := by
  unfold ND.childPoint
  apply PRAReady.weaken
  apply PRAReady.ex
  strip_ready_cast
  · cases h <;> cases i <;> cases w <;> rfl
  · apply PRAReady.conj
    · apply PRAReady.weaken; apply PRAReady.identity
    · apply PRAReady.conj <;> apply PRAReady.weaken <;> apply PRAReady.identity
theorem beforeChildPoint (p : PR 3) (t : ParameterFreeReaders.Term) (lt : Nat) (h i j w : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.beforeChildPoint (B:=B) (truth:=truth) p t lt h i j w) := by
  unfold ND.beforeChildPoint
  apply PRAReady.weaken
  apply PRAReady.ex
  strip_ready_cast
  · cases h <;> cases i <;> cases j <;> rfl
  · apply PRAReady.conj
    · apply PRAReady.weaken; apply PRAReady.identity
    · apply PRAReady.weaken; apply childPoint
theorem reachPoint (p : PR 3) (t : ParameterFreeReaders.Term) (c h : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.reachPoint (B:=B) (truth:=truth) p t c h) := by
  unfold ND.reachPoint
  apply PRAReady.weaken
  apply PRAReady.ex
  strip_ready_cast
  all_goals first | (apply PRAReady.conj <;> apply PRAReady.weaken <;> apply PRAReady.identity) | (cases c <;> cases h <;> rfl)
theorem coneToRow (parity : PRSource.GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (hHist : ND.HistParity truth p t)
    (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (hB : B.operator 0=ND.accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) (w z : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.coneToRow parity p t hHist eqSymbol hEq hB hi w z) := by
  unfold ND.coneToRow
  apply PRAReady.cut
  · apply PRAReady.cut
    · apply PRAReady.weaken; apply PRAReady.clause; exact coneEqLowerPRA p t w z
    · apply PRAReady.weaken; exact downwardPoint 0 0 hB hi w z
  · apply PRAReady.weaken
    cases w <;> cases z <;> apply PRAReady.equalityTransport
#print axioms childPoint
#print axioms beforeChildPoint
#print axioms reachPoint
#print axioms coneToRow
end ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
