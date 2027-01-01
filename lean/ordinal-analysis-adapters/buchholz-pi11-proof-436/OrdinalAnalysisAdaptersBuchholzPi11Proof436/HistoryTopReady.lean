import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryReadyPadding
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
open Aperture.Bridge ParameterFreeReaders.Buchholz.ID ParameterFreeReaders.Numeric
variable {B : Bank} {truth : Nat→List Nat→Bool}
theorem initialReachClause (parity : PRSource.GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) :
    PRAReady (augmentedHistoryPR p t) p (ND.initialReachClause (B:=B) parity p t) := by
  unfold ND.initialReachClause
  apply PRAReady.clause
  exact initialReachPRA p t

theorem rootGoodPointDirect (parity : PRSource.GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : ND.HistParity truth p t) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y)
    (hB : B.operator 0=ND.accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) (y : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.rootGoodPointDirect parity p t hHist ltSymbol hLt hB hi y) := by
  unfold ND.rootGoodPointDirect
  apply PRAReady.cut
  · apply PRAReady.weaken; apply PRAReady.clause; exact rootOutsidePositivePRA p t y
  · apply PRAReady.cut
    · apply PRAReady.weaken; apply PRAReady.clause; exact rootOutsideValidPRA p t y
    · apply PRAReady.weaken; apply padPointDirect

theorem rootGoodDirect (parity : PRSource.GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : ND.HistParity truth p t) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y)
    (hB : B.operator 0=ND.accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) :
    PRAReady (augmentedHistoryPR p t) p (ND.rootGoodDirect parity p t hHist ltSymbol hLt hB hi) := by
  unfold ND.rootGoodDirect
  repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | rfl

theorem rootFromReach (parity : PRSource.GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : ND.HistParity truth p t) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y)
    (hB : B.operator 0=ND.accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (dReach : StandardProof B truth [(ND.reachOK p t).at (.num (configCode (.eval t [] .done)))])
    (hd : PRAReady (augmentedHistoryPR p t) p dReach) :
    PRAReady (augmentedHistoryPR p t) p (ND.rootFromReach parity p t hHist ltSymbol hLt hB hi dReach) := by
  unfold ND.rootFromReach
  repeat' first | assumption | apply_history_ready_head | strip_ready_cast | strip_ready_id | rfl | simp only [ND.accessCone,Formula.neg,Formula.neg_neg]

theorem topLowerPointDirect (parity : PRSource.GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : ND.HistParity truth p t) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y)
    (hB : B.operator 0=ND.accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) (y : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.topLowerPointDirect parity p t hHist ltSymbol eqSymbol hLt hEq hB hi y) := by
  unfold ND.topLowerPointDirect
  apply PRAReady.cut
  · apply PRAReady.cut
    · apply PRAReady.weaken; apply PRAReady.clause; exact topPositivePRA p t y
    · apply PRAReady.weaken; apply padPointDirect
  · apply PRAReady.cut
    · apply PRAReady.weaken; apply PRAReady.clause; exact rootConePRA p t y
    · apply PRAReady.weaken; apply coneToRow

theorem topFromRootDirect (parity : PRSource.GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : ND.HistParity truth p t) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y)
    (hB : B.operator 0=ND.accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (dRoot : StandardProof B truth [.row 0 (.num 1) true]) (hd : PRAReady (augmentedHistoryPR p t) p dRoot) :
    PRAReady (augmentedHistoryPR p t) p (ND.topFromRootDirect parity p t hHist ltSymbol eqSymbol hLt hEq hB hi dRoot) := by
  unfold ND.topFromRootDirect
  repeat' first | assumption | apply_history_ready_head | strip_ready_cast | strip_ready_id | rfl | rw [hB]

theorem historyTopFromReach (parity : PRSource.GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : ND.HistParity truth p t) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y)
    (hB : B.operator 0=ND.accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (dReach : StandardProof B truth [(ND.reachOK p t).at (.num (configCode (.eval t [] .done)))])
    (hd : PRAReady (augmentedHistoryPR p t) p dReach) :
    PRAReady (augmentedHistoryPR p t) p (ND.historyTopFromReach parity p t hHist ltSymbol eqSymbol hLt hEq hB hi dReach) := by
  unfold ND.historyTopFromReach
  apply topFromRootDirect
  exact rootFromReach parity p t hHist hLt hB hi dReach hd
#print axioms historyTopFromReach
end ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
