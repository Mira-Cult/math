import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryTopReady
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralGraphTotalReady
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
open Aperture.Bridge ParameterFreeReaders.Buchholz.ID ParameterFreeReaders.Numeric HistoryCone PRSource
open ParameterFreeReaders.Buchholz.ID.ND
variable {B : Bank} {truth : Nat→List Nat→Bool}
theorem earlierBranchPoint (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (hHist : HistParity truth p t) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) (h z i j : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.earlierBranchPoint (B:=B) (truth:=truth) parity p t hHist ltSymbol eqSymbol hEq hB hi h z i j) := by
  unfold ND.earlierBranchPoint
  apply PRAReady.bindGraphClosed
  · exact PRAReady.prGraphTotal parity childPR [h,j] rfl
  · strip_ready_cast
    · simp only [List.map_cons,List.map_nil,relationRename,Formula.neg_rename,beforeRename];rfl
    · apply PRAReady.cut
      · apply PRAReady.cut
        · apply PRAReady.weaken;apply branchValidClause
        · apply PRAReady.weaken;apply beforeChildPoint
      · apply PRAReady.cut
        · apply PRAReady.weaken;apply branchConeClause
        · apply PRAReady.weaken;apply coneToRow

theorem splitLtClause (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (h i w z j : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.splitLtClause (B:=B) (truth:=truth) parity p t ltSymbol hLt h i w z j) := by
  unfold ND.splitLtClause
  apply PRAReady.clause
  exact splitLtPRA p t h i w z j

theorem splitBranchClause (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (h i w z j : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.splitBranchClause (B:=B) (truth:=truth) parity p t h i w z j) := by
  unfold ND.splitBranchClause
  apply PRAReady.clause
  exact splitBranchPRA p t h i w z j

theorem childOutsidePoint (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (hHist : HistParity truth p t) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) (h i w z : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.childOutsidePoint (B:=B) (truth:=truth) parity p t hHist ltSymbol eqSymbol hLt hEq hB hi h i w z) := by
  unfold ND.childOutsidePoint
  apply PRAReady.bindGraphClosed
  · exact PRAReady.prGraphTotal parity firstLabelPR [h,z] rfl
  · strip_ready_cast
    · simp only [List.map_cons,List.map_nil,relationRename,childOutsideContextRename];rfl
    · apply PRAReady.cut
      · apply PRAReady.cut
        · apply PRAReady.weaken;apply splitLtClause
        · apply PRAReady.cut
          · apply PRAReady.weaken;apply splitBranchClause
          · apply PRAReady.weaken;apply earlierBranchPoint
      · apply PRAReady.weaken;apply goodPoint

theorem childGood (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (hHist : HistParity truth p t) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) (h i w : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.childGood (B:=B) (truth:=truth) parity p t hHist ltSymbol eqSymbol hLt hEq hB hi h i w) := by
  unfold ND.childGood
  apply PRAReady.all
  apply PRAReady.mergeDisj
  strip_ready_cast
  · rw [childOutsideContextRename]
  · apply childOutsidePoint

theorem stepTPoint (p : PR 3) (t : ParameterFreeReaders.Term) (c i d : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.stepTPoint (B:=B) (truth:=truth) p t stepSymbol c i d) := by
  unfold ND.stepTPoint
  apply PRAReady.weaken
  apply PRAReady.ex
  strip_ready_cast
  · cases c <;> cases i <;> rfl
  · apply PRAReady.ex
    strip_ready_cast
    · cases c <;> cases i <;> cases d <;> rfl
    · apply PRAReady.conj <;> apply PRAReady.weaken <;> apply PRAReady.identity

theorem endpointReachClause (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (h c i w d : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.endpointReachClause (B:=B) (truth:=truth) parity p t h c i w d) := by
  unfold ND.endpointReachClause
  apply PRAReady.clause
  exact endpointReachPRA p t h c i w d

theorem endpointStepClause (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (hStep : StepParity truth p stepSymbol) (h c i w d : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.endpointStepClause (B:=B) (truth:=truth) parity p t stepSymbol hStep h c i w d) := by
  unfold ND.endpointStepClause
  apply PRAReady.clause
  exact endpointStepPRA p t h c i w d

theorem childAccessPoint (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (hHist : HistParity truth p t) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (hStep : StepParity truth p stepSymbol) (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) (h c i w : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.childAccessPoint (B:=B) (truth:=truth) parity p t hHist ltSymbol eqSymbol stepSymbol hLt hEq hStep hB hi h c i w) := by
  unfold ND.childAccessPoint
  apply PRAReady.bindGraphClosed
  · exact PRAReady.prGraphTotal parity (endpointPR p t) [w] rfl
  · strip_ready_cast
    · simp only [List.map_cons,List.map_nil,childAccessContextRename];rfl
    · apply PRAReady.cut
      · apply PRAReady.cut
        · apply PRAReady.weaken;apply endpointStepClause
        · apply PRAReady.weaken;apply stepTPoint
      · apply PRAReady.cut
        · apply PRAReady.cut
          · apply PRAReady.weaken;apply endpointReachClause
          · apply PRAReady.weaken;apply reachPoint
        · strip_ready_cast
          · simp [accessCone,Formula.neg,Formula.neg_neg]
          · apply PRAReady.conj
            · apply PRAReady.weaken;apply childGood
            · apply PRAReady.weaken;apply PRAReady.identity

theorem childAccessAtStep (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (hHist : HistParity truth p t) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (hStep : StepParity truth p stepSymbol) (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) (h c i : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.childAccessAtStep (B:=B) (truth:=truth) parity p t hHist ltSymbol eqSymbol stepSymbol hLt hEq hStep hB hi h c i) := by
  unfold ND.childAccessAtStep
  repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | rfl | simp only [List.map_cons,Formula.neg_rename,beforeRename,parentContextRename]

theorem allChildPoint (p : PR 3) (t : ParameterFreeReaders.Term) (h j w : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.allChildPoint (B:=B) (truth:=truth) p t h j w) := by
  unfold ND.allChildPoint
  apply PRAReady.weaken
  apply PRAReady.ex
  strip_ready_cast
  · rw [Formula.at,Formula.neg_subst,←Formula.at,childTemplateAt]
  · repeat' first | strip_ready_cast | apply childPoint | apply PRAReady.weaken | rfl | rw [childTemplateAt] | simp only [Formula.at,Formula.neg_subst]

theorem allBranchPoint (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (hHist : HistParity truth p t) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) (h z j : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.allBranchPoint (B:=B) (truth:=truth) parity p t hHist eqSymbol hEq hB hi h z j) := by
  unfold ND.allBranchPoint
  apply PRAReady.bindGraphClosed
  · exact PRAReady.prGraphTotal parity childPR [h,j] rfl
  · strip_ready_cast
    · simp only [List.map_cons,List.map_nil,relationRename,Formula.neg_rename,allChildrenRename];rfl
    · apply PRAReady.cut
      · apply PRAReady.cut
        · apply PRAReady.weaken;apply branchValidClause
        · apply PRAReady.weaken;apply allChildPoint
      · apply PRAReady.cut
        · apply PRAReady.weaken;apply branchConeClause
        · apply PRAReady.weaken;apply coneToRow

theorem parentSplitClause (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (hHist : HistParity truth p t) (h z j : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.parentSplitClause (B:=B) (truth:=truth) parity p t hHist h z j) := by
  unfold ND.parentSplitClause
  apply PRAReady.clause
  exact parentSplitPRA p t h z j

theorem parentLowerPoint (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (hHist : HistParity truth p t) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) (h z : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.parentLowerPoint (B:=B) (truth:=truth) parity p t hHist eqSymbol hEq hB hi h z) := by
  unfold ND.parentLowerPoint
  apply PRAReady.bindGraphClosed
  · exact PRAReady.prGraphTotal parity firstLabelPR [h,z] rfl
  · strip_ready_cast
    · simp only [List.map_cons,List.map_nil,Formula.neg_rename,allChildrenRename,goodRename];rfl
    · apply PRAReady.cut
      · apply PRAReady.cut
        · apply PRAReady.weaken;apply parentSplitClause
        · apply PRAReady.weaken;apply allBranchPoint
      · apply PRAReady.weaken;apply goodPoint

theorem parentRowFromChildren (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (hHist : HistParity truth p t) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) (h : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.parentRowFromChildren (B:=B) (truth:=truth) parity p t hHist eqSymbol hEq hB hi h) := by
  unfold ND.parentRowFromChildren
  repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | rfl | rw [hB] | simp only [List.map_cons,List.map_nil,Formula.neg_rename,allChildrenRename,goodRename]

theorem reachValidClause (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (h c : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.reachValidClause (B:=B) (truth:=truth) parity p t h c) := by
  unfold ND.reachValidClause
  apply PRAReady.clause
  exact reachValidPRA p t h c

#print axioms childAccessAtStep
#print axioms parentRowFromChildren
end ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
