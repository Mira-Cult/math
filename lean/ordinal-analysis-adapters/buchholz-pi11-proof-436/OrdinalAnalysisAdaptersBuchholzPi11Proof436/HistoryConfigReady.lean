import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryChildReady
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
open Aperture.Bridge ParameterFreeReaders.Buchholz.ID ParameterFreeReaders.Numeric HistoryCone PRSource
open ParameterFreeReaders.Buchholz.ID.ND
variable {B : Bank} {truth : Nat→List Nat→Bool}
theorem allChildrenAtDirect (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (hHist : HistParity truth p t) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (hStep : StepParity truth p stepSymbol) (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) (h c i : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.allChildrenAtDirect (B:=B) (truth:=truth) parity p t hHist ltSymbol eqSymbol stepSymbol hLt hEq hStep hB hi h c i) := by
  unfold ND.allChildrenAtDirect
  repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | intro_ready_aux | rfl | rw [shiftChildTemplate] | rw [shiftParent] | rw [childTemplateAt]

theorem allChildrenProofDirect (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (hHist : HistParity truth p t) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (hStep : StepParity truth p stepSymbol) (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) (h c : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.allChildrenProofDirect (B:=B) (truth:=truth) parity p t hHist ltSymbol eqSymbol stepSymbol hLt hEq hStep hB hi h c) := by
  unfold ND.allChildrenProofDirect
  repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | rfl | rw [parentContextRename]

theorem parentAccessPointDirect (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (hHist : HistParity truth p t) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (hStep : StepParity truth p stepSymbol) (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) (h c : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.parentAccessPointDirect (B:=B) (truth:=truth) parity p t hHist ltSymbol eqSymbol stepSymbol hLt hEq hStep hB hi h c) := by
  unfold ND.parentAccessPointDirect
  apply PRAReady.disjunction
  apply PRAReady.cut
  · apply PRAReady.weaken;apply reachValidClause
  · apply PRAReady.cut
    · apply PRAReady.weaken;apply allChildrenProofDirect
    · apply PRAReady.weaken;apply parentRowFromChildren

theorem coneClosure (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (hHist : HistParity truth p t) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (hStep : StepParity truth p stepSymbol) (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) (c : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.coneClosure (B:=B) (truth:=truth) parity p t hHist ltSymbol eqSymbol stepSymbol hLt hEq hStep hB hi c) := by
  unfold ND.coneClosure
  repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | rfl | rw [Formula.neg_rename,stepTRename] | split_history_term

theorem constantRowRead (p : PR 3) (t : ParameterFreeReaders.Term) (hC : B.operator 2=reachOK p t) (hi : 2<B.operators.length) (u : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.constantRowRead (B:=B) (truth:=truth) p t hC hi u) := by
  unfold ND.constantRowRead
  repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | rfl | rw [Bank.closureFailure,hC,Formula.replaceLower _ _ _ (reachOKLower p t 2 (by decide))]

theorem constantRowWrite (p : PR 3) (t : ParameterFreeReaders.Term) (hC : B.operator 2=reachOK p t) (hi : 2<B.operators.length) (u : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.constantRowWrite (B:=B) (truth:=truth) p t hC hi u) := by
  unfold ND.constantRowWrite
  apply PRAReady.closure
  strip_ready_cast
  · rw [hC]
  · apply PRAReady.identity

theorem configPointReach (p : PR 3) (t : ParameterFreeReaders.Term) (hC : B.operator 2=reachOK p t) (hi : 2<B.operators.length) (c i d : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.configPointReach (B:=B) (truth:=truth) p t stepSymbol hC hi c i d) := by
  unfold ND.configPointReach
  repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | rfl | split_history_term

theorem configToHistoryStep (p : PR 3) (t : ParameterFreeReaders.Term) (hC : B.operator 2=reachOK p t) (hi : 2<B.operators.length) (c : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.configToHistoryStep (B:=B) (truth:=truth) p t stepSymbol hC hi c) := by
  unfold ND.configToHistoryStep
  repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | rfl | split_history_term

theorem constantConfigClosure (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) (hHist : HistParity truth p t) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (hStep : StepParity truth p stepSymbol) (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length) (hC : B.operator 2=reachOK p t) (hj : 2<B.operators.length) (u : NTerm) :
    PRAReady (augmentedHistoryPR p t) p (ND.constantConfigClosure (B:=B) (truth:=truth) parity p t hHist ltSymbol eqSymbol stepSymbol hLt hEq hStep hB hi hC hj u) := by
  unfold ND.constantConfigClosure
  apply PRAReady.cut
  · apply PRAReady.cut
    · apply PRAReady.weaken;apply configToHistoryStep
    · apply PRAReady.weaken;apply coneClosure
  · apply PRAReady.weaken;apply constantRowWrite

#print axioms constantConfigClosure
end ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
