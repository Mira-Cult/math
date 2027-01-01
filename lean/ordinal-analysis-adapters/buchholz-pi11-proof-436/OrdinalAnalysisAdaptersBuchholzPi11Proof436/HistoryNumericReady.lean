import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryReadyDerive
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryMapRowsReady
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
open Aperture.Bridge ParameterFreeReaders.Buchholz.ID
variable {B : Bank} {truth : Nat→List Nat→Bool} {history : PR 2} {op : PR 3}
theorem failureStep (lt : Nat) (F : Formula) (x : NTerm) : PRAReady history op (ND.failureStep (B:=B) (truth:=truth) lt F x) := by
  unfold ND.failureStep
  repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | rfl | rw [ND.beforeTemplateAt] | simp only [Formula.at,Formula.subst,Formula.neg_subst,Formula.neg_neg]
theorem leastNumericDirect (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (F : Formula) (x : NTerm) :
    PRAReady history op (ND.leastNumericDirect (B:=B) ltSymbol hLt F x) := by
  unfold ND.leastNumericDirect
  apply PRAReady.directStrongInduction
  intro k t
  repeat' first | strip_ready_cast | apply failureStep | rfl | rw [ND.shiftFailure]

theorem reflArithmetic (u : NTerm) (h : ∀ env,truth eqSymbol (([u,u] : List NTerm).map (NTerm.eval env))=true) :
    PRAReady history op (StandardProof.arithmetic (B:=B) eqSymbol [u,u] true h) := by
  apply PRAReady.arithmetic
  apply clauseProofOfModel
  · simp [Formula.arithmeticLiteral]
  · intro M _ _ ν
    exact ⟨_,List.mem_cons_self,(eqAtomModel history op u u ν).mpr rfl⟩
#print axioms failureStep
#print axioms leastNumericDirect
#print axioms reflArithmetic
end ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
