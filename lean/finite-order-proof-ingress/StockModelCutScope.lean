import StockModelScopeChild
import StockModelCutActualRow

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutScope
open Bridge Code
open StockIndexedSourcePRHeap (scopePR)
open StockIndexedSourcePRRoute (stateChildPR)
open StockModelCutSource (cutWord)
open StockModelCutRoutes (real_children)
open StockModelSourceGrammar (Parsed)
open StockModelReverseHeap (child)
variable {M : Type} [Ops M] [Model M]

/-- The two rows actually used by historical reverse inference are
the authored same-context scoped occurrences, not independent packet data. -/
theorem both (cfg j c A L R : M) (live : j ≠ Z)
    (parse : Parsed .proof (cutWord A L R))
    (parent : at2 scopePR j cfg = S (pairN c (cutWord A L R))) :
    at2 scopePR (child j Z) cfg = S (pairN c L) ∧
    at2 scopePR (child j O) cfg = S (pairN c R) := by
  have kids := real_children A L R c parse
  constructor
  · rw [StockModelScopeChild.exact cfg j Z (.inl rfl) live,parent,condS,predS,kids.1]
  · rw [StockModelScopeChild.exact cfg j O (.inr rfl) live,parent,condS,predS,kids.2]

/-- Local scope and both exact earlier inference results in one theorem
with the same model-valued original root parameter. -/
theorem routed (cfg j c A L R : M)
    (parse : Parsed .proof (cutWord A L R)) (live : j ≠ Z)
    (fits : S j ≤ₚ at1 StockIndexedSourcePRHeap.capPR cfg)
    (fL : S (child j Z) ≤ₚ at1 StockIndexedSourcePRHeap.capPR cfg)
    (fR : S (child j O) ≤ₚ at1 StockIndexedSourcePRHeap.capPR cfg)
    (scope : at2 scopePR j cfg = S (pairN c (cutWord A L R))) :
    at2 scopePR (child j Z) cfg = S (pairN c L) ∧
    at2 scopePR (child j O) cfg = S (pairN c R) ∧
    StockModelInferTableAt.result StockIndexedSourcePRInferRoot.inferenceStep cfg
        (StockModelCutActualRow.addr cfg j) =
      StockModelCutInference.row (StockModelCutInferRow.wfBool A c) A
        (StockModelCutActualRow.ancestor cfg j Z) (StockModelCutActualRow.ancestor cfg j O) := by
  have q := both cfg j c A L R live parse scope
  exact ⟨q.1,q.2,StockModelCutActualRow.exact cfg j c A L R parse live fits fL fR scope⟩

#print axioms routed
end Aperture.PRA.StockModelCutScope
