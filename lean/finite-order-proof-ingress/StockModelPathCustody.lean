import StockModelPlanHits

/-! Source cursor projection: the exact original locator and authored
scope heap retain the same node/context along every genuine child arm.
The nominal-roof component is carried by the actual locator primitive. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelPathCustody
open Bridge Code
open StockWordFields (nth)
open StockModelPathAppend (snoc)
open StockModelLocateExtend (locate walk start next)
open StockModelPlanHits (state child_of)
open StockSponsorSourceLocate (locatePR)
open StockIndexedSourcePRRoute (stateChildPR)
open StockIndexedSourcePRHeap (scopePR)
open StockModelReverseHeap (child)
variable {M : Type} [Ops M] [Model M]

/-- The two checked numerical paths through the same original source.
This relation is a conjunction of equations between PR terms, not
an existential unbounded execution witness. -/
structure At (cfg path heap p c w : M) : Prop where
  path_exact : at2 locatePR cfg path = state p c w
  heap_exact : at2 scopePR heap cfg = S (pairN c p)
  positive : heap ≠ Z

theorem seed (cfg : M) :
    At cfg Z O (nth cfg 1) (nth cfg 0) (pairN Z (at1 StockIndexedSourcePRRoofSeed.seedRoofPR cfg)) := by
  refine ⟨?_,StockModelScopeChild.root cfg,Equations.nz _⟩
  rw [locate]
  have q : StockModelPathAppend.len (Z : M) = Z := StockActualTable.length_zero
  rw [q]
  unfold walk at3 StockSponsorSourceLocate.walkLoop
  rw [Equations.recZ,Equations.proj]
  rfl

theorem child_exact {cfg path heap p c w : M} (own : At cfg path heap p c w)
    (a p' c' : M) (arm : a = Z ∨ a = O)
    (has : at2 stateChildPR (pairN c p) a = S (pairN c' p')) :
    At cfg (snoc path a) (child heap a) p' c'
      (at1 StockSponsorSourceRoofPR.afterPR (P (state p c w))) := by
  constructor
  · rw [next,own.path_exact,child_of _ _ _ _ _ _ has]
  · rw [StockModelScopeChild.exact cfg heap a arm own.positive,own.heap_exact,condS,predS,has]
  · intro e
    exact noSuccZ _ (e ▸ StockModelReverseHeap.child_later_address _ _ own.positive)

#print axioms seed
#print axioms child_exact
end Aperture.PRA.StockModelPathCustody
