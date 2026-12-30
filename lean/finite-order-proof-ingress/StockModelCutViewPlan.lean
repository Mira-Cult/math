import StockCutViewPlan
import StockModelReturnSym
import StockSponsorPRACoding

/-! Actual PR source-site Plan/canonical pull on legacy Cut child Views.
The guard checks immutable root and lexical roof bytes, not formula match. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutViewPlan
open Bridge Code
open StockCutViewPlan (viewPlanPR)
open StockSponsorOriginalImage (planAtPR)
open StockCutViewSlots (slotsPR)
open StockWordFields (nth field_model push_model const_model)
open StockModelReturnSym (caseAt node3_model)
open StockNextRows (n3 n3_fields withTwo_fields)
open StockStackScore (withOne withTwo node1_model node2_model)
open StockIndexedUnifiedPRArithmetic (field)
open StockSponsor.PRA (node2E)
variable {M : Type} [Ops M] [Model M]

def view (rootId F G path m : M) : M :=
  withTwo 34 F (n3 23 G (n3 136 rootId path G) m)

def planned (m book : M) : M :=
  withOne 7 (withTwo 11 (at1 slotsPR m) book)

theorem exact (cfg F G path m : M) :
    let found := at2 planAtPR cfg path
    at2 viewPlanPR cfg (view (nth cfg 1) F G path m) =
      cond found Z (planned m (P found)) := by
  let h := n3 136 (nth cfg 1) path G
  let b := n3 23 G h m
  let w := withTwo 34 F b
  let v := push cfg (push w Fin.elim0)
  have v0 : v 0 = cfg := rfl
  have v1 : v 1 = w := rfl
  let B := field (.proj 1 : PR 2) 2
  let H := field B 2
  let f := two planAtPR (.proj 0 : PR 2) (field H 2)
  have w0 : nth (eval (.proj 1 : PR 2) v) 0 = lit 34 := by
    rw [Equations.proj,v1,(withTwo_fields 34 F b).1]
  have b_ : eval B v = b := by
    unfold B
    rw [field_model,Equations.proj,v1,(withTwo_fields 34 F b).2.2]
  have h_ : eval H v = h := by
    unfold H
    rw [field_model,b_,(n3_fields 23 G h m).2.2.1]
  have b0 : nth (eval B v) 0 = lit 23 := by rw [b_,(n3_fields 23 G h m).1]
  have h0 : nth (eval H v) 0 = lit 136 := by rw [h_,(n3_fields 136 (nth cfg 1) path G).1]
  have rootEq : eval (field H 1) v = eval (field (.proj 0) 1) v := by
    rw [field_model H 1 v,field_model (.proj 0) 1 v,h_,(n3_fields 136 (nth cfg 1) path G).2.1,Equations.proj,v0]
  have roofEq : eval (field H 3) v = eval (field B 1) v := by
    rw [field_model H 3 v,field_model B 1 v,h_,b_,(n3_fields 136 (nth cfg 1) path G).2.2.2,(n3_fields 23 G h m).2.1]
  have f_ : eval f v = at2 planAtPR cfg path := by
    unfold f
    rw [twoE,Equations.proj,v0,field_model H 2 v,h_,(n3_fields 136 (nth cfg 1) path G).2.2.1]
  change eval viewPlanPR v = _
  unfold viewPlanPR
  simp only [caseAt _ _ _ _ _ _ w0,ite_true]
  change eval (StockIndexedUnifiedPRArithmetic.matchTag B 23 _ _) v = _
  simp only [caseAt _ _ _ _ _ _ b0,ite_true]
  change eval (StockIndexedUnifiedPRArithmetic.matchTag H 136 _ _) v = _
  simp only [caseAt _ _ _ _ _ _ h0,ite_true]
  rw [eqIfSame _ _ _ _ _ rootEq,eqIfSame _ _ _ _ _ roofEq]
  change eval (chooseZero f .zero (StockStackScore.node1 7
    (StockIndexedUnifiedPRPaintThin.node2 11 (one slotsPR (field B 3)) (one pred f)))) v = _
  rw [chooseE,Equations.zero,node1_model,node2_model,oneE,oneE,field_model B 3 v,b_,
    (n3_fields 23 G h m).2.2.2,f_]
  rfl

theorem funded (cfg F G path m book : M) (found : at2 planAtPR cfg path = S book) :
    at2 viewPlanPR cfg (view (nth cfg 1) F G path m) = planned m book := by
  rw [exact,found,condS,predS]

#print axioms funded
end Aperture.PRA.StockModelCutViewPlan
