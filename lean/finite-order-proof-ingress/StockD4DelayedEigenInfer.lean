import StockD4InferStrict

/-! Exact numerical source-inference inversion for the two actual
eigen rules. The entered sequent uses the source's true lifted side
sequent, not a substituted or merely same-printed previous header. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.Delayed.Eigen
open Aperture.Bridge (PR)
open Aperture.Code
open Aperture.PRA
open StockModelCutInferRow (input4)
open StockModelCutInference (seqM)
open StockWordFields (nth field_model push_model const_model)
open StockLegacyInitGate (equalEval)
open StockIndexedSourcePRScope (srcTag srcField testTag)
open StockIndexedSourcePRLift (seqLiftPR)
open StockIndexedSourcePRInferTheory (strict seqPR)
open StockIndexedSourcePRInferQuant (quantPR)
open StockIndexedSourcePRNumTransform (src2 buildNode)
open StockIndexedSourcePRInferLocal (fCons)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

def sourceTag (ex : Bool) : Nat := if ex then 22 else 20
def eigTop (ex : Bool) (s a q : M) : M :=
  if ex then seqM (consN (node2M 8 s a) (nth q 0)) (nth q 1)
  else seqM (nth q 0) (consN (node2M 7 s a) (nth q 1))
def eigBelow (ex : Bool) (s a q : M) : M :=
  let L := at2 seqLiftPR q s
  if ex then seqM (consN a (nth L 0)) (nth L 1)
  else seqM (nth L 0) (consN a (nth L 1))

private theorem selectEq {k : Nat} (f g t : PR k) (v : Fin k → M)
    (live : eval (eqIf f g t .zero) v ≠ Z) :
    eval f v = eval g v ∧ eval (eqIf f g t .zero) v = eval t v := by
  rw [equalEval] at live ⊢
  by_cases h : eval f v = eval g v
  · exact ⟨h,ite_eq_left h⟩
  · exact False.elim (live ((ite_eq_right h).trans (Equations.zero _)))

private theorem fromStrict {k : Nat} (f t : PR k) (v : Fin k → M)
    (live : eval (strict f t) v ≠ Z) :
    eval (strict f t) v = eval t v :=
  (selectEq f (inc .zero) t v live).2

private theorem fromChild {k : Nat} (f t : PR k) (v : Fin k → M)
    (live : eval (chooseZero f .zero t) v ≠ Z) :
    eval (chooseZero f .zero t) v = eval t v := by
  rw [chooseE] at live ⊢
  by_cases h : eval f v = Z
  · rw [h,condZ,Equations.zero] at live
    exact False.elim (live rfl)
  · rw [condNZ h]

theorem infer_eigen (p c l r : M) (ex : Bool)
    (tag : Aperture.PRA.head p = lit (sourceTag ex)) (nz : p ≠ Z)
    (live : eval StockIndexedSourcePRInferAllHeads.localAll (input4 p c l r) ≠ Z) :
    let s := nth p 1
    let A := nth p 2
    let Q := nth p 3
    eval StockIndexedSourcePRInferAllHeads.localAll (input4 p c l r) = eigTop ex s A Q ∧
      l = eigBelow ex s A Q := by
  intro s A Q
  have lo : 19 ≤ sourceTag ex := by cases ex <;> decide
  have hi : sourceTag ex < 23 := by cases ex <;> decide
  have actual := StockD4InferStrict.quantShape p c l r _ tag nz lo hi
  rw [actual] at live ⊢
  let v := push p (push c (push l Fin.elim0))
  have v0 : v 0 = p := rfl
  have v2 : v 2 = l := rfl
  have tg : eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit (sourceTag ex) := by
    change eval (StockIndexedSourcePRBounds.srcTag (.proj 0)) v = _
    rw [StockD4LeafInfer.tag_eval,Equations.proj,v0,StockD4SourceHeight.tag_head p nz,tag]
  have operand (j : Nat) :
      eval (StockIndexedSourcePRScope.srcField (.proj 0) j) v = nth p (j+1) := by
    change eval (StockIndexedSourcePRBounds.srcField (.proj 0) j) v = _
    have nonzero : eval (PR.proj 0) v ≠ Z := by rw [Equations.proj,v0]; exact nz
    rw [StockD4SourceHeight.field_raw _ _ _ nonzero,Equations.proj,v0]
  change eval (quantPR _ _ _) v ≠ Z at live
  change eval (quantPR _ _ _) v = eigTop ex s A Q ∧ l = eigBelow ex s A Q
  cases ex <;>
    (first
      | change eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit 20 at tg
      | change eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit 22 at tg) <;>
    unfold quantPR at live ⊢ <;>
    simp (config := {decide := true}) only [testTag,equalEval,tg,const_model,
      StockStackGo.lit_eq,ite_false,ite_true] at live ⊢
  all_goals
    have step1 := fromStrict _ _ _ live
    rw [step1] at live ⊢
    have step2 := fromStrict _ _ _ live
    rw [step2] at live ⊢
    have step3 := fromStrict _ _ _ live
    rw [step3] at live ⊢
    have step4 := fromChild _ _ _ live
    rw [step4] at live ⊢
    have expected := selectEq _ _ _ _ live
    rw [expected.2]
    simp only [eigTop,eigBelow,ite_false,ite_true,seqPR,push_model,src2,buildNode,fCons,incE,pairE,
      const_model,field_model,twoE,Equations.proj,v2,Equations.zero,operand] at expected ⊢
    exact ⟨rfl,expected.1⟩

#print axioms infer_eigen
end StockSponsor.PRA.Delayed.Eigen
