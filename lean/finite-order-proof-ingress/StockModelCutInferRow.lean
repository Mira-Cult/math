import StockModelCutRoutes
import StockModelCutInference
import StockPRARawFrameGo
import SourceProofTransport.Indexed.StockIndexedSourcePRInferAllHeads

/-! An actual original Cut tag selects the real local Cut inference
combiner in every model, using the exact original source pivot and the
two supplied earlier numeric results. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutInferRow
open Bridge Code
open StockWordFields (const_model)
open StockLegacyInitGate (equalEval)
open StockStackGo (lit_eq)
open StockModelCutSource (cutWord field_cut)
open StockModelCutRoutes (tag fld)
open StockModelCutInference (row)
open StockRawFrameGo (fourEval)
open StockIndexedSourcePRInferAllHeads (localAll)
open StockIndexedSourcePRInferLocal (wfGuard)
open StockIndexedSourcePRWell (wfPR)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def input4 (p c L R : M) := push p (push c (push L (push R Fin.elim0)))

noncomputable def wfBool (A c : M) : M := if at2 wfPR A c = O then O else Z

theorem local_rule (A pL pR c L R : M) :
    eval StockIndexedSourcePRInferLocal.localPR (input4 (cutWord A pL pR) c L R) =
      row (wfBool A c) A L R := by
  let v := input4 (cutWord A pL pR) c L R
  have v0 : v 0 = cutWord A pL pR := rfl
  have v1 : v 1 = c := rfl
  have v2 : v 2 = L := rfl
  have v3 : v 3 = R := rfl
  have h0 : eval (.proj 0) v = cutWord A pL pR := by rw [Equations.proj,v0]
  have tg := tag (.proj 0) v A pL pR h0
  have a : eval (StockIndexedSourcePRScope.srcField (.proj 0) 0) v = A := by
    change eval (StockIndexedSourcePRBounds.srcField (.proj 0) 0) v = A
    rw [fld _ _ _ _ _ _ h0]
    exact (field_cut A pL pR).1
  have tg' : eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit 8 := tg
  change eval StockIndexedSourcePRInferLocal.localPR v = _
  unfold StockIndexedSourcePRInferLocal.localPR
  simp (config := {decide := true}) only [StockIndexedSourcePRScope.testTag,equalEval,tg',const_model,
    lit_eq,ite_true,ite_false]
  rw [fourEval,a,Equations.proj,Equations.proj,v2,v3]
  have w : eval (wfGuard (.proj 1) (StockIndexedSourcePRScope.srcField (.proj 0) 0) (inc .zero)) v =
      wfBool A c := by
    unfold wfGuard wfBool
    rw [equalEval,twoE,a,Equations.proj,v1,incE,Equations.zero]
    change (if at2 wfPR A c = O then O else Z) = _
    rfl
  rw [w]
  rfl

theorem actual_rule (A pL pR c L R : M) :
    eval localAll (input4 (cutWord A pL pR) c L R) =
      row (wfBool A c) A L R := by
  let v := input4 (cutWord A pL pR) c L R
  have v0 : v 0 = cutWord A pL pR := rfl
  have v1 : v 1 = c := rfl
  have v2 : v 2 = L := rfl
  have v3 : v 3 = R := rfl
  have h0 : eval (.proj 0) v = cutWord A pL pR := by rw [Equations.proj,v0]
  have h := tag (.proj 0) v A pL pR h0
  have small : (lit 19 : M) ⊖ₚ lit 8 ≠ Z := by
    have e : (lit 19 : M) ⊖ₚ lit 8 = lit 11 := by simp only [lit,subSS,subZ]
    rw [e]
    exact Equations.nz (lit 10 : M)
  change eval localAll v = _
  unfold localAll
  rw [ltIf,chooseE,subE,const_model,h,condNZ small]
  change eval (StockIndexedSourcePRSubst.four StockIndexedSourcePRInferLocal.localPR
    (.proj 0) (.proj 1) (.proj 2) (.proj 3)) v = _
  rw [fourEval,Equations.proj,Equations.proj,Equations.proj,Equations.proj,v0,v1,v2,v3]
  exact local_rule A pL pR c L R

#print axioms actual_rule
end Aperture.PRA.StockModelCutInferRow
