import StockD4InferChildEquation
import StockD4InferStrict
import StockPAPRSyntaxConst

/-! Genuine EqRefl typed local inference for an arbitrary original
term word, across both Nat and set sorts. The lower scope remains
exact and no output/tree checker is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.StockModelSourceReflTerm
open Bridge StockSponsor.PRA
open Aperture.Code (two inc pair)
open StockIndexedSourcePRInferTheory (theoryPR strict right seqPR src3)
open StockIndexedSourcePRNumTransform (buildNode)
open StockIndexedSourcePRScope (testTag srcTag srcField levelPR)
open StockIndexedSourcePRTermCheck (allowed termHasPR)
open StockModelCutInferRow (input4)
open StockModelCutInference (seqM)
open StockD4LeafInfer (tag_eval)
open StockD4InferStrict (compare tag4)
open StockIndexedSourcePRInferAllHeads (localAll)
open StockSponsor.Static.Occurrence (inferAt)
open StockModelSourceGrammar (Parsed)
open StockLegacyInitGate (equalEval)
open StockStackGo (lit_eq)
open StockWordFields (push_model const_model)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def rule (s t : M) := node2M 26 s t
def singletonEq (s t : M) := seqM Z (consN (node3M 1 s t t) Z)
def fitSortPR : PR 2 := allowed (srcField (.proj 0) 0) (.proj 1)

theorem local_row (s t c l r : M) :
    eval localAll (input4 (rule s t) c l r) =
      if at2 fitSortPR (rule s t) c = O then
        if at3 termHasPR t s c = O then singletonEq s t else Z
      else Z := by
  let p := rule s t
  have hp : p ≠ Z := Equations.nz _
  have tg := tag4 p c l r 26 (by
    change Aperture.PRA.head (rule s t) = lit 26
    rw [rule,node2M,headCons]) hp
  change eval localAll (input4 p c l r) = _
  unfold localAll
  rw [compare _ 26 19 _ _ _ tg,ite_eq_right (by decide : ¬ (26 : Nat) < 19),
    compare _ 26 23 _ _ _ tg,ite_eq_right (by decide : ¬ (26 : Nat) < 23),
    twoE,Equations.proj,Equations.proj]
  let v := push p (push c Fin.elim0)
  have vp : v 0 = p := rfl
  have vc : v 1 = c := rfl
  change eval (theoryPR _ _) v = _
  have arm : eval (srcTag (.proj 0)) v = lit 26 := by
    change eval (StockIndexedSourcePRBounds.srcTag (.proj 0)) v = lit 26
    rw [tag_eval,Equations.proj,vp,StockD4SourceHeight.tag_head p hp]
    change Aperture.PRA.head (rule s t) = lit 26
    rw [rule,node2M,headCons]
  have fields (j : Nat) : eval (srcField (.proj 0) j) v = fieldM p (j+1) := by
    change eval (StockIndexedSourcePRBounds.srcField (.proj 0) j) v = _
    rw [StockD4SourceHeight.field_raw _ _ _ (by rw [Equations.proj,vp]; exact hp),Equations.proj,vp]
    have eq := StockWordFields.field_model (M:=M) (k:=1) (.proj 0) (j+1) (push p Fin.elim0)
    rw [fieldE,Equations.proj] at eq
    exact eq.symm
  have ha : eval (srcField (.proj 0) 0) v = s := by
    rw [fields]
    change fieldM (node2M 26 s t) 1 = _
    exact fieldM_node2_1 ..
  have hb : eval (srcField (.proj 0) 1) v = t := by
    rw [fields]
    change fieldM (node2M 26 s t) 2 = _
    exact fieldM_node2_2 ..
  unfold theoryPR testTag
  simp (config := {decide:=true}) only [equalEval,arm,const_model,lit_eq,ite_true,ite_false]
  simp only [strict,equalEval,incE,Equations.zero]
  simp only [threeE,ha,hb,Equations.proj,vc,right,seqPR,push_model,Equations.zero,
    src3,buildNode,incE,pairE,const_model] <;> rfl

theorem actual (s t c b : M) (parse : Parsed .proof (rule s t))
    (live : at1 inferAt.out.pr (pairN (rule s t) (pairN c b)) ≠ Z) :
    at1 inferAt.out.pr (pairN (rule s t) (pairN c b)) = singletonEq s t ∧
      at3 termHasPR t s c = O := by
  rw [StockD4InferChildEquation.source _ _ _ parse,local_row] at live ⊢
  by_cases sortOk : at2 fitSortPR (rule s t) c = O
  · rw [ite_eq_left sortOk] at live ⊢
    by_cases typed : at3 termHasPR t s c = O
    · rw [ite_eq_left typed]
      exact ⟨rfl,typed⟩
    · rw [ite_eq_right typed] at live
      exact False.elim (live rfl)
  · rw [ite_eq_right sortOk] at live
    exact False.elim (live rfl)

theorem sort (t s c : M) (nz : t ≠ Z) (typed : at3 termHasPR t s c = O) :
    (if fieldM t 0 = Z then Z else S (fieldM t 1)) = s := by
  let v := push t (push s (push c Fin.elim0))
  have v0 : v 0 = t := rfl
  have v1 : v 1 = s := rfl
  have tag : eval (srcTag (.proj 0)) v = fieldM t 0 := by
    change eval (StockIndexedSourcePRBounds.srcTag (.proj 0)) v = _
    rw [tag_eval,Equations.proj,v0,StockD4SourceHeight.tag_head t nz]
    conv => rhs; rw [← StockPairRaw.cons_eta t nz,fieldM_cons_zero]
  have word : eval (srcField (.proj 0) 0) v = fieldM t 1 := by
    change eval (StockIndexedSourcePRBounds.srcField (.proj 0) 0) v = _
    rw [StockD4SourceHeight.field_raw _ _ _ (by rw [Equations.proj,v0]; exact nz),
      Equations.proj,v0]
    have e := StockWordFields.field_model (M:=M) (k:=1) (.proj 0) 1 (push t Fin.elim0)
    rw [fieldE,Equations.proj] at e
    exact e.symm
  have lev : eval (levelPR (.proj 0)) v = (if fieldM t 0 = Z then Z else S (fieldM t 1)) := by
    unfold levelPR testTag
    rw [equalEval,tag,const_model,lit_zero,Equations.zero,incE,word]
  change eval termHasPR v = O at typed
  unfold termHasPR at typed
  rw [equalEval,lev,Equations.proj,v1] at typed
  by_cases ok : (if fieldM t 0 = Z then Z else S (fieldM t 1)) = s
  · exact ok
  · rw [ite_eq_right ok,Equations.zero] at typed
    exact False.elim (zeroNeOne typed)

#print axioms local_row
#print axioms actual
#print axioms sort
end Aperture.PRA.StockModelSourceReflTerm
