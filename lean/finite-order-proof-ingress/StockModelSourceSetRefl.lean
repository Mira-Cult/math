import StockModelSourceVariableHas
import StockD4InferStrict
import StockPAPRSyntaxConst

/-! Actual original EqRefl set-variable row and its source type check,
on arbitrary model context and capture. No relation or Tree result
is inferred merely from the original inference success. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.StockModelSourceSetRefl
open Bridge StockSponsor.PRA
open Aperture.Code (two inc pair)
open StockIndexedSourcePRInferTheory (theoryPR strict right seqPR src3)
open StockIndexedSourcePRNumTransform (buildNode)
open StockIndexedSourcePRScope (testTag srcTag srcField)
open StockIndexedSourcePRTermCheck (allowed termHasPR)
open StockModelCutInferRow (input4)
open StockModelCutInference (seqM)
open StockD4LeafInfer (tag_eval arg_eval tagWord)
open StockD4InferStrict (compare tag4)
open StockIndexedSourcePRInferAllHeads (localAll)
open StockSponsor.Static.Occurrence (inferAt)
open StockModelSourceGrammar (Parsed)
open StockLegacyInitGate (equalEval)
open StockStackGo (lit_eq)
open StockWordFields (push_model const_model)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def varCode (s i : M) := node2M 1 s i
def rule (s i : M) := node2M 26 (S s) (varCode s i)
def singletonEq (s i : M) := seqM Z (consN (node3M 1 (S s) (varCode s i) (varCode s i)) Z)

def fitSortPR : PR 2 := allowed (srcField (.proj 0) 0) (.proj 1)

theorem local_row (s i c l r : M) :
    eval localAll (input4 (rule s i) c l r) =
      if at2 fitSortPR (rule s i) c = O then
        if at3 termHasPR (varCode s i) (S s) c = O then singletonEq s i else Z
      else Z := by
  let p := rule s i
  have hp : p ≠ Z := Equations.nz _
  have tg := tag4 p c l r 26 (by
    change Aperture.PRA.head (rule s i) = lit 26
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
    change Aperture.PRA.head (rule s i) = lit 26
    rw [rule,node2M,headCons]
  have fields (j : Nat) : eval (srcField (.proj 0) j) v = fieldM p (j+1) := by
    change eval (StockIndexedSourcePRBounds.srcField (.proj 0) j) v = _
    rw [StockD4SourceHeight.field_raw _ _ _ (by rw [Equations.proj,vp]; exact hp),Equations.proj,vp]
    have eq := StockWordFields.field_model (M:=M) (k:=1) (.proj 0) (j+1) (push p Fin.elim0)
    rw [fieldE,Equations.proj] at eq
    exact eq.symm
  have ha : eval (srcField (.proj 0) 0) v = S s := by
    rw [fields]
    change fieldM (node2M 26 (S s) (varCode s i)) 1 = _
    exact fieldM_node2_1 ..
  have hb : eval (srcField (.proj 0) 1) v = varCode s i := by
    rw [fields]
    change fieldM (node2M 26 (S s) (varCode s i)) 2 = _
    exact fieldM_node2_2 ..
  unfold theoryPR testTag
  simp (config := {decide:=true}) only [equalEval,arm,const_model,lit_eq,ite_true,ite_false]
  simp only [strict,equalEval,incE,Equations.zero]
  simp only [threeE,ha,hb,Equations.proj,vc,right,seqPR,push_model,Equations.zero,
    src3,buildNode,incE,pairE,const_model] <;> rfl

theorem actual (s i c b : M) (parse : Parsed .proof (rule s i))
    (live : at1 inferAt.out.pr (pairN (rule s i) (pairN c b)) ≠ Z) :
    at1 inferAt.out.pr (pairN (rule s i) (pairN c b)) = singletonEq s i ∧
      (S s <ₚ at1 StockIndexedUnifiedPRRawRoles.lenPR c ∧ i <ₚ valAtM (S s) c) := by
  rw [StockD4InferChildEquation.source _ _ _ parse,local_row] at live ⊢
  by_cases sortOk : at2 fitSortPR (rule s i) c = O
  · rw [ite_eq_left sortOk] at live ⊢
    by_cases typed : at3 termHasPR (varCode s i) (S s) c = O
    · rw [ite_eq_left typed]
      exact ⟨rfl,(StockModelSourceVariableHas.declared s i c).mp typed⟩
    · rw [ite_eq_right typed] at live
      exact False.elim (live rfl)
  · rw [ite_eq_right sortOk] at live
    exact False.elim (live rfl)

#print axioms local_row
#print axioms actual
end Aperture.PRA.StockModelSourceSetRefl
