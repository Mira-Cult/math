import StockSponsorPRADelayedMatrixInduction
import StockModelSourceReflTerm
/-!
**Search terms** · EqSubst | tag 27 | strict local inference | signed substitution payload

Apply the field calculation of StockModelSourceReflTerm.local_row to
both operands and retain the source matrix well-formedness check.
-/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture Aperture.PRA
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


open StockIndexedSourcePRSubst (fullSubPR)
open StockIndexedSourcePRWell (wfPR)
open StockModelSourceReflTerm (fitSortPR)

def rule (s a b f : M) := node4M 27 s a b f
def instanceAt (s t f : M) := eval fullSubPR (input4 f s Z t)
def result (s a b f : M) := seqM (consN (node3M 1 s a b) (consN (instanceAt s a f) Z))
    (consN (instanceAt s b f) Z)
def context (c s : M) := at1 StockIndexedSourcePRContext.pushPR (pairN c s)

theorem local_row (s a b f c l r : M) :
    eval localAll (input4 (rule s a b f) c l r) =
      if at2 fitSortPR (rule s a b f) c = O then
        if at3 termHasPR a s c = O then
          if at3 termHasPR b s c = O then
            if at2 wfPR f (context c s) = O then result s a b f else Z
          else Z
        else Z
      else Z := by
  let p := rule s a b f
  have hp : p ≠ Z := Equations.nz _
  have tg := tag4 p c l r 27 (by
    change Aperture.PRA.head (rule s a b f) = lit 27
    rw [rule,node4M,headCons]) hp
  change eval localAll (input4 p c l r) = _
  unfold localAll
  rw [compare _ 27 19 _ _ _ tg,ite_eq_right (by decide : ¬ (27 : Nat) < 19),
    compare _ 27 23 _ _ _ tg,ite_eq_right (by decide : ¬ (27 : Nat) < 23),
    twoE,Equations.proj,Equations.proj]
  let v := push p (push c Fin.elim0)
  have vp : v 0 = p := rfl
  have vc : v 1 = c := rfl
  change eval (theoryPR _ _) v = _
  have arm : eval (srcTag (.proj 0)) v = lit 27 := by
    change eval (StockIndexedSourcePRBounds.srcTag (.proj 0)) v = lit 27
    rw [tag_eval,Equations.proj,vp,StockD4SourceHeight.tag_head p hp]
    change Aperture.PRA.head (rule s a b f) = lit 27
    rw [rule,node4M,headCons]
  have fields (j : Nat) : eval (srcField (.proj 0) j) v = fieldM p (j+1) := by
    change eval (StockIndexedSourcePRBounds.srcField (.proj 0) j) v = _
    rw [StockD4SourceHeight.field_raw _ _ _ (by rw [Equations.proj,vp]; exact hp),Equations.proj,vp]
    have eq := StockWordFields.field_model (M:=M) (k:=1) (.proj 0) (j+1) (push p Fin.elim0)
    rw [fieldE,Equations.proj] at eq
    exact eq.symm

  have hs : eval (srcField (.proj 0) 0) v = s := by
    rw [fields]
    change fieldM (node4M 27 s a b f) 1 = _
    exact fieldM_node4_1 ..
  have ha : eval (srcField (.proj 0) 1) v = a := by
    rw [fields]
    change fieldM (node4M 27 s a b f) 2 = _
    exact fieldM_node4_2 ..
  have hb : eval (srcField (.proj 0) 2) v = b := by
    rw [fields]
    change fieldM (node4M 27 s a b f) 3 = _
    exact fieldM_node4_3 ..
  have hf : eval (srcField (.proj 0) 3) v = f := by
    rw [fields]
    change fieldM (node4M 27 s a b f) 4 = _
    exact fieldM_node4_4 ..
  unfold theoryPR testTag
  simp (config := {decide:=true}) only [equalEval,arm,const_model,lit_eq,ite_true,ite_false]
  simp only [strict,equalEval,incE,Equations.zero]
  simp only [threeE,StockD4LeafInfer.four_actual,oneE,twoE,hs,ha,hb,hf,Equations.proj,vc,right,seqPR,push_model,Equations.zero,
    src3,buildNode,incE,pairE,const_model] <;> rfl


theorem actual (s a b f c d : M) (parse : Parsed .proof (rule s a b f))
    (live : at1 inferAt.out.pr (pairN (rule s a b f) (pairN c d)) ≠ Z) :
    at1 inferAt.out.pr (pairN (rule s a b f) (pairN c d)) = result s a b f ∧
      at3 termHasPR a s c = O ∧ at3 termHasPR b s c = O ∧ at2 wfPR f (context c s) = O := by
  rw [StockD4InferChildEquation.source _ _ _ parse,local_row] at live ⊢
  split at live
  case isFalse => exact False.elim (live rfl)
  split at live
  case isFalse => exact False.elim (live rfl)
  split at live
  case isFalse => exact False.elim (live rfl)
  split at live
  case isFalse => exact False.elim (live rfl)
  simp_all only [ite_true,and_self]

open StockModelSourceGrammar (original_proof_case)
open StockSponsorSourceWordCheck (clauses Slot)

private theorem catalogue :
    (clauses .proof).all (fun r => decide (r.1 = 27 →
      r.2 = [Slot.scalar,Slot.child .term,Slot.child .term,Slot.child .formula])) = true := by
  decide

theorem payload (p : M) (h : Parsed .proof p) (tag : Aperture.PRA.head p = lit 27) :
    ∃ s a b f : M, p = rule s a b f ∧ Parsed .term a ∧ Parsed .term b ∧ Parsed .formula f := by
  obtain ⟨j,ls,xs,mem,len,shape,hp⟩ := original_proof_case p h
  have eq : j = 27 := StockStackGo.lit_eq.mp (by rw [shape,headCons] at tag; exact tag)
  have only := of_decide_eq_true ((List.all_eq_true.mp catalogue) _ mem) eq
  subst j
  change ls = _ at only
  subst ls
  have four : ∃ s a b f, xs = [s,a,b,f] := by
    cases xs with
    | nil => simp at len
    | cons s xs =>
      cases xs with
      | nil => simp at len
      | cons a xs =>
        cases xs with
        | nil => simp at len
        | cons b xs =>
          have ⟨f,e⟩ := List.length_eq_one_iff.mp (show xs.length = 1 by simpa using len)
          exact ⟨s,a,b,f,by rw [e]⟩
  obtain ⟨s,a,b,f,rfl⟩ := four
  refine ⟨s,a,b,f,shape,?_⟩
  have u := hp.2.1
  have v := hp.2.2.1
  have w := hp.2.2.2.1
  let t := consN s (consN a (consN b (consN f Z)))
  change Parsed .term (StockWordFields.nth t 1) at u
  change Parsed .term (StockWordFields.nth t 2) at v
  change Parsed .formula (StockWordFields.nth t 3) at w
  simpa only [t,StockWordFields.nth,StockWordFields.tailN,tailCons,headCons] using And.intro u (And.intro v w)

#print axioms actual
#print axioms payload
end StockSponsor.PRA.Delayed.Covariance
