import StockModelCutInferRow
import StockModelCutRootSequent
import StockModelScopeChild
import StockD4TermSortNominal
import StockModelEmptyGuardRoster

/-! Literal old Model-local inference for original source leaves Id/BotL.
The whole context-indexed inference machine genuinely reaches its source
row; formula validity and inference refusal are not assumed away. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4LeafInfer
open Bridge Code StockSponsor.PRA
open StockModelCutInferRow (input4)
open StockModelCutInference (seqM)
open StockLegacyInitGate (equalEval)
open StockStackGo (lit_eq)
open StockWordFields (const_model field_model nth)
open StockIndexedSourcePRBounds (srcTag srcField testTag matchGroup heightPR heightStep rootFuelPR)
open StockIndexedSourcePRHeap (capPR powerTwoPR scopePR)
open StockIndexedSourcePRInferRoot (wholeInfer inferenceStep)
open StockIndexedSourcePRInferAllHeads (localAll)
open StockIndexedSourcePRInferLocal (localPR wfGuard seqPR)
open StockIndexedSourcePRWell (wfPR)
open StockIndexedUnifiedPRArithmetic (field)
open StockIndexedUnifiedPRTableAt (appendAt)
open StockRawFrameGo (fourEval)
open StockModelEmptyGuardRoster (one_m two_m src_m)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def tagWord (p : M) : M := F (P p)
def firstArg (p : M) : M := fieldM (G (P p)) 0
def roh (p c : M) := consN c (consN p Z)
def botCode : Nat := Aperture.Tier.RigidLazyCompiler.SourceCodes.form Z3Source.Fm.bot
def single (a : M) := consN a Z

theorem tag_eval {k : Nat} (q : PR k) (v : Fin k → M) :
    eval (srcTag q) v = tagWord (eval q v) := by
  unfold srcTag
  rw [oneE,oneE,predE,fE]
  rfl

theorem arg_eval {k : Nat} (q : PR k) (v : Fin k → M) :
    eval (srcField q 0) v = firstArg (eval q v) := by
  unfold srcField
  rw [fieldE,oneE,oneE,gE,predE]
  rfl

theorem tags_miss (j : Nat) (xs : List Nat) (h : j ∉ xs) :
    at1 (StockIndexedSourcePRBounds.inTags xs) (lit j : M) = Z := by
  induction xs with
  | nil => rw [StockIndexedSourcePRBounds.inTags]; exact Equations.zero _
  | cons z zs ih =>
    let v := push (lit j : M) Fin.elim0
    have v0 : v 0 = (lit j : M) := rfl
    have h0 : j ≠ z := fun e => h (by rw [e]; exact List.mem_cons_self)
    have h1 : j ∉ zs := fun hd => h (.tail _ hd)
    change eval (StockIndexedSourcePRBounds.inTags (z::zs)) v = _
    rw [StockIndexedSourcePRBounds.inTags,equalEval,Equations.proj,v0,const_model,
      ite_eq_right (lit_ne h0)]
    exact ih h1

theorem four_actual {k : Nat} (u : PR 4) (a b c d : PR k) (v : Fin k → M) :
    eval (StockIndexedSourcePRInferTheory.four u a b c d) v =
      eval u (input4 (eval a v) (eval b v) (eval c v) (eval d v)) :=
  fourEval u a b c d v

theorem height_leaf (p : M) (j : Nat) (cases' : j = 0 ∨ j = 1) (h : tagWord p = lit j) :
    at1 heightPR p = O := by
  rw [heightPR,appendPR_eq]
  let v := push p (push (at1 (StockIndexedUnifiedPRTable.tablePR heightStep) p) Fin.elim0)
  have v0 : v 0 = p := rfl
  have t : eval (srcTag (.proj 0)) v = lit j := by rw [tag_eval,Equations.proj,v0,h]
  change eval heightStep v = _
  have q1 : at1 (StockIndexedSourcePRBounds.inTags [2,3,6,7,13,14,17,18]) (lit j : M) = Z := by
    rcases cases' with rfl|rfl <;> exact tags_miss _ _ (by decide)
  have q2 : at1 (StockIndexedSourcePRBounds.inTags [4,5,9,10,12]) (lit j : M) = Z := by
    rcases cases' with rfl|rfl <;> exact tags_miss _ _ (by decide)
  have q3 : at1 (StockIndexedSourcePRBounds.inTags [19,20,21,22]) (lit j : M) = Z := by
    rcases cases' with rfl|rfl <;> exact tags_miss _ _ (by decide)
  have q4 : at1 (StockIndexedSourcePRBounds.inTags [11,15,16]) (lit j : M) = Z := by
    rcases cases' with rfl|rfl <;> exact tags_miss _ _ (by decide)
  have nq : (lit j : M) ≠ lit 8 := by
    rcases cases' with rfl|rfl <;> exact lit_ne (by decide)
  unfold heightStep matchGroup testTag
  simp only [chooseE,oneE,t,q1,q2,q3,q4,condZ,equalEval,const_model,ite_eq_right nq,incE,Equations.zero]
  rfl

theorem id_local (p c L R : M) (h : tagWord p = lit 0) :
    eval localPR (input4 p c L R) =
      if at2 wfPR (firstArg p) c = O then seqM (single (firstArg p)) (single (firstArg p)) else Z := by
  let v := input4 p c L R
  have v0 : v 0 = p := rfl
  have v1 : v 1 = c := rfl
  have tg : eval (srcTag (.proj 0)) v = lit 0 := by rw [tag_eval,Equations.proj,v0,h]
  have tg' : eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit 0 := tg
  have ar : eval (StockIndexedSourcePRScope.srcField (.proj 0) 0) v = firstArg p := by
    change eval (srcField (.proj 0) 0) v = _
    rw [arg_eval,Equations.proj,v0]
  change eval localPR v = _
  unfold localPR
  simp only [StockIndexedSourcePRScope.testTag,equalEval,tg',const_model,ite_true]
  unfold wfGuard seqPR
  simp only [equalEval,twoE,ar,Equations.proj,v1,incE,Equations.zero,StockSponsor.PRA.pushE]
  rfl

theorem bot_local (p c L R : M) (h : tagWord p = lit 1) :
    eval localPR (input4 p c L R) = seqM (single (lit botCode)) Z := by
  let v := input4 p c L R
  have v0 : v 0 = p := rfl
  have tg : eval (srcTag (.proj 0)) v = lit 1 := by rw [tag_eval,Equations.proj,v0,h]
  have tg' : eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit 1 := tg
  change eval localPR v = _
  unfold localPR
  simp (config := {decide := true}) only [StockIndexedSourcePRScope.testTag,equalEval,tg',const_model,lit_eq,ite_true,ite_false,
    seqPR,StockSponsor.PRA.pushE,Equations.zero]
  rfl

theorem leaf_localAll (p c L R : M) (j : Nat) (cases' : j = 0 ∨ j = 1)
    (h : tagWord p = lit j) :
    eval localAll (input4 p c L R) = eval localPR (input4 p c L R) := by
  let v := input4 p c L R
  have v0 : v 0 = p := rfl
  have v1 : v 1 = c := rfl
  have v2 : v 2 = L := rfl
  have v3 : v 3 = R := rfl
  have t : eval (srcTag (.proj 0)) v = lit j := by rw [tag_eval,Equations.proj,v0,h]
  have hlow : (lit 19 : M) ⊖ₚ lit j ≠ Z := by
    rcases cases' with rfl|rfl
    · rw [StockSponsor.PRA.lit_zero,subZ]; exact Equations.nz _
    · have e : (lit 19 : M) ⊖ₚ lit 1 = lit 18 := by simp only [lit,subSS,subZ]
      rw [e]; exact Equations.nz _
  change eval localAll v = _
  unfold localAll
  rw [ltIf,chooseE,subE,const_model,t,condNZ hlow,four_actual,
    Equations.proj,Equations.proj,Equations.proj,Equations.proj,v0,v1,v2,v3]

theorem cap_leaf (p c : M) (j : Nat) (cases' : j = 0 ∨ j = 1) (h : tagWord p = lit j) :
    at1 capPR (roh p c) = S (S Z) := by
  rw [capPR,rootFuelPR,one_m,one_m,one_m,src_m]
  have v : at1 (field (.proj 0) 1) (roh p c) = nth (roh p c) 1 := by
    unfold at1
    rw [field_model,Equations.proj]
    rfl
  rw [v]
  have z : nth (roh p c) 1 = p := by simp only [roh,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  rw [z,height_leaf p j cases' h]
  change at1 StockD4TermSort.powTwo (S Z) = _
  rw [StockD4TermSortNominal.power_succ,StockD4TermSortNominal.power_zero]
  change S Z ⊕ₚ S Z = _
  rw [addS,addZ]

theorem root_row (p c : M) (j : Nat) (cases' : j = 0 ∨ j = 1) (h : tagWord p = lit j) :
    ∃ L R : M, at1 wholeInfer (roh p c) = eval localPR (input4 p c L R) := by
  let r := roh p c
  let v := push r Fin.elim0
  have v0 : v 0 = r := rfl
  have C : nth r 0 = c := headCons _ _
  have P0 : nth r 1 = p := by simp only [r,roh,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  have cap : at1 capPR r = S (S Z) := cap_leaf p c j cases' h
  suffices eq : at1 wholeInfer r = StockModelInferTableAt.result inferenceStep r Z by
    rw [eq,StockModelInferTableAt.result_at]
    let t := StockModelInferTableAt.rows inferenceStep r Z
    let u := push (Z : M) (push t (push r Fin.elim0))
    have u0 : u 0 = Z := rfl
    have u2 : u 2 = r := rfl
    change ∃ L R, eval inferenceStep u = _
    unfold inferenceStep
    have ar : eval (two scopePR (sub (one capPR (.proj 2)) (inc (.proj 0))) (.proj 2)) u =
        S (pairN c p) := by
      rw [twoE,subE,oneE,incE,Equations.proj,Equations.proj,u2,u0,cap,subSS,subZ]
      change at2 scopePR O r = _
      rw [StockModelScopeChild.root,C,P0]
    rw [chooseE,ar,condS,four_actual]
    simp only [oneE,ar,predE,predS,gE,fE,sndPair,fstPair]
    exact ⟨_,_,leaf_localAll p c _ _ j cases' h⟩
  change eval wholeInfer v = _
  unfold wholeInfer
  rw [twoE,oneE,oneE,oneE,Equations.proj,v0,cap,predE,predE,predS,predS]
  rfl

theorem id_actual (p c b : M) (h : tagWord p = lit 0)
    (valid : at1 StockSponsor.Static.Occurrence.inferAt.out.pr (pairN p (pairN c b)) ≠ Z) :
    at1 StockSponsor.Static.Occurrence.inferAt.out.pr (pairN p (pairN c b)) =
      seqM (single (firstArg p)) (single (firstArg p)) := by
  rw [StockModelCutRootSequent.infer_model] at valid ⊢
  obtain ⟨L,R,q⟩ := root_row p c 0 (.inl rfl) h
  change at1 wholeInfer (roh p c) ≠ Z at valid
  change at1 wholeInfer (roh p c) = _
  rw [q,id_local p c L R h] at valid ⊢
  by_cases a : at2 wfPR (firstArg p) c = O
  · rw [ite_eq_left a]
  · rw [ite_eq_right a] at valid
    exact False.elim (valid rfl)

theorem bot_actual (p c b : M) (h : tagWord p = lit 1) :
    at1 StockSponsor.Static.Occurrence.inferAt.out.pr (pairN p (pairN c b)) =
      seqM (single (lit botCode)) Z := by
  rw [StockModelCutRootSequent.infer_model]
  obtain ⟨L,R,q⟩ := root_row p c 1 (.inr rfl) h
  change at1 wholeInfer (roh p c) = _
  rw [q,bot_local p c L R h]

#print axioms root_row
#print axioms id_actual
#print axioms bot_actual
end Aperture.PRA.StockD4LeafInfer
