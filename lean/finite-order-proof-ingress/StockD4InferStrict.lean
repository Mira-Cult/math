import StockD4InferChildEquation

/-! Success of actual old local inference requires every genuinely
selected logical child. The proof checks literal PR branches against
nonstandard model values, not a Lean option evaluator. -/
set_option warningAsError true
set_option autoImplicit false
namespace Aperture.PRA.StockD4InferStrict
open Bridge Code StockSponsor.PRA
open StockD4SourceHeight (chosen left right tag_head)
open StockModelCutInferRow (input4)
open StockIndexedSourcePRBounds (srcTag srcField testTag)
open StockIndexedUnifiedPRTableAt (three)
open StockModelInferTableAt (at_three)
open StockRawFrameGo (fourEval)
open StockWordFields (const_model)
open StockLegacyInitGate (equalEval)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem tag4 (p c L R : M) (j : Nat) (t : head p = lit j) (live : p ≠ Z) :
    eval (srcTag (PR.proj 0)) (input4 p c L R) = lit j := by
  rw [StockD4LeafInfer.tag_eval,Equations.proj]
  exact (tag_head p live).trans t

theorem natSub (a b : Nat) : (lit a : M) ⊖ₚ lit b = lit (a - b) := by
  induction b generalizing a with
  | zero => rw [Nat.sub_zero,show (lit 0 : M) = Z from rfl,subZ]
  | succ b ih =>
    cases a with
    | zero => rw [Nat.zero_sub,show (lit 0 : M) = Z from rfl,subZero]
    | succ a => rw [Nat.succ_sub_succ_eq_sub,StockSponsor.PRA.lit_succ,StockSponsor.PRA.lit_succ,subSS,ih]

theorem compare {k : Nat} (x : PR k) (i j : Nat) (yes no : PR k) (v : Fin k → M)
    (h : eval x v = lit i) :
    eval (ltIf x (StockIndexedUnifiedPRPaintThin.constant j) yes no) v = if i < j then eval yes v else eval no v := by
  rw [ltIf,chooseE,subE,const_model,h,natSub]
  by_cases fits : i < j
  · have e : j-i ≠ 0 := by omega
    have nz : (lit (j-i) : M) ≠ Z := lit_ne e
    rw [ite_eq_left fits,condNZ nz]
  · have e : j-i = 0 := by omega
    rw [ite_eq_right fits,e]
    exact condZ _ _

theorem plainShape (p c L R : M) (j : Nat) (t : head p = lit j) (nz : p ≠ Z) (lt : j < 19) :
    eval StockIndexedSourcePRInferAllHeads.localAll (input4 p c L R) =
    eval StockIndexedSourcePRInferLocal.localPR (input4 p c L R) := by
  unfold StockIndexedSourcePRInferAllHeads.localAll
  rw [compare _ j 19 _ _ _ (tag4 p c L R j t nz),ite_eq_left lt,StockD4LeafInfer.four_actual,
    Equations.proj,Equations.proj,Equations.proj,Equations.proj]
  rfl

theorem cond_same (a b : M) : cond a b b = b := by
  by_cases z : a = Z
  · rw [z,condZ]
  · rw [condNZ z]

theorem stopRead {k : Nat} (a b : PR k) (v : Fin k → M) (h : eval a v = Z) :
    eval (StockIndexedSourcePRInferLocal.orRefuse a b) v = Z := by
  rw [StockIndexedSourcePRInferLocal.orRefuse,chooseE,h,condZ,Equations.zero]

theorem stopBody {k : Nat} (a b : PR k) (v : Fin k → M) (h : eval b v = Z) :
    eval (StockIndexedSourcePRInferLocal.orRefuse a b) v = Z := by
  rw [StockIndexedSourcePRInferLocal.orRefuse,chooseE,h,Equations.zero,cond_same]

theorem stopWF {k : Nat} (a b d : PR k) (v : Fin k → M) (h : eval d v = Z) :
    eval (StockIndexedSourcePRInferLocal.wfGuard a b d) v = Z := by
  rw [StockIndexedSourcePRInferLocal.wfGuard,equalEval,h,Equations.zero,ite_self]

set_option linter.unusedSimpArgs false in
theorem allPlain (p c L R : M) (j : Nat) (t : head p = lit j) (nz : p ≠ Z) (lt : j < 19)
    (live : eval StockIndexedSourcePRInferAllHeads.localAll (input4 p c L R) ≠ Z) :
    (left j ≠ none → L ≠ Z) ∧ (right j ≠ none → R ≠ Z) := by
  rw [plainShape p c L R j t nz lt] at live
  let v := input4 p c L R
  have v2 : v 2 = L := rfl
  have v3 : v 3 = R := rfl
  have tg : eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit j := tag4 p c L R j t nz
  change eval StockIndexedSourcePRInferLocal.localPR v ≠ Z at live
  unfold StockIndexedSourcePRInferLocal.localPR at live
  have tags : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
  rcases tags with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp (config := {decide := true}) only [StockIndexedSourcePRScope.testTag,equalEval,tg,const_model,
      StockStackGo.lit_eq,ite_true,ite_false] at live <;>
    constructor <;> intro shape zeroAt
  all_goals
    first
    | exact shape rfl
    | have h0 : eval (PR.proj 2) v = Z := by rw [Equations.proj,v2]; exact zeroAt
      exact live (stopWF _ _ _ _ (stopRead _ _ _ h0))
    | have h0 : eval (PR.proj 2) v = Z := by rw [Equations.proj,v2]; exact zeroAt
      exact live (stopRead _ _ _ h0)
    | have h1 : eval (PR.proj 3) v = Z := by rw [Equations.proj,v3]; exact zeroAt
      exact live (stopBody _ _ _ (stopRead _ _ _ h1))
    | skip
  all_goals
    rw [fourEval] at live
    let m := eval (StockIndexedSourcePRInferLocal.wfGuard (.proj 1)
      (StockIndexedSourcePRScope.srcField (.proj 0) 0) (inc .zero)) v
    have bad := StockModelCutInference.model (M:=M) m
      (eval (StockIndexedSourcePRScope.srcField (.proj 0) 0) v) L R
    change StockModelCutInference.row m (eval (StockIndexedSourcePRScope.srcField (.proj 0) 0) v)
      (eval (.proj 2) v) (eval (.proj 3) v) ≠ Z at live
    rw [Equations.proj,Equations.proj,v2,v3,bad] at live
    apply live
    split <;> simp [zeroAt,condZ,cond_same]

theorem quantShape (p c L R : M) (j : Nat) (t : head p = lit j) (nz : p ≠ Z)
    (lo : 19 ≤ j) (hi : j < 23) :
    eval StockIndexedSourcePRInferAllHeads.localAll (input4 p c L R) =
    at3 (StockIndexedSourcePRInferQuant.quantPR StockIndexedSourcePRLift.seqLiftPR
      StockIndexedSourcePRSeqWell.seqWfPR StockIndexedSourcePRSubst.fullSubPR) p c L := by
  unfold StockIndexedSourcePRInferAllHeads.localAll
  rw [compare _ j 19 _ _ _ (tag4 p c L R j t nz),ite_eq_right (by omega : ¬ j < 19),
    compare _ j 23 _ _ _ (tag4 p c L R j t nz),ite_eq_left hi,at_three,
    Equations.proj,Equations.proj,Equations.proj]
  rfl

set_option linter.unusedSimpArgs false in
theorem allQuant (p c L R : M) (j : Nat) (t : head p = lit j) (nz : p ≠ Z)
    (lo : 19 ≤ j) (hi : j < 23)
    (live : eval StockIndexedSourcePRInferAllHeads.localAll (input4 p c L R) ≠ Z) :
    L ≠ Z := by
  rw [quantShape p c L R j t nz lo hi] at live
  intro z
  let v := push p (push c (push L Fin.elim0))
  have v0 : v 0 = p := rfl
  have v2 : v 2 = L := rfl
  have tg : eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit j := by
    change eval (srcTag (.proj 0)) v = lit j
    rw [StockD4LeafInfer.tag_eval,Equations.proj,v0,tag_head p nz,t]
  change eval (StockIndexedSourcePRInferQuant.quantPR _ _ _) v ≠ Z at live
  apply live
  unfold StockIndexedSourcePRInferQuant.quantPR
  have tags : j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 := by omega
  rcases tags with rfl|rfl|rfl|rfl <;>
    simp (config := {decide := true}) only [StockIndexedSourcePRScope.testTag,equalEval,tg,const_model,
      StockStackGo.lit_eq,ite_true,ite_false,StockIndexedSourcePRInferTheory.strict,
      chooseE,Equations.proj,v2,z,condZ,Equations.zero,ite_self]

#print axioms allPlain
#print axioms allQuant
theorem demanded (p c b a : M) (j : Nat) (bound : j < 29) (tag : head p = lit j)
    (parse : StockModelSourceGrammar.Parsed .proof p)
    (bit : a = Z ∨ a = O)
    (need : chosen j (if a = Z then false else true) ≠ none)
    (live : at1 StockSponsor.Static.Occurrence.inferAt.out.pr (pairN p (pairN c b)) ≠ Z) :
    at3 StockD4InferChildEquation.childTable p c a ≠ Z := by
  let L := at3 StockD4InferChildEquation.childTable p c Z
  let R := at3 StockD4InferChildEquation.childTable p c O
  have nz : p ≠ Z := fun e => StockModelSourceGrammar.cannot_zero (e ▸ parse)
  rw [StockD4InferChildEquation.source p c b parse] at live
  change eval StockIndexedSourcePRInferAllHeads.localAll (input4 p c L R) ≠ Z at live
  by_cases plain : j < 19
  · have h := allPlain p c L R j tag nz plain live
    rcases bit with e|e
    · rw [e,ite_eq_left rfl] at need
      rw [e]
      exact h.1 need
    · rw [e,ite_eq_right oneNeZero] at need
      rw [e]
      exact h.2 need
  · by_cases quant : j < 23
    · rcases bit with e|e
      · rw [e]; exact allQuant p c L R j tag nz (by omega) quant live
      · rw [e,ite_eq_right oneNeZero] at need
        have roster : j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 := by omega
        rcases roster with rfl|rfl|rfl|rfl <;> exact False.elim (need rfl)
    · have roster : j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 := by omega
      cases h : (if a = Z then false else true) <;> rw [h] at need <;> rcases roster with rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact False.elim (need rfl)

#print axioms demanded

end Aperture.PRA.StockD4InferStrict
