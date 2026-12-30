import StockSponsorPRADelayedSubFormula

/-!
**Search terms** · allL exR inference | original fullSubPR | witness typing
Adapt the localAll inversion of StockD4DelayedEigenInfer to witness
rules. Preserve the successful termHasPR check and the selected head.
-/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.Delayed.Witness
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


open StockIndexedSourcePRSubst (fullSubPR)
open StockIndexedSourcePRTermCheck (termHasPR)
open StockIndexedSourcePRInferQuant (pick suffix)
open StockModelInferTableAt (at_three)
open StockIndexedSourcePRInferTheory (four)

def tagOf (ex : Bool) := if ex then 21 else 19

def body (s a w : M) := eval fullSubPR (push a (push s (push Z (push w Fin.elim0))))

def top (ex : Bool) (s a l : M) :=
  if ex then seqM (nth l 0) (consN (node2M 8 s a) (Aperture.PRA.tail (nth l 1)))
  else seqM (consN (node2M 7 s a) (Aperture.PRA.tail (nth l 0))) (nth l 1)

def face (ex : Bool) (l : M) := if ex then nth l 1 else nth l 0

private theorem selectEq {k : Nat} (f g t : PR k) (v : Fin k → M)
    (live : eval (eqIf f g t .zero) v ≠ Z) :
    eval f v = eval g v ∧ eval (eqIf f g t .zero) v = eval t v := by
  rw [equalEval] at live ⊢
  by_cases h : eval f v = eval g v
  · exact ⟨h,ite_eq_left h⟩
  · exact False.elim (live ((ite_eq_right h).trans (Equations.zero _)))


private theorem strictHit {k : Nat} (f t : PR k) (v : Fin k → M)
    (live : eval (strict f t) v ≠ Z) :
    eval f v = O ∧ eval (strict f t) v = eval t v := by
  obtain ⟨a,b⟩ := selectEq f (inc .zero) t v live
  rw [incE,Equations.zero] at a
  exact ⟨a,b⟩

private theorem keep {k : Nat} (f t : PR k) (v : Fin k → M)
    (live : eval (chooseZero f .zero t) v ≠ Z) :
    eval f v ≠ Z ∧ eval (chooseZero f .zero t) v = eval t v :=
  read_body f t v live

private theorem four_eval {k : Nat} (u : PR 4) (f g h j : PR k) (a : Fin k → M) :
    eval (four u f g h j) a =
      eval u (push (eval f a) (push (eval g a) (push (eval h a) (push (eval j a) Fin.elim0)))) :=
  StockRawFrameGo.fourEval ..

private theorem pick_eval {k : Nat} (q : PR k) (v : Fin k → M) :
    eval (pick q) v = Aperture.PRA.head (eval q v) := read_head ..
private theorem suffix_eval {k : Nat} (q : PR k) (v : Fin k → M) :
    eval (suffix q) v = Aperture.PRA.tail (eval q v) := read_tail ..

theorem infer_witness (p c l r : M) (ex : Bool)
    (tag : Aperture.PRA.head p = lit (tagOf ex)) (nz : p ≠ Z)
    (live : eval StockIndexedSourcePRInferAllHeads.localAll (input4 p c l r) ≠ Z) :
    let s := nth p 1
    let A := nth p 2
    let w := nth p 3
    eval StockIndexedSourcePRInferAllHeads.localAll (input4 p c l r) = top ex s A l ∧
      at3 termHasPR w s c = O ∧
      face ex l = consN (body s A w) (Aperture.PRA.tail (face ex l)) := by
  intro s A w
  have lo : 19 ≤ tagOf ex := by cases ex <;> decide
  have hi : tagOf ex < 23 := by cases ex <;> decide
  have actual := StockD4InferStrict.quantShape p c l r _ tag nz lo hi
  rw [actual] at live ⊢
  let v := push p (push c (push l Fin.elim0))
  have v0 : v 0 = p := rfl
  have v1 : v 1 = c := rfl
  have v2 : v 2 = l := rfl
  have tg : eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit (tagOf ex) := by
    change eval (StockIndexedSourcePRBounds.srcTag (.proj 0)) v = _
    rw [StockD4LeafInfer.tag_eval,Equations.proj,v0,StockD4SourceHeight.tag_head p nz,tag]
  have operand (j : Nat) :
      eval (StockIndexedSourcePRScope.srcField (.proj 0) j) v = nth p (j+1) := by
    change eval (StockIndexedSourcePRBounds.srcField (.proj 0) j) v = _
    have nonzero : eval (PR.proj 0) v ≠ Z := by rw [Equations.proj,v0]; exact nz
    rw [StockD4SourceHeight.field_raw _ _ _ nonzero,Equations.proj,v0]
  change eval (quantPR _ _ _) v ≠ Z at live
  change eval (quantPR _ _ _) v = top ex s A l ∧ _
  cases ex <;>
    (first
      | change eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit 19 at tg
      | change eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit 21 at tg) <;>
    unfold quantPR at live ⊢ <;>
    simp (config := {decide := true}) only [testTag,equalEval,tg,const_model,
      StockStackGo.lit_eq,ite_false,ite_true] at live ⊢
  all_goals
    have q := (strictHit _ _ _ live).2
    rw [q] at live ⊢
    have q := (strictHit _ _ _ live).2
    rw [q] at live ⊢
    obtain ⟨typed,h3⟩ := strictHit _ _ _ live
    rw [h3] at live ⊢
    have q := (keep _ _ _ live).2
    rw [q] at live ⊢
    obtain ⟨nonempty,h5⟩ := keep _ _ _ live
    rw [h5] at live ⊢
    obtain ⟨selected,h6⟩ := selectEq _ _ _ _ live
    rw [h6]
    simp only [top,face,ite_false,ite_true,seqPR,push_model,src2,buildNode,incE,pairE,
      const_model,field_model,at_three,four_eval,pick_eval,suffix_eval,Equations.proj,v1,v2,
      Equations.zero,operand] at selected typed nonempty ⊢
    refine ⟨rfl,typed,?_⟩
    rw [← show Aperture.PRA.head _ = body s A w from selected]
    exact (StockPairRaw.cons_eta _ nonempty).symm

#print axioms infer_witness
end StockSponsor.PRA.Delayed.Witness
