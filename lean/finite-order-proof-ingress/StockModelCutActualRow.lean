import StockModelCutInferRow
import StockModelPriorInvariant

/-! Actual Cut row of the historical context-indexed inference loop.
Only source path validity and bounds are premises; child outputs
are looked up from the already computed proper-earlier rows. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutActualRow
open Bridge Code
open StockModelCutSource (cutWord)
open StockModelSourceGrammar (Parsed)
open StockModelCutRoutes (real_children)
open StockModelCutInferRow (input4 wfBool actual_rule)
open StockModelCutInference (row seqM)
open StockModelReverseHeap (child order original_index)
open StockModelInferTableAt (rows result result_at child_word)
open StockRawFrameGo (fourEval)
open StockIndexedSourcePRInferRoot (inferenceStep childWord)
open StockIndexedSourcePRHeap (capPR scopePR)
open StockIndexedSourcePRRoute (stateChildPR)
variable {M : Type} [Ops M] [Model M]

def addr (cfg j : M) := order (at1 capPR cfg) j
def ancestor (cfg j a : M) := result inferenceStep cfg (addr cfg (child j a))

theorem exact (cfg j c A L R : M) (parse : Parsed .proof (cutWord A L R))
    (live : j ≠ Z) (fits : S j ≤ₚ at1 capPR cfg)
    (fL : S (child j Z) ≤ₚ at1 capPR cfg) (fR : S (child j O) ≤ₚ at1 capPR cfg)
    (scope : at2 scopePR j cfg = S (pairN c (cutWord A L R))) :
    result inferenceStep cfg (addr cfg j) =
      row (wfBool A c) A (ancestor cfg j Z) (ancestor cfg j O) := by
  let v := push (addr cfg j) (push (rows inferenceStep cfg (addr cfg j)) (push cfg Fin.elim0))
  have v0 : v 0 = addr cfg j := rfl
  have v1 : v 1 = rows inferenceStep cfg (addr cfg j) := rfl
  have v2 : v 2 = cfg := rfl
  let K : PR 3 := one capPR (.proj 2)
  let J : PR 3 := sub K (inc (.proj 0))
  let old : PR 3 := two scopePR J (.proj 2)
  have K_ : eval K v = at1 capPR cfg := by
    change eval (one capPR (.proj 2)) v = _
    rw [oneE,Equations.proj,v2]
  have J_ : eval J v = j := by
    change eval (sub K (inc (.proj 0))) v = _
    rw [subE,incE,K_,Equations.proj,v0]
    exact original_index _ _ fits
  have old_ : eval old v = S (pairN c (cutWord A L R)) := by
    change eval (two scopePR J (.proj 2)) v = _
    rw [twoE,J_,Equations.proj,v2,scope]
  have table_ : eval (.proj 1) v = rows inferenceStep cfg (eval (.proj 0) v) := by
    rw [Equations.proj,Equations.proj,v0,v1]
  have address_ : eval (.proj 0) v = order (eval K v) (eval J v) := by
    rw [Equations.proj,v0,K_,J_]
    rfl
  have kids := real_children A L R c parse
  have hp : eval (childWord (.proj 0) K J old (.proj 1) .zero) v = ancestor cfg j Z := by
    rw [child_word v cfg _ _ _ _ _ _ table_ address_ (by rw [J_]; exact live)
      (by rw [K_,J_,Equations.zero]; exact fL)
      (by rw [old_,predS,Equations.zero,kids.1]; exact Equations.nz _),
      K_,J_,Equations.zero]
    rfl
  have hq : eval (childWord (.proj 0) K J old (.proj 1) (inc .zero)) v = ancestor cfg j O := by
    rw [child_word v cfg _ _ _ _ _ _ table_ address_ (by rw [J_]; exact live)
      (by rw [K_,J_,incE,Equations.zero]; exact fR)
      (by rw [old_,predS,incE,Equations.zero]; exact (show at2 stateChildPR (pairN c (cutWord A L R)) O ≠ Z from
        fun e => Equations.nz _ (kids.2.symm.trans e))),
      K_,J_,incE,Equations.zero]
    rfl
  rw [result_at]
  change eval inferenceStep v = _
  change eval (chooseZero old .zero
    (StockIndexedSourcePRSubst.four StockIndexedSourcePRInferAllHeads.localAll
      (one second (one pred old)) (one first (one pred old))
      (childWord (.proj 0) K J old (.proj 1) .zero)
      (childWord (.proj 0) K J old (.proj 1) (inc .zero)))) v = _
  rw [chooseE,condNZ (show eval old v ≠ Z from fun e => Equations.nz _ (old_.symm.trans e)),
    fourEval,hp,hq,oneE,oneE,oneE,oneE,old_]
  change eval StockIndexedSourcePRInferAllHeads.localAll
    (input4 (G (P (S (pairN c (cutWord A L R))))) (F (P (S (pairN c (cutWord A L R)))))
      (ancestor cfg j Z) (ancestor cfg j O)) = _
  rw [predS,fstPair,sndPair,actual_rule]

#print axioms exact
end Aperture.PRA.StockModelCutActualRow
