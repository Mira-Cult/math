import StockCutViewSlots
import StockModelReturnSym

/-! Ordered numerical selector extraction over two exact signed Read
records. No projection is selected by formula text or a replayed search. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutViewSlots
open Bridge Code
open StockCutViewSlots (slotsPR)
open StockWordFields (field_model push_model)
open StockModelReturnSym (caseAt)
open StockNextRows (n3 n3_fields withTwo_fields)
open StockStackScore (withTwo)
open StockActualTable (result result_at rows prior_exact)
open StockIndexedUnifiedPRArithmetic (field)
variable {M : Type} [Ops M] [Model M]

theorem zero : at1 slotsPR (Z : M) = Z := by
  change result StockCutViewSlots.step Z = Z
  rw [result_at]
  let v := push (Z : M) (push (rows StockCutViewSlots.step Z) Fin.elim0)
  have h : StockWordFields.nth (eval (.proj 0 : PR 2) v) 0 = lit 0 := by
    rw [Equations.proj]
    change StockWordFields.nth Z 0 = _
    unfold StockWordFields.nth StockWordFields.tailN
    exact StockPairRaw.head_zero
  change eval StockCutViewSlots.step v = _
  unfold StockCutViewSlots.step
  simp (config := {decide := true}) only [caseAt _ _ _ _ _ _ h,Equations.zero,ite_false]

theorem cons (i role sign rest : M) :
    at1 slotsPR (withTwo 21 (n3 20 i role sign) rest) =
      consN i (at1 slotsPR rest) := by
  let p := n3 20 i role sign
  let w := withTwo 21 p rest
  let v := push w (push (rows StockCutViewSlots.step w) Fin.elim0)
  have v0 : v 0 = w := rfl
  have v1 : v 1 = rows StockCutViewSlots.step w := rfl
  have headW : StockWordFields.nth (eval (.proj 0 : PR 2) v) 0 = lit 21 := by
    rw [Equations.proj,v0,(withTwo_fields 21 p rest).1]
  have rowP : eval (field (.proj 0) 1) v = p := by
    rw [field_model,Equations.proj,v0,(withTwo_fields 21 p rest).2.1]
  have rowRest : eval (field (.proj 0) 2) v = rest := by
    rw [field_model,Equations.proj,v0,(withTwo_fields 21 p rest).2.2]
  have cs : eval (.proj 1) v = rows StockCutViewSlots.step (eval (.proj 0) v) := by
    rw [Equations.proj,Equations.proj,v0,v1]
  have lt : S (eval (field (.proj 0) 2) v) ≤ₚ eval (.proj 0) v := by
    rw [rowRest,Equations.proj,v0]
    change S rest ≤ₚ consN (lit 21) (consN p (consN rest Z))
    have smaller : rest ≤ₚ pairN rest Z := leTrans (leParts _ _) (StockPairRaw.pair_large _ _)
    exact leTrans (leSucc smaller)
      (leTrans (leStep _) (leTrans (consGrows _ _) (leTrans (leStep _) (consGrows _ _))))
  have recu := prior_exact StockCutViewSlots.step (.proj 0) (field (.proj 0) 2) (.proj 1) v cs lt
  rw [rowRest] at recu
  change result StockCutViewSlots.step w = _
  rw [result_at]
  change eval StockCutViewSlots.step v = _
  unfold StockCutViewSlots.step
  simp only [caseAt _ _ _ _ _ _ headW,ite_true]
  rw [push_model,field_model,rowP,(n3_fields 20 i role sign).2.1,recu]
  rfl

@[simp] theorem two (l a r b : M) :
    at1 slotsPR (withTwo 21 (n3 20 Z l a) (withTwo 21 (n3 20 O r b) Z)) =
      consN Z (consN O Z) := by rw [cons,cons,zero]

#print axioms two
end Aperture.PRA.StockModelCutViewSlots
