import StockModelCutScope

/-! Actual generic local inference row over the original heap.
Both child flags are queried from the historical ascending scope table;
invalid arms deliver zero. Covers arities zero, one and two uniformly. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelSourceRows
open Bridge Code
open StockModelReverseHeap (child order original_index)
open StockModelInferTableAt (rows result result_at child_word)
open StockIndexedSourcePRInferRoot (inferenceStep childWord)
open StockIndexedSourcePRInferAllHeads (localAll)
open StockIndexedSourcePRHeap (capPR scopePR)
open StockIndexedSourcePRRoute (stateChildPR)
open StockModelCutInferRow (input4)
open StockRawFrameGo (fourEval)
variable {M : Type} [Ops M] [Model M]

def addr (cfg j : M) := order (at1 capPR cfg) j

def arm (cfg j c p a : M) :=
  cond (at2 stateChildPR (pairN c p) a) Z
    (result inferenceStep cfg (addr cfg (child j a)))

theorem absent (cfg j : M) (fits : S j ≤ₚ at1 capPR cfg)
    (scope : at2 scopePR j cfg = Z) : result inferenceStep cfg (addr cfg j) = Z := by
  rw [result_at]
  let v := push (addr cfg j) (push (rows inferenceStep cfg (addr cfg j)) (push cfg Fin.elim0))
  have v0 : v 0 = addr cfg j := rfl
  have v2 : v 2 = cfg := rfl
  change eval inferenceStep v = _
  unfold inferenceStep
  rw [chooseE,twoE,subE,oneE,incE,Equations.proj,Equations.proj,v0,v2,Equations.zero]
  change cond (at2 scopePR (at1 capPR cfg ⊖ₚ S (addr cfg j)) cfg) Z _ = Z
  rw [addr,original_index _ _ fits,scope,condZ]

theorem exact (cfg j c p : M) (live : j ≠ Z) (fits : S j ≤ₚ at1 capPR cfg)
    (scope : at2 scopePR j cfg = S (pairN c p))
    (cap : ∀ a : M, a = Z ∨ a = O →
      at2 stateChildPR (pairN c p) a ≠ Z → S (child j a) ≤ₚ at1 capPR cfg) :
    result inferenceStep cfg (addr cfg j) =
      eval localAll (input4 p c (arm cfg j c p Z) (arm cfg j c p O)) := by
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
  have old_ : eval old v = S (pairN c p) := by
    change eval (two scopePR J (.proj 2)) v = _
    rw [twoE,J_,Equations.proj,v2,scope]
  have table_ : eval (.proj 1) v = rows inferenceStep cfg (eval (.proj 0) v) := by
    rw [Equations.proj,Equations.proj,v0,v1]
  have address_ : eval (.proj 0) v = order (eval K v) (eval J v) := by
    rw [Equations.proj,v0,K_,J_]
    rfl
  have operand (a : PR 3) (casesA : eval a v = Z ∨ eval a v = O) :
      eval (childWord (.proj 0) K J old (.proj 1) a) v = arm cfg j c p (eval a v) := by
    by_cases yes : at2 stateChildPR (pairN c p) (eval a v) = Z
    · unfold childWord arm
      rw [chooseE,twoE,oneE,old_]
      change cond (at2 stateChildPR (P (S (pairN c p))) (eval a v)) _ _ = _
      rw [predS,yes,condZ,condZ,Equations.zero]
    · rw [child_word v cfg _ _ _ _ _ _ table_ address_
        (by rw [J_]; exact live) (by rw [K_,J_]; exact cap _ casesA yes)
        (by rw [old_,predS]; exact yes),K_,J_]
      unfold arm addr
      rw [condNZ yes]
  have hp := operand .zero (.inl (Equations.zero _))
  have hq := operand (inc .zero) (.inr (by rw [incE,Equations.zero]; rfl))
  rw [result_at]
  change eval inferenceStep v = _
  change eval (chooseZero old .zero
    (StockIndexedSourcePRSubst.four localAll (one second (one pred old)) (one first (one pred old))
      (childWord (.proj 0) K J old (.proj 1) .zero)
      (childWord (.proj 0) K J old (.proj 1) (inc .zero)))) v = _
  rw [chooseE,condNZ (show eval old v ≠ Z from fun e => Equations.nz _ (old_.symm.trans e)),
    fourEval,hp,hq,oneE,oneE,oneE,oneE,old_,Equations.zero,incE,Equations.zero]
  change eval localAll (input4 (G (P (S (pairN c p)))) (F (P (S (pairN c p))))
       (arm cfg j c p Z) (arm cfg j c p O)) = _
  rw [predS,fstPair,sndPair]

#print axioms absent
#print axioms exact
end Aperture.PRA.StockModelSourceRows
