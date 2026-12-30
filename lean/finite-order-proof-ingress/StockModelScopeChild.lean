import StockModelScopeHalves
import StockModelInferTableAt

/-! Actual numeric original scope follows the genuine earlier authored
parent at both heap children. Child success is computed, not supplied. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelScopeChild
open Bridge Code
open StockIndexedSourcePRHeap (scopeStep scopePR halves)
open StockIndexedSourcePRRoute (stateChildPR)
open StockIndexedUnifiedPRTable (priorPR)
open StockModelReverseHeap (child child_later_address)
open StockModelInferTableAt (rows result result_at earlier)
open StockActualTable (prior_model)
open StockModelScopeHalves (child0 child1)
open StockWordFields (field_model nth)
variable {M : Type} [Ops M] [Model M]

theorem root (cfg : M) : at2 scopePR O cfg = S (pairN (nth cfg 0) (nth cfg 1)) := by
  change result scopeStep cfg O = _
  rw [result_at]
  let a := push (O : M) (push (rows scopeStep cfg O) (push cfg Fin.elim0))
  have a0 : a 0 = O := rfl
  have a2 : a 2 = cfg := rfl
  change eval scopeStep a = _
  unfold scopeStep
  rw [chooseE,condNZ (show eval (.proj 0) a ≠ Z from by
    rw [Equations.proj,a0]; exact Equations.nz _)]
  rw [eqIfSame _ _ _ _ _ (by rw [Equations.proj,a0,incE,Equations.zero]; rfl),
    incE,pairE,field_model,field_model,Equations.proj,a2]

theorem exact (cfg j a : M) (yes : a = Z ∨ a = O) (live : j ≠ Z) :
    at2 scopePR (child j a) cfg =
      cond (at2 scopePR j cfg) Z (at2 stateChildPR (P (at2 scopePR j cfg)) a) := by
  let i := child j a
  have half : at1 halves i = pairN j a := by
    rcases yes with e|e
    · subst a
      exact child0 j
    · subst a
      exact child1 j
  have lower : S j ≤ₚ i := child_later_address j a live
  have nonzero : i ≠ Z := fun e => noSuccZ j (e ▸ lower)
  have gt1 : O <ₚ i := by
    have first : (O : M) ≤ₚ j := by
      rw [← pos live]
      exact leSucc (leZ _)
    exact leTrans (leSucc first) lower
  change result scopeStep cfg i = _
  rw [result_at]
  let v := push i (push (rows scopeStep cfg i) (push cfg Fin.elim0))
  have v0 : v 0 = i := rfl
  have v1 : v 1 = rows scopeStep cfg i := rfl
  let j' := one first (one halves (.proj 0 : PR 3))
  let a' := one second (one halves (.proj 0 : PR 3))
  have jj : eval j' v = j := by
    unfold j'
    rw [oneE,oneE,Equations.proj,v0,half,fE,fstPair]
  have aa : eval a' v = a := by
    unfold a'
    rw [oneE,oneE,Equations.proj,v0,half,gE,sndPair]
  let p := priorPR (.proj 0) j' (.proj 1)
  have pp : eval p v = at2 scopePR j cfg := by
    unfold p
    rw [prior_model,Equations.proj,Equations.proj,v0,v1,jj]
    exact earlier scopeStep cfg i j lower
  change eval scopeStep v = _
  unfold scopeStep
  rw [chooseE,condNZ (show eval (.proj 0) v ≠ Z from by rw [Equations.proj,v0]; exact nonzero)]
  rw [eqIfDiff _ _ _ _ _ (by rw [Equations.proj,v0,incE,Equations.zero]; exact (ltNe gt1).symm)]
  change eval (chooseZero p .zero (two stateChildPR (one pred p) a')) v = _
  rw [chooseE,pp,Equations.zero,twoE,oneE,pp,aa]
  rfl

#print axioms root
#print axioms exact
end Aperture.PRA.StockModelScopeChild
