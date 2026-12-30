import StockModelPathAppend
import StockModelStaticList2
import StockOriginalLaunchIngress

/-! The actual raw empty source context at any model-valued width.
Lookup, reverse and the nil-list flatten fold preserve the expected zeros. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelEmptyContext
open Bridge Code
open StockOriginalLaunchIngress (emptyCtx empty_zero empty_succ)
open StockModelPathAppend (drop drop_succ)
open StockModelStaticList2 (scan_step scan_idle rev_exact)
open StockSponsor.Graph.Numeric (scan rev cat)
open StockSponsor.Static (foldStep)
open StockPairRaw (head_zero tail_zero)
variable {M : Type} [Ops M] [Model M]

theorem head_ctx (n : M) : head (emptyCtx n) = Z := by
  rcases casesZS n with h|⟨m,h⟩
  · rw [h,empty_zero,head_zero]
  · rw [h,empty_succ,headCons]

theorem tail_ctx (n : M) : tail (emptyCtx n) = emptyCtx (P n) := by
  rcases casesZS n with h|⟨m,h⟩
  · rw [h,empty_zero,tail_zero,predZ,empty_zero]
  · rw [h,empty_succ,tailCons,predS]

theorem drop_ctx (n i : M) : drop i (emptyCtx n) = emptyCtx (n ⊖ₚ i) := by
  refine Model.induction (fun j => drop j (emptyCtx n) = emptyCtx (n ⊖ₚ j)) ?_ ?_ ?_ i
  · unfold drop run emptyCtx
    pra_matrix
  · rw [drop,runZ,subZ]
  · intro j h
    rw [drop_succ,h,tail_ctx,subS]

theorem value_ctx (n i : M) : StockModelPathAppend.value i (emptyCtx n) = Z := by
  rw [StockModelPathAppend.value,drop_ctx,head_ctx]

theorem width_bound (n : M) : n ≤ₚ emptyCtx n := by
  refine Model.induction (fun j => j ≤ₚ emptyCtx j) ?_ ?_ ?_ n
  · unfold LEq emptyCtx
    pra_matrix
  · rw [empty_zero]; exact leR _
  · intro j h
    rw [empty_succ]
    exact leTrans (leSucc h) (consGrows _ _)

theorem reversePrefix (n i : M) (room : i ≤ₚ n) :
    run scan i (pairN (emptyCtx n) Z) = pairN (emptyCtx (n ⊖ₚ i)) (emptyCtx i) := by
  refine Model.induction (fun j => j ≤ₚ n →
    run scan j (pairN (emptyCtx n) Z) = pairN (emptyCtx (n ⊖ₚ j)) (emptyCtx j)) ?_ ?_ ?_ i room
  · unfold run emptyCtx LEq
    pra_matrix
  · intro _
    rw [runZ,subZ,empty_zero]
  · intro j h fitting
    rw [runS,h (leTrans (leStep _) fitting)]
    have ne : n ⊖ₚ j ≠ Z := by
      intro eq
      exact notLT j (leTrans fitting (show n ≤ₚ j from eq))
    conv => lhs; arg 2; arg 1; rw [← pos ne,empty_succ]
    rw [scan_step,subS,empty_succ]

theorem reverse (n : M) : at2 rev (emptyCtx n) Z = emptyCtx n := by
  rw [rev_exact]
  have e := reversePrefix n n (leR _)
  rw [subSelf,empty_zero] at e
  rw [Aperture.PRA.pad e (scan_idle _) (width_bound n),sndPair]

theorem fold_nil_step (op : PR 1) (w : M) (h : at1 op (pairN (Z : M) Z) = Z) :
    at1 (foldStep op) (pairN (consN Z w) Z) = pairN w Z := by
  let v := push (pairN (consN (Z : M) w) Z) Fin.elim0
  have v0 : v 0 = pairN (consN Z w) Z := rfl
  change eval (foldStep op) v = _
  unfold foldStep Code.left Code.right
  simp only [pairE,oneE,headE,tailE,Equations.proj,v0,fE,gE,fstPair,sndPair,tailCons,headCons,h]

theorem flat_loop (op : PR 1) (n i : M) (h : at1 op (pairN (Z : M) Z) = Z) (room : i ≤ₚ n) :
    run (foldStep op) i (pairN (emptyCtx n) Z) = pairN (emptyCtx (n ⊖ₚ i)) Z := by
  refine Model.induction (fun j => j ≤ₚ n → run (foldStep op) j (pairN (emptyCtx n) Z) =
    pairN (emptyCtx (n ⊖ₚ j)) Z) ?_ ?_ ?_ i room
  · unfold run emptyCtx LEq
    pra_matrix
  · intro _
    rw [runZ,subZ]
  · intro j p fitting
    rw [runS,p (leTrans (leStep _) fitting)]
    have ne : n ⊖ₚ j ≠ Z := by
      intro eq
      exact notLT j (leTrans fitting (show n ≤ₚ j from eq))
    conv => lhs; arg 2; arg 1; rw [← pos ne,empty_succ]
    rw [fold_nil_step _ _ h,subS]

#print axioms value_ctx
#print axioms reverse
#print axioms flat_loop
end Aperture.PRA.StockModelEmptyContext
