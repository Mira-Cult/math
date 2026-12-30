import StockPRAActualTable
import StockSponsorPRAResidual

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockOriginalLaunchIngress
open Bridge Code
open StockWordFields (push_model field_model const_model)
open StockIndexedSourcePRSupportRoot (supportRoot levelPR)
open StockIndexedSourcePRSupportFormula (maxN)
open StockIndexedUnifiedPRRawRoles (repeatPR lenPR)
open StockSponsorOriginalRawProof (provesPR admitPR)
open StockSponsor.Number (imagePR rootImagePR loadPR closedPR)
open StockSponsor.Static (checkedProof fromProof admission)
variable {M : Type} [Ops M] [Model M]

def width (p : M) := at1 levelPR p
def emptyCtx (n : M) := at2 repeatPR n Z
def root (p : M) := consN (emptyCtx (width p)) (consN p Z)

theorem actual_root (p : M) : at1 supportRoot p = root p := by
  let v := push p Fin.elim0
  have ep : v 0 = p := rfl
  change eval supportRoot v = _
  unfold supportRoot
  simp only [push_model,twoE,oneE,Equations.proj,Equations.zero,ep]
  rfl

theorem empty_zero : emptyCtx (Z : M) = Z := by
  unfold emptyCtx at2 repeatPR
  rw [Equations.recZ,Equations.zero]

theorem empty_succ (n : M) : emptyCtx (S n) = consN Z (emptyCtx n) := by
  unfold emptyCtx
  change eval repeatPR (push (S n) (push Z Fin.elim0)) = consN Z (at2 repeatPR n Z)
  unfold repeatPR at *
  rw [Equations.recS,push_model,Equations.proj,Equations.proj]
  rfl

theorem exact_width (n : M) : at1 lenPR (emptyCtx n) = n := by
  refine Model.induction (fun i => at1 lenPR (emptyCtx i) = i) ?_ ?_ ?_ n
  · unfold emptyCtx
    pra_matrix
  · rw [empty_zero,StockActualTable.length_zero]
  · intro i h
    rw [empty_succ,StockActualTable.length_cons,h]

theorem empty_sum (n : M) : StockBoundedFold.out (.proj 0) (emptyCtx n) = Z := by
  refine Model.induction (fun i => StockBoundedFold.out (.proj 0) (emptyCtx i) = Z) ?_ ?_ ?_ n
  · unfold emptyCtx StockBoundedFold.out StockBoundedFold.scan G run
    pra_matrix
  · rw [empty_zero]
    unfold StockBoundedFold.out StockBoundedFold.scan
    rw [runZ,sndPair]
  · intro i h
    rw [empty_succ,StockBoundedFold.out_cons,h,addZ,at1,Equations.proj]
    rfl

theorem three_le_width (p : M) : lit 3 ≤ₚ width p := by
  let v := push p Fin.elim0
  unfold width levelPR maxN at1
  rcases StockSponsor.PRA.leOrLt (eval (one StockIndexedSourcePRSupportRoot.proofSlots (.proj 0)) v) (lit 3) with h|h
  · have h' : eval (one StockIndexedSourcePRSupportRoot.proofSlots (.proj 0)) v ≤ₚ
        eval (StockIndexedUnifiedPRPaintThin.constant 3) v := by rwa [const_model]
    rw [StockSponsor.PRA.ltIfFalse _ _ _ _ _ h',const_model]
    exact leR _
  · have h' : eval (StockIndexedUnifiedPRPaintThin.constant 3) v <ₚ
        eval (one StockIndexedSourcePRSupportRoot.proofSlots (.proj 0)) v := by rwa [const_model]
    rw [StockSponsor.PRA.ltIfTrue _ _ _ _ _ h']
    exact leTrans (leStep _) h

theorem no_fallback (p : M) (ok : at1 provesPR p = O) :
    at1 imagePR p = at1 rootImagePR (root p) := by
  have nz := StockSponsor.PRA.provesPR_admit_ne_zero ok
  let v := push p Fin.elim0
  change eval imagePR v = _
  unfold imagePR checkedProof fromProof
  rw [oneE]
  change eval (chooseZero admission.out.pr (constant 0) rootImagePR)
    (push (at1 supportRoot p) Fin.elim0) = _
  rw [actual_root,chooseE]
  have e : at1 admitPR p = at1 admission.out.pr (root p) := by
    change eval admitPR v = _
    unfold admitPR fromProof
    rw [oneE]
    change at1 admission.out.pr (at1 supportRoot p) = _
    rw [actual_root]
  change cond (at1 admission.out.pr (root p)) _ _ = _
  rw [← e,condNZ nz]
  rfl

theorem exact_closed (p : M) (ok : at1 provesPR p = O) :
    at1 closedPR p = at1 loadPR (at1 rootImagePR (root p)) := by
  let v := push p Fin.elim0
  change eval closedPR v = _
  unfold closedPR
  rw [oneE,show eval imagePR v = at1 imagePR p from rfl,no_fallback p ok]

#print axioms actual_root
#print axioms exact_width
#print axioms no_fallback
#print axioms exact_closed
end Aperture.PRA.StockOriginalLaunchIngress
