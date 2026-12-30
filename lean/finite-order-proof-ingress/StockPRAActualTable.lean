import StockPRARawAppend
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawRoles

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockActualTable
open Bridge Code
open StockRawAppend (value_model tail_remove)
open StockWordFields (push_model tail_model)
open StockPairRaw (cons_eta)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRTable (tablePR appendPR priorPR pushStep)
open StockIndexedUnifiedPRRawRoles (lenPR lenStep)
variable {M : Type} [Ops M] [Model M]

def rows (step : PR 2) (i : M) := at1 (tablePR step) i
def result (step : PR 2) (i : M) := at1 (appendPR step) i

theorem result_at (step : PR 2) (i : M) : result step i = at2 step i (rows step i) := by
  unfold result rows at1 appendPR
  rw [twoE,oneE,Equations.proj]
  rfl

theorem table_succ (step : PR 2) (i : M) :
    rows step (S i) = consN (result step i) (rows step i) := by
  unfold rows at1 tablePR
  rw [Equations.recS,pushStep,push_model,twoE,Equations.proj,Equations.proj]
  rw [result_at]
  rfl

theorem suffix_rows (step : PR 2) (i k : M) :
    run tailPR k (rows step (i ⊕ₚ k)) = rows step i := by
  refine Model.induction (fun j => run tailPR j (rows step (i ⊕ₚ j)) = rows step i) ?_ ?_ ?_ k
  · unfold rows run
    pra_matrix
  · rw [addZ,runZ]
  · intro j h
    rw [addS,table_succ,tail_remove,h]

theorem exact_earlier (step : PR 2) (h a : M) (lt : S a ≤ₚ h) :
    head (run tailPR (h ⊖ₚ S a) (rows step h)) = result step a := by
  have e := suffix_rows step (S a) (h ⊖ₚ S a)
  rw [invSub _ _ lt] at e
  rw [e,table_succ,headCons]

theorem prior_model {k : Nat} (h a t : PR k) (v : Fin k → M) :
    eval (priorPR h a t) v =
      head (run tailPR (eval h v ⊖ₚ S (eval a v)) (eval t v)) := by
  unfold priorPR
  rw [value_model,subE,incE]

theorem prior_exact {k : Nat} (step : PR 2) (h a t : PR k) (v : Fin k → M)
    (canonical : eval t v = rows step (eval h v))
    (lower : S (eval a v) ≤ₚ eval h v) :
    eval (priorPR h a t) v = at1 (appendPR step) (eval a v) := by
  rw [prior_model,canonical,exact_earlier _ _ _ lower]
  rfl

theorem length_zero : at1 lenPR (Z : M) = Z := by
  change result lenStep Z = Z
  rw [result_at]
  unfold at2 lenStep
  rw [chooseE,Equations.proj]
  change cond Z _ _ = Z
  rw [condZ,Equations.zero]

theorem length_cons (a w : M) : at1 lenPR (consN a w) = S (at1 lenPR w) := by
  change result lenStep (consN a w) = S (result lenStep w)
  rw [result_at]
  let v := push (consN a w) (push (rows lenStep (consN a w)) Fin.elim0)
  have v0 : v 0 = consN a w := rfl
  have v1 : v 1 = rows lenStep (consN a w) := rfl
  change eval lenStep v = _
  unfold lenStep
  have nz : consN a w ≠ Z := Equations.nz _
  rw [chooseE,Equations.proj,v0,condNZ nz,incE,prior_model,
    Equations.proj,Equations.proj,v0,v1,oneE,oneE,Equations.proj,v0]
  change S (head (run tailPR (consN a w ⊖ₚ S (tail (consN a w))) (rows lenStep (consN a w)))) = _
  rw [tailCons,exact_earlier _ _ _ (consGrows a w)]
  rfl

theorem length_empty (w : M) : at1 lenPR w = Z ↔ w = Z := by
  constructor
  · intro e
    by_cases h : w = Z
    · exact h
    · rw [← cons_eta w h,length_cons] at e
      exact False.elim (Equations.nz _ e)
  · rintro rfl
    exact length_zero

#print axioms prior_exact
#print axioms length_cons
end Aperture.PRA.StockActualTable
