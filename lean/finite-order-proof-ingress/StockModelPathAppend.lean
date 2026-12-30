import StockPRAActualTable

/-! Model-internal append-one path geometry. All unbounded iteration is
the existing primitive recursion, justified by quantifier-free induction. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelPathAppend
open Bridge Code
open StockRawAppend (app app_cons app_zero)
open StockActualTable (length_zero length_cons length_empty)
open StockPairRaw (cons_eta tail_zero)
open StockWordFields (tail_model)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawRoles (lenPR)
variable {M : Type} [Ops M] [Model M]

def len (p : M) := at1 lenPR p
def drop (i p : M) := run tailPR i p
def value (i p : M) := head (drop i p)
def snoc (p a : M) := app p (consN a Z)

theorem len_tail (p : M) : len (tail p) = P (len p) := by
  by_cases z : p = Z
  · subst p
    unfold len
    rw [tail_zero,length_zero,predZ]
  · have e : len p = S (len (tail p)) := calc
      len p = len (consN (head p) (tail p)) := congrArg len (cons_eta p z).symm
      _ = S (len (tail p)) := length_cons _ _
    rw [e,predS]

theorem drop_succ (i p : M) : drop (S i) p = tail (drop i p) := by
  unfold drop
  rw [runS,tail_model]

theorem len_drop (i p : M) : len (drop i p) = len p ⊖ₚ i := by
  refine Model.induction (fun n => len (drop n p) = len p ⊖ₚ n) ?_ ?_ ?_ i
  · unfold len drop run
    pra_matrix
  · rw [drop,runZ,subZ]
  · intro n h
    rw [drop_succ,len_tail,h,subS]

theorem zero_drop (p : M) : drop (len p) p = Z :=
  (length_empty _).mp (by change len (drop (len p) p) = Z; rw [len_drop,subSelf])

theorem live_drop (p i : M) (fit : S i ≤ₚ len p) : drop i p ≠ Z := by
  intro z
  have h : len p ⊖ₚ i = Z := by rw [← len_drop,z,len,length_zero]
  exact notLT i (leTrans fit (show len p ≤ₚ i from h))

theorem drop_app (p t i : M) (fit : i ≤ₚ len p) :
    drop i (app p t) = app (drop i p) t := by
  refine Model.induction (fun n => n ≤ₚ len p → drop n (app p t) = app (drop n p) t) ?_ ?_ ?_ i fit
  · unfold len drop app StockRawAppend.table StockRawAppend.flow run LEq
    pra_matrix
  · intro _
    simp only [drop,runZ]
  · intro n h nfit
    rw [drop_succ,drop_succ,h (leTrans (leStep _) nfit)]
    have active := live_drop p n nfit
    conv => lhs; rw [← cons_eta (drop n p) active,app_cons,tailCons]

theorem prior_value (p a i : M) (fit : S i ≤ₚ len p) : value i (snoc p a) = value i p := by
  unfold value snoc
  rw [drop_app _ _ _ (leTrans (leStep _) fit)]
  conv => lhs; rhs; rw [← cons_eta (drop i p) (live_drop p i fit)]
  rw [app_cons,headCons]

theorem end_value (p a : M) : value (len p) (snoc p a) = a := by
  unfold value snoc
  rw [drop_app _ _ _ (leR _),zero_drop,app_zero,headCons]

theorem len_snoc (p a : M) : len (snoc p a) = S (len p) := by
  have e : len (drop (len p) (snoc p a)) = O := by
    unfold snoc
    rw [drop_app _ _ _ (leR _),zero_drop,app_zero,len,length_cons,length_zero]
    rfl
  rw [len_drop] at e
  have sum := addBack (len (snoc p a)) (len p) (fun z => Equations.nz (Z : M) (e.symm.trans z))
  rw [e,O,addSucc,addZero] at sum
  exact sum.symm

#print axioms drop_app
#print axioms len_snoc
end Aperture.PRA.StockModelPathAppend
