import StockSponsorPRADelayedMatrixLookup
/-!
**Search terms** · Extensionality | diagonal | EqSubst | historical Relate | descriptor height | move and ask bounds
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Paths
open Aperture.PRA
open StockD4NominalSourceLegal (nominalScope cons_iff)
open StockModelOrderedCat (size size_cons size_zero)
open StockPairRaw (cons_eta)
open Numeric
variable {M : Type} [Ops M] [Model M]

open Aperture.Bridge (PR)
open StockIndexedSourcePRScope (formPR formStep natPR termPR testTag compareCoord)
open StockIndexedSourcePRWell (wfPR depthTest depthTestStep)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockStackGo (lit_eq)
attribute [local instance] Classical.propDecidable


open StockIndexedUnifiedPRTable (priorPR)
open StockIndexedSourcePRScope (srcField)
open StockIndexedUnifiedPRRawRoles (big)
open Aperture.Code (inc)

def heightRow : PR 3 :=
  let d := PR.proj 0
  let child := fun i => priorPR d (srcField d i) (.proj 1)
  testTag d 5 (inc (child 0)) (testTag d 6 (inc (big (child 0) (child 1))) (testTag d 4 (inc .zero) .zero))

def ht (d : M) := at2 (appendAt heightRow) d Z

theorem height (d : M) :
    ht d = if fieldM d 0 = lit 5 then S (ht (fieldM d 1))
    else if fieldM d 0 = lit 6 then S (maxM (ht (fieldM d 1)) (ht (fieldM d 2))) else
      if fieldM d 0 = lit 4 then S Z else Z := by
  unfold ht
  rw [appendAt_eq]
  let g := push d (push (at2 (tableAt heightRow) d Z) (push Z Fin.elim0))
  have g0 : g 0 = d := rfl
  have g1 : g 1 = at2 (tableAt heightRow) d Z := rfl
  change eval heightRow g = _
  simp only [heightRow,testTag,equalEval,source_tag,const_model,source_field,priorE,
    incE,Equations.proj,Equations.zero,g0,g1,bigE]
  by_cases e : d = Z
  · rw [e,fieldM_Z]
    simp only [Ne.symm (lit_ne_zero _),ite_false]
  rw [priorM_tableAtM _ _ (fieldM_lt_any e 1),priorM_tableAtM _ _ (fieldM_lt_any e 2)]

theorem ht_le : ∀ d : M, ht d ≤ₚ d := by
  apply strongQF
  · unfold ht LEq; pra_matrix
  intro d ih
  rw [height]
  by_cases e : d = Z
  · rw [e,fieldM_Z,ite_eq_right (Ne.symm (lit_ne_zero _)),ite_eq_right (Ne.symm (lit_ne_zero _)),
      ite_eq_right (Ne.symm (lit_ne_zero _))]
    exact leR _
  have sub (i : Nat) : S (ht (fieldM d i)) ≤ₚ d :=
    leTrans (leSucc (ih _ (fieldM_lt_any e i))) (fieldM_lt_any e i)
  split
  · exact sub _
  split
  · rcases leOrLt (ht (fieldM d 1)) (ht (fieldM d 2)) with h | h
    · rw [maxM_of_le h]; exact sub _
    rw [maxM_of_gt h]; exact sub _
  split
  · exact leTrans (leSucc (leZ _)) (sub 1)
  exact leZ _

theorem ht_read (x y : M) : ht (node2M 0 x y) = Z := by
  rw [height,fieldM_node2_0,ite_eq_right (lit_ne (a:=0) (b:=5) (by decide)),ite_eq_right (lit_ne (a:=0) (b:=6) (by decide)),
    ite_eq_right (lit_ne (a:=0) (b:=4) (by decide))]

theorem ht_diag (x y : M) : ht (node2M 4 x y) = S Z := by
  rw [height,fieldM_node2_0,ite_eq_right (lit_ne (a:=4) (b:=5) (by decide)),
    ite_eq_right (lit_ne (a:=4) (b:=6) (by decide)),ite_eq_left rfl]

theorem ht_flip (d : M) : ht (node1M 5 d) = S (ht d) := by
  rw [height,fieldM_node1_0,ite_eq_left rfl,fieldM_node1_1]

theorem ht_chain (d e : M) :
    ht (node2M 6 d e) = S (maxM (ht d) (ht e)) := by
  rw [height,fieldM_node2_0,ite_eq_right (lit_ne (a:=6) (b:=5) (by decide)),ite_eq_left rfl,
    fieldM_node2_1,fieldM_node2_2]

theorem ht_both (d : M) : ht (node2M 6 (node1M 5 d) d) = S (S (ht d)) := by
  rw [ht_chain,ht_flip,maxM_of_gt (leR _)]

#print axioms ht_le
#print axioms ht_both
end StockSponsor.PRA.Delayed.Paths
