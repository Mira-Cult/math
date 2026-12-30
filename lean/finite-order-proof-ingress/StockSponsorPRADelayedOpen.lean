import StockSponsorPRADelayed

/-!
**Search terms** · lazy expansion | delayed frame | bounded selection | eigenvariable refresh | provider reserve | direct subtree
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

theorem paint_select (ρ : M) (is g : M)
    (hbounds : ∀ k : M, k <ₚ at1 lenPR is → valAtM k is <ₚ at1 lenPR g) :
    paintBrM ρ (selectRowsM is g) = selectRowsM is (paintBrM ρ g) := by
  -- Follow mapM_selectRowsM on the suffixes of the index vector.
  let L := at1 lenPR is
  have hwalk : ∀ j : M, j ≤ₚ L →
      let suf := run tailPR (L ⊖ₚ j) is
      paintBrM ρ (selectRowsM suf g) = selectRowsM suf (paintBrM ρ g) := by
    refine Model.induction (fun j => j ≤ₚ L →
      paintBrM ρ (selectRowsM (run tailPR (L ⊖ₚ j) is) g) =
        selectRowsM (run tailPR (L ⊖ₚ j) is) (paintBrM ρ g))
      (by unfold LEq paintBrM selectRowsM run; pra_matrix) ?_ ?_
    · intro _; rw [subZ, run_tail_len, selectRowsM_Z, selectRowsM_Z, paintBrM_Z]
    · intro j ih hSj
      have hj : j ≤ₚ L := leTrans (leStep j) hSj
      let k := L ⊖ₚ S j
      have hSk : L ⊖ₚ j = S k := sub_pred_of_lt hSj
      have hSk_le : S k ≤ₚ L := by
        rw [← hSk]
        conv => rhs; rw [← invSub j L hj]
        exact leParts' j (L ⊖ₚ j)
      have hnz : run tailPR k is ≠ Z := run_tail_ne_zero hSk_le
      have hih := ih hj
      rw [hSk, runS, tail_model] at hih
      conv => lhs; rw [← cons_eta (run tailPR k is) hnz, selectRowsM_cons, paintBrM_cons]
      conv => rhs; rw [← cons_eta (run tailPR k is) hnz, selectRowsM_cons]
      rw [hih]
      change consN (paintSignedM ρ (valAtM (valAtM k is) g)) _ = consN (valAtM (valAtM k is) (paintBrM ρ g)) _
      rw [valAtM_paintBrM ρ (hbounds k hSk_le)]
  have hfin := hwalk L (leR L)
  rwa [subSelf, runZ] at hfin

def openPR : PR 2 :=
  let x := PR.proj 0
  let F := PR.proj 1
  let w := field x 1
  let ρ := field x 2
  let i := field w 3
  let a := field i 1
  let b := field i 2
  let c := field i 3
  let d := field i 4
  let e := field i 5
  let m := big (one StockIndexedUnifiedPRRawPaintRows.roofPR (two paintPR c ρ)) (one brRoofPR F)
  let ρ' := pushPR (pNode3 22 b d (pNode2 0 b m)) ρ
  matchTag x 3
    (matchTag i 0 (pNode3 0 a (two paintBrPR b ρ) (pNode2 3 c ρ))
    (matchTag i 1 (pNode3 1 (two paintPR a ρ) (pNode2 3 b ρ) (pNode2 3 c ρ))
    (matchTag i 2 (pNode4 2 a (two paintPR b ρ) (two paintPR c ρ) (pNode2 3 d ρ))
    (matchTag i 3 (pNode5 3 a (two paintPR b ρ) (two paintPR c ρ) (pNode2 3 d ρ) (pNode2 3 e ρ))
    (matchTag i 4 (pNode5 4 a b (two paintPR c ρ) m (pNode2 3 e ρ'))
    (matchTag i 5 (pNode3 5 a (two paintPR b ρ) (pNode2 3 c ρ))
    (matchTag i 6 (pNode3 6 a (two paintPR b ρ) (pNode2 3 c ρ))
    (matchTag i 7 (pNode5 7 a b (two paintPR c ρ) (two paintPR d ρ) (pNode2 3 e ρ))
    (matchTag i 8 (pNode5 8 a b (two paintPR c ρ) (two paintPR d ρ) (pNode2 3 e ρ))
    (matchTag i 9 (pNode5 9 a b (two paintPR c ρ) (two paintPR d ρ) (pNode2 3 e ρ))
    (matchTag i 10 (pNode1 10 a)
    (matchTag i 11 (pNode3 11 a b (two paintPR c ρ))
    (matchTag i 12 (pNode2 12 a (two paintLinePR b ρ))
    (matchTag i 13 (pNode2 13 (two paintPR a ρ) (two paintLinePR b ρ))
    (matchTag i 14 (pNode1 14 (pNode2 3 a ρ))
    (matchTag i 15 (pNode1 14 (pNode3 1 a (field w 1) ρ))
    (matchTag i 16 (two Anchored.expandPR (pNode3 1 a (field w 1) ρ) F) .zero)))))))))))))))))
    Anchored.expandPR

theorem open_tree {x F : M} (h : at2 treeCodeOkPR x F = O) :
    at2 openPR x F = at2 Anchored.expandPR x F := by
  unfold at2 openPR
  rw [pMatchIte, Equations.proj, show push x (push F Fin.elim0) 0 = x from rfl,
    ite_eq_right (tree_tag h)]

theorem open_wrap (w ρ F : M) :
    let i := instr w
    let a := fieldM i 1
    let b := fieldM i 2
    let c := fieldM i 3
    let d := fieldM i 4
    let e := fieldM i 5
    let m := maxM (roofM (paintEM ρ c)) (brRoofM F)
    let ρ' := consN (bindM b d (ePM b m)) ρ
    at2 openPR (wrap w ρ) F =
      if fieldM i 0 = lit 0 then node3M 0 a (paintBrM ρ b) (wrap c ρ)
      else if fieldM i 0 = lit 1 then node3M 1 (paintEM ρ a) (wrap b ρ) (wrap c ρ)
      else if fieldM i 0 = lit 2 then node4M 2 a (paintEM ρ b) (paintEM ρ c) (wrap d ρ)
      else if fieldM i 0 = lit 3 then node5M 3 a (paintEM ρ b) (paintEM ρ c) (wrap d ρ) (wrap e ρ)
      else if fieldM i 0 = lit 4 then node5M 4 a b (paintEM ρ c) m (wrap e ρ')
      else if fieldM i 0 = lit 5 then node3M 5 a (paintEM ρ b) (wrap c ρ)
      else if fieldM i 0 = lit 6 then node3M 6 a (paintEM ρ b) (wrap c ρ)
      else if fieldM i 0 = lit 7 then node5M 7 a b (paintEM ρ c) (paintEM ρ d) (wrap e ρ)
      else if fieldM i 0 = lit 8 then node5M 8 a b (paintEM ρ c) (paintEM ρ d) (wrap e ρ)
      else if fieldM i 0 = lit 9 then node5M 9 a b (paintEM ρ c) (paintEM ρ d) (wrap e ρ)
      else if fieldM i 0 = lit 10 then node1M 10 a
      else if fieldM i 0 = lit 11 then node3M 11 a b (paintEM ρ c)
      else if fieldM i 0 = lit 12 then node2M 12 a (paintLineM ρ b)
      else if fieldM i 0 = lit 13 then node2M 13 (paintEM ρ a) (paintLineM ρ b)
      else if fieldM i 0 = lit 14 then node1M 14 (wrap a ρ)
      else if fieldM i 0 = lit 15 then node1M 14 (codeTreeM a (frame w) ρ)
      else if fieldM i 0 = lit 16 then at2 Anchored.expandPR (codeTreeM a (frame w) ρ) F
      else Z := by
  intro i a b c d e m ρ'
  unfold at2 openPR wrap
  have h0 : push (node2M 3 w ρ) (push F Fin.elim0) 0 = node2M 3 w ρ := rfl
  have h1 : push (node2M 3 w ρ) (push F Fin.elim0) 1 = F := rfl
  simp only [pMatchIte,pNode5E,pNode4E,pNode3E,pNode2E,pNode1E,push_model,
    twoE,oneE,bigE,fieldE,Equations.proj,Equations.zero,h0,h1,
    fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,ite_true]
  rfl

end StockSponsor.PRA.Delayed
#print axioms StockSponsor.PRA.Delayed.paint_select
#print axioms StockSponsor.PRA.Delayed.open_wrap
