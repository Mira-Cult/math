import StockSponsorPRADelayedLeaves
import StockD4CutDimensions
import StockD4SourceRoofFactor

/-!
**Search terms** · positional routing | packed sequence extensionality | ordered append | tabulation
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


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

open StockModelOrderedCat (size size_zero size_cons len_app rev_cons rev_seed lookupAfter)
open StockRawAppend (app app_cons app_zero)
open StockSponsor.Graph.Numeric (rev)
open StockSponsor.Static (down binary)
open StockModelStaticList2 (down_succ range_zero)
open StockIndexedUnifiedPRRawPaintRows (mapVec)

theorem select_eq (is D F : M) (len : size is = size D)
    (point : ∀ i : M, i <ₚ size is → valAtM (valAtM i is) F = valAtM i D) :
    selectRowsM is F = D := by
  let n := size is
  have all : ∀ j : M, j ≤ₚ n →
      selectRowsM (run tailPR (n ⊖ₚ j) is) F = run tailPR (n ⊖ₚ j) D := by
    refine Model.induction _ (by unfold LEq selectRowsM run; pra_matrix) ?_ ?_
    · intro _
      rw [subZ,show n = size is from rfl,show run tailPR (size is) is = Z from run_tail_len _,
        len,show run tailPR (size D) D = Z from run_tail_len _,selectRowsM_Z]
    · intro j ih h
      have hj := leTrans (leStep _) h
      have prev := ih hj
      let k := n ⊖ₚ S j
      have e : n ⊖ₚ j = S k := sub_pred_of_lt h
      have fit : S k ≤ₚ n := by
        rw [← e]; conv => rhs; rw [← invSub j n hj]
        exact leParts' _ _
      have de : S k ≤ₚ size D := len ▸ (show S k ≤ₚ size is from fit)
      have cons (x : M) (hx : S k ≤ₚ size x) :
          run tailPR k x = consN (valAtM k x) (run tailPR (S k) x) := by
        rw [runS,tail_model]
        exact (cons_eta _ (run_tail_ne_zero hx)).symm
      rw [e] at prev
      change selectRowsM (run tailPR k is) F = run tailPR k D
      rw [cons is fit,cons D de,selectRowsM_cons,prev,point k fit]
  simpa only [subSelf,runZ] using all n (leR _)

theorem before (x y i : M) (fit : i <ₚ size x) :
    valAtM i (app x y) = valAtM i x := by
  have all : ∀ j : M, j ≤ₚ size x →
      run tailPR j (app x y) = app (run tailPR j x) y := by
    refine Model.induction _ (by unfold LEq run StockRawAppend.app StockRawAppend.table; pra_matrix) ?_ ?_
    · intro _; rw [runZ,runZ]
    · intro j ih h
      rw [runS,runS,ih (leTrans (leStep _) h),tail_model,tail_model]
      rw [← cons_eta (run tailPR j x) (run_tail_ne_zero h),app_cons,tailCons,tailCons]
  rw [valAtM,valAtM,all i (leTrans (leStep _) fit)]
  rw [← cons_eta (run tailPR i x) (run_tail_ne_zero fit),app_cons,headCons,headCons]

def indices (n : M) := at2 rev (at1 down n) Z

theorem indices_step (n : M) : indices (S n) = app (indices n) (consN n Z) := by
  unfold indices
  rw [down_succ,rev_cons,rev_seed]

theorem indices_size (n : M) : size (indices n) = n := by
  refine Model.induction (fun k => size (indices k) = k)
    (by unfold indices size; pra_matrix) ?_ ?_ n
  · rw [indices,range_zero,size_zero]
  · intro k ih
    rw [indices_step,len_app,size_cons,size_zero,ih,addS,addZ]

theorem indices_at (i n : M) (fit : i <ₚ n) : valAtM i (indices n) = i := by
  refine Model.induction (fun k => i <ₚ k → valAtM i (indices k) = i)
    (by unfold LTh LEq valAtM indices run; pra_matrix) ?_ ?_ n fit
  · exact fun h => False.elim (noSuccZ _ h)
  · intro k ih h
    rw [indices_step]
    rcases leOrLt k i with a|a
    · have eq : i = k := by
        have e := invSub k i a
        rw [show i ⊖ₚ k = Z from lePred h,addZ] at e
        exact e.symm
      rw [eq]
      conv => lhs; arg 1; rw [← indices_size k,← addZ (size (indices k))]
      rw [lookupAfter,valAtM_cons_Z]
    · rw [before _ _ _ (by rw [indices_size]; exact a),ih a]

#print axioms select_eq
#print axioms indices_at
end StockSponsor.PRA.Delayed
