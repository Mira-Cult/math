import StockSponsorPRADelayedIdentityNeg

/-!
**Search terms** · identity material | allCase | fresh parameter | closing over successor depth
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

namespace Closing
open Static (Rep Branch dispatch readTag)
open Static.Identity (Data eqCase apCase negCase andCase allCase trivialCase)
open Aperture.Code (left right)
set_option maxHeartbeats 700000
open RichGentzen (E Tree Br Line)
open Static (Task Clause)
variable {X : Type} {u : X → Nat}

set_option linter.unusedSimpArgs false
open Static.Identity (atom)

theorem read_12 (a L D : M) (tag : fieldM a 0 = lit 12) :
    let s := fieldM a 1
    let b := fieldM a 2
    let x := shut L O b
    let n := brRoofM D
    let v := ePM s n
    let e := plugM v Z x
    proof a L D = node4M 9 s x n (node4M 8 s x v
      (proof b (consN v L) (consN (sPosM e) (consN (sNegM e) D)))) := by
  intro s b x n v e
  apply finish
  unfold reader
  refine dispatch_hit_all_M (i:=12) ((readTag_left_M ..).trans tag) rfl ?_
  refine clause_bind_all_M (Mid:=fun y => y = proof b (consN v L)
    (consN (sPosM e) (consN (sNegM e) D))) ?_ ?_
  · refine invoke_all_M ?_ (fun y hy => hy.trans ?_)
    · erw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (not_empty tag (by decide)) _
    erw [Rep_pair_M,Rep_pair_M,Rep_cons_M (A:=E),Rep_E_p_M,
      Rep_cons_M (A:=RichGentzen.Signed),Rep_Signed_pos_M,
      Rep_cons_M (A:=RichGentzen.Signed),Rep_Signed_neg_M,Rep_E_plug_M]
    simp only [Rep_E_p_M,rep_bound,closing_val,Rep_K_M,lit_zero,lit_one,
      Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair]
    rfl
  intro y hy
  refine pure_all_M ?_
  erw [Tree_fresh_val,Tree_allT_val]
  simp only [Rep_via_M,input_fst,answer_val,Rep_E_p_M,rep_bound,closing_val,
    Rep_K_M,lit_one,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,hy]
  rfl

#print axioms read_12
end Closing
end StockSponsor.PRA.Delayed
