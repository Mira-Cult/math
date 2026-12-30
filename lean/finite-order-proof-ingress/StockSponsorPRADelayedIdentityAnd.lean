import StockSponsorPRADelayedIdentityAll

/-!
**Search terms** · conjunction identity | ordered double call | actual continuation replies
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

theorem read_11 (a L D : M) (tag : fieldM a 0 = lit 11) :
    let b := fieldM a 1
    let c := fieldM a 2
    let x := shut L Z b
    let y := shut L Z c
    let H := consN (sPosM x) (consN (sPosM y) D)
    proof a L D = node3M 6 x y (node4M 7 x y
      (proof b L (consN (sNegM x) H)) (proof c L (consN (sNegM y) H))) := by
  intro b c x y H
  apply finish
  unfold reader
  refine dispatch_hit_all_M (i:=11) ((readTag_left_M ..).trans tag) rfl ?_
  refine clause_bind_all_M (Mid:=fun t => t = proof b L (consN (sNegM x) H)) ?_ ?_
  · refine invoke_all_M ?_ (fun y hy => hy.trans ?_)
    · erw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (not_empty tag (by decide)) _
    erw [Rep_pair_M,Rep_pair_M,Rep_cons_M (A:=RichGentzen.Signed),Rep_Signed_neg_M,
      Rep_cons_M (A:=RichGentzen.Signed),Rep_Signed_pos_M,
      Rep_cons_M (A:=RichGentzen.Signed),Rep_Signed_pos_M]
    simp only [closing_val,Rep_K_M,lit_zero,Rep_extract_M,Rep_first_M,Rep_second_M,
      Rep_ofInput_M,fstPair,sndPair]
    rfl
  intro l hl
  refine clause_bind_all_M (Mid:=fun t => t = proof c L (consN (sNegM y) H)) ?_ ?_
  · refine clause_before_all_M ?_
    rw [input_fst,fstPair]
    refine invoke_all_M ?_ (fun y hy => hy.trans ?_)
    · erw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (not_empty tag (by decide)) _
    erw [Rep_pair_M,Rep_pair_M,Rep_cons_M (A:=RichGentzen.Signed),Rep_Signed_neg_M,
      Rep_cons_M (A:=RichGentzen.Signed),Rep_Signed_pos_M,
      Rep_cons_M (A:=RichGentzen.Signed),Rep_Signed_pos_M]
    simp only [closing_val,Rep_K_M,lit_zero,Rep_extract_M,Rep_first_M,Rep_second_M,
      Rep_ofInput_M,fstPair,sndPair]
    rfl
  intro r hr
  refine pure_all_M ?_
  erw [Tree_andT_val,Tree_andF_val]
  simp only [Rep_via_M,Calc_before_M,input_fst,answer_val,closing_val,Rep_K_M,lit_zero,
    Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,hl,hr]
  rfl

#print axioms read_11
end Closing
end StockSponsor.PRA.Delayed
