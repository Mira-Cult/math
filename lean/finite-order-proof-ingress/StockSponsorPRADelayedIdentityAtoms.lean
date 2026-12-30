import StockSponsorPRADelayedIdentityValues

/-!
**Search terms** · identity read | exact branch equation | syntax constructors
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

theorem read_7 (a L D : M) (tag : fieldM a 0 = lit 7) :
    proof a L D = node0M 0 := by
  apply finish
  unfold reader
  refine dispatch_hit_all_M (i:=7) ((readTag_left_M ..).trans tag) rfl (pure_all_M ?_)
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Static.Calc.pure,trivialCase,id_eq]
  rw [Tree_bot_val]

theorem read_8 (a L D : M) (tag : fieldM a 0 = lit 8) :
    proof a L D = node1M 2 (node2M 0 (shut L Z (fieldM a 1)) (shut L Z (fieldM a 2))) := by
  apply finish
  unfold reader
  refine dispatch_hit_all_M (i:=8) ((readTag_left_M ..).trans tag) rfl (pure_all_M ?_)
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Static.Calc.pure,eqCase,atom,id_eq]
  erw [Rep_change_M,Tree_clashE_val,Line_hyp_val,closing_val,closing_val,
    Rep_K_M,lit_zero,Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_first_M,
    Rep_second_M,Rep_ofInput_M,fstPair,sndPair,fstPair]

theorem read_9 (a L D : M) (tag : fieldM a 0 = lit 9) :
    proof a L D = node2M 1 (shut L Z (fieldM a 1)) (shut L Z (fieldM a 2)) := by
  apply finish
  unfold reader
  refine dispatch_hit_all_M (i:=9) ((readTag_left_M ..).trans tag) rfl (pure_all_M ?_)
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Static.Calc.pure,apCase,atom,id_eq]
  erw [Rep_change_M,Tree_clash_val,closing_val,closing_val,
    Rep_K_M,lit_zero,Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_first_M,
    Rep_second_M,Rep_ofInput_M,fstPair,sndPair,fstPair]

#print axioms read_7
#print axioms read_8
#print axioms read_9
end Closing
end StockSponsor.PRA.Delayed
