import StockSponsorPRADelayedEquality

/-!
**Search terms** · universal quantifier over numbers | formula renderer | captured scope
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

namespace Numeric
open Static (Rep)
open Static.NumFold (step)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockIndexedSourcePRScope (srcTag srcField testTag)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockModelEmptyGuardRoster (binary_m)


open RichGentzen (E)
open Static (Pack)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockIndexedUnifiedPRScaffold (lookupPR)
open StockRawAppend (app app_cons app_zero)
open Aperture.Code (eqIf left right constant)

variable {X : Type} {u : X → Nat} {l : X → Static.Scope} {s : X → Z3Source.SortTy}

open Static (Task Calc Clause Branch)
open Template (numWord tmWord shift)
open Z3Source (NumTm Tm)

open Static.EqProgram (equation Data zero higher)
open Static (code)
open StockD4BotRender (menu)
open StockD4OldRootSigned (FmPR)


omit [Model M] in
theorem level_val (p : Rep u s) (x : M) :
    at1 p.level.out.pr x = at1 p.out.pr x := rfl

theorem render_all (a b : M) :
    render (node2M 7 Z a) b =
      eAllM Z (arrM (isNat (slot 0)) (render a (bindScope Z b))) := by
  let t := node2M 7 Z a
  have tag := (fm_tag t b).trans (fieldM_node2_0 ..)
  apply fm_finish
  unfold StockD4BotRender.table menu
  refine dispatch_hit_all_M (i:=7) tag rfl ?_
  refine clause_bind_all_M (Mid := fun q => q = render a (bindScope Z b)) ?_ ?_
  · refine invoke_all_M ?_ (fun q h => h.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 2
    · rw [Rep_pair_M,bind_eval,Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_second_M,
        Rep_ofInput_M,fstPair,sndPair,fieldM_node2_2,fieldM_node2_1]; rfl
  intro q h
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,StockD4BotRender.rules,
    Static.Scope.formulas,Static.FmRec.allCase]
  erw [Rep_change_M,Rep_E_all_M,arr_rep,guard_eval]
  · simp only [level_val,Rep_via_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,Calc_fst_M,Calc_input_M,
      slot_eval,Rep_K_M,Rep_answer_M,fstPair,sndPair,h,fieldM_node2_1]
    rfl
  · simp only [Rep_via_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,Calc_fst_M,Calc_input_M,
      fstPair,fieldM_node2_1]

#print axioms render_all
end Numeric
end StockSponsor.PRA.Delayed
