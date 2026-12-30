import StockSponsorPRADelayedEqRec

/-!
**Search terms** · arbitrary-sort renderer | signed quantifiers | membership and equality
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


open Aperture.Code (chooseZero pred)
open Static (join)
open Static.EqProgram (upper lower result)


def guard (s x : M) := cond s (isNat x) (eqAt s x x)

theorem eq_eval_rep {a b : X → E} (g : Rep u s) (p : Rep u a) (q : Rep u b) (x : M) :
    at1 (g.E_equality p q).out.pr x = eqAt (at1 g.out.pr x) (at1 p.out.pr x) (at1 q.out.pr x) := by
  rw [Rep.E_equality,Calc_before_M,Rep_pair_M,Rep_pair_M]; rfl

theorem guard_rep {a : X → E} (g : Rep u s) (p : Rep u a) (x : M) :
    at1 (g.E_guard p).out.pr x = guard (at1 g.out.pr x) (at1 p.out.pr x) := by
  rw [Rep.E_guard,Calc_change_M,Calc_pick_M,Calc_K_M,lit_zero,isNat_eval,eq_eval_rep,guard]
  split
  · rename_i e; rw [e,condZ]
  · rename_i e; rw [condNZ e]

theorem ex_rep {i : X → Nat} {a : X → E} (g : Rep u i) (p : Rep u a) (x : M) :
    at1 (g.E_ex p).out.pr x = eNegM (eAllM (at1 g.out.pr x) (eNegM (at1 p.out.pr x))) := by
  change at1 (g.E_all p.E_neg).E_neg.out.pr x = _
  rw [Rep_E_neg_M,Rep_E_all_M,Rep_E_neg_M]
theorem render_equal (s a d b : M) :
    render (node3M 1 s a d) b = eqAt s (term a b) (term d b) := by
  let w := node3M 1 s a d
  have tag := (fm_tag w b).trans (fieldM_node3_0 ..)
  apply fm_finish
  unfold StockD4BotRender.table menu
  refine dispatch_hit_all_M (i:=1) tag rfl ?_
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,StockD4BotRender.rules,
    Static.Scope.formulas,Static.FmRec.eqCase]
  simp only [eq_eval_rep,term_eval,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,
    fstPair,sndPair,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3]

theorem render_mem (s a d b : M) :
    render (node3M 2 s a d) b = eApM (term d b) (term a b) := by
  let w := node3M 2 s a d
  have tag := (fm_tag w b).trans (fieldM_node3_0 ..)
  apply fm_finish
  unfold StockD4BotRender.table menu
  refine dispatch_hit_all_M (i:=2) tag rfl ?_
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,StockD4BotRender.rules,
    Static.Scope.formulas,Static.FmRec.memCase]
  simp only [Rep_E_ap_M,term_eval,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,
    fstPair,sndPair,fieldM_node3_2,fieldM_node3_3]

theorem render_forall (s a b : M) :
    render (node2M 7 s a) b =
      eAllM s (arrM (guard s (slot 0)) (render a (bindScope s b))) := by
  let t := node2M 7 s a
  have tag := (fm_tag t b).trans (fieldM_node2_0 ..)
  apply fm_finish
  unfold StockD4BotRender.table menu
  refine dispatch_hit_all_M (i:=7) tag rfl ?_
  refine clause_bind_all_M (Mid := fun q => q = render a (bindScope s b)) ?_ ?_
  · refine invoke_all_M ?_ (fun q h => h.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 2
    · rw [Rep_pair_M,bind_eval,Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_second_M,
        Rep_ofInput_M,fstPair,sndPair,fieldM_node2_2,fieldM_node2_1]; rfl
  intro q h
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,StockD4BotRender.rules,
    Static.Scope.formulas,Static.FmRec.allCase]
  erw [Rep_change_M,Rep_E_all_M,arr_rep,guard_rep]
  simp only [level_val,Rep_via_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,Calc_fst_M,Calc_input_M,
    slot_eval,Rep_K_M,Rep_answer_M,fstPair,sndPair,h,fieldM_node2_1]
  rfl

theorem render_exists (s a b : M) :
    render (node2M 8 s a) b =
      eNegM (eAllM s (eNegM (eConjM (guard s (slot 0)) (render a (bindScope s b))))) := by
  let t := node2M 8 s a
  have tag := (fm_tag t b).trans (fieldM_node2_0 ..)
  apply fm_finish
  unfold StockD4BotRender.table menu
  refine dispatch_hit_all_M (i:=8) tag rfl ?_
  refine clause_bind_all_M (Mid := fun q => q = render a (bindScope s b)) ?_ ?_
  · refine invoke_all_M ?_ (fun q h => h.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 2
    · rw [Rep_pair_M,bind_eval,Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_second_M,
        Rep_ofInput_M,fstPair,sndPair,fieldM_node2_2,fieldM_node2_1]; rfl
  intro q h
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,StockD4BotRender.rules,
    Static.Scope.formulas,Static.FmRec.exCase]
  erw [Rep_change_M,ex_rep,Rep_E_conj_M,guard_rep]
  simp only [level_val,Rep_via_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,Calc_fst_M,Calc_input_M,
    slot_eval,Rep_K_M,Rep_answer_M,fstPair,sndPair,h,fieldM_node2_1]
  rfl

#print axioms render_equal
#print axioms render_mem
#print axioms render_forall
#print axioms render_exists
end Numeric
end StockSponsor.PRA.Delayed
