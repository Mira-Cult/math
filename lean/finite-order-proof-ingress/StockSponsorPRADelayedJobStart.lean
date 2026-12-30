import StockSponsorPRADelayedFollowLines

/-!
**Search terms** · start | plus times carry | exact job recursion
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

namespace Linked
open Static (Rep)
open RichGentzen (E Tree Br)
open Closing (proof shut Form fixed guard_shape)
open Numeric (held)
open Aperture.Code (left right constant)
open StockD4CodeHeader (mkPR packed)
open PortPeel (peel)
set_option maxHeartbeats 600000

open Static (Task Calc Clause Branch binary)
open Numeric (runNum no_calls)
open StockLogicalInput23 (GuardKey)
open StockModelEmptyGuardRoster (binary_m)
open Z3Source (Tm NumTm)
variable {X : Type} {u : X → Nat}

open StockD4OldRootSigned (rootG c_eval)
open StockWordFields (nth)
open Witness (frameAt tagOf)
open Roster (Visible roster guard_hit)
open Numeric (guard term readName)
open Static.Occurrence (inputWord)
open StockIndexedUnifiedPRTableAt (three)
open Aperture.Code (add pred)

variable {ctx : X → Z3Source.Ctx} {tm : X → Tm} {m : X → Nat} {a : X → E} {C : X → Br}

variable {l : X → Static.Scope}
open StockModelSourceGrammar (Parsed)
open StockIndexedSourcePRTermCheck (termHasPR)
open Aperture.Code (chooseZero)

open StockIndexedUnifiedPRScaffold (lookupPR dropPR)
open StockModelOrderedCat (size len_map)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockScopedLinkedNumber (Basis Layout)
open RichGentzen (Names Line)
open Numeric (readName)

open Static (closeBound tick period)
open Static.Numerals (Term clauses)
variable {t : X → Term} {w : X → E}
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

open Aperture.Code (eqIf)
open StockIndexedUnifiedPRTable (priorPR appendPR tablePR)
open StockLegacyInitGate (equalEval)

open Static.Numerals (Gauge)
open NumberRank (runc plus mul carry)

open Static.Numerals
open NumberLocal (box_cast Rep_answer_M historical)

open NumberLocal (kind_eval starts runs steps)
open Closing (input_fst answer_val not_empty)
open StockRawAppend (app)
open Static (Piece)

open NumberLocal (opcode)

open Closing (inside check_clash check_offer check_deny check_affirm check_inst check_split)
open Numeric (Stable slot)

open Static (Cap)

open Numeric (liftSlot lift_p slot_self plug_p plug_ap plug_arr plug_succ)


open NumberLocal (argOnce)
variable {gp : X → Gauge} {line : X → Line} {b : X → E} {s : X → Piece}
set_option linter.unusedSimpArgs false

theorem job_left (q : PR 1) (x : M) : at1 (left q) x = F (at1 q x) := by
  unfold at1; rw [leftE]
theorem job_right (q : PR 1) (x : M) : at1 (right q) x = G (at1 q x) := by
  unfold at1; rw [rightE]

theorem result_startPlus (p D : M) (h : fieldM p 0 = lit 1) :
    result (start p D) =
      followAdd (fieldM p 4) (fieldM (fieldM p 3) 1) (result (work (fieldM p 3) (fieldM p 4) D)) := by
  apply finish
  refine dispatch_hit_all_M (i:=0) (by rw [kind_eval,start,fstPair,lit_zero]) rfl ?_
  refine dispatch_hit_all_M (i:=1) ((opcode_field ..).trans h) rfl ?_
  unfold startPlusCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [startPlusIn,make]
  refine clause_bind_all_M (Mid := fun u => u = result (work (fieldM p 3) (fieldM p 4) D)) ?_ ?_
  · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · rw [work_eval,work_rank,rank_start,load_plus p h]
      erw [Rep_extract_M,Rep_first_M,Rep_answer_M,start,sndPair,fstPair]
      erw [Rep_extract_M,Rep_first_M,Rep_answer_M,sndPair,fstPair]
      exact NumberRank.start_plus (load (fieldM p 4)) (fieldM p 3)
    rw [work_eval]
    simp only [carry_word,Rep_E_mul_M,Rep_E_add_M,Rep.Term_value,Rep_extract_M,Rep_first_M,
      Rep_second_M,Rep.first,Rep.second,Rep.answer,job_left,job_right,Calc_snd_M,Calc_input_M,start,fstPair,sndPair]
  intro y hy
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure]
  rw [followAdd_eval]
  simp only [Rep_via_M,input_fst,Rep.Term_value,Rep_extract_M,Rep_first_M,Rep_second_M,
    Rep.first,Rep.second,Rep.answer,job_left,job_right,Calc_snd_M,Calc_input_M,start,fstPair,sndPair,hy]
#print axioms result_startPlus

theorem result_startTimes (p D : M) (h : fieldM p 0 = lit 2) :
    result (start p D) =
      followMul (fieldM p 4) (fieldM (fieldM p 3) 1) (result (start (fieldM p 4) D)) := by
  apply finish
  refine dispatch_hit_all_M (i:=0) (by rw [kind_eval,start,fstPair,lit_zero]) rfl ?_
  refine dispatch_hit_all_M (i:=2) ((opcode_field ..).trans h) rfl ?_
  unfold startTimesCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [startTimesIn,make]
  refine clause_bind_all_M (Mid := fun u => u = result (start (fieldM p 4) D)) ?_ ?_
  · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · rw [start_eval,rank_start,rank_start,load_mul p h]
      erw [Rep_extract_M,Rep_first_M,Rep_answer_M,start,sndPair,fstPair]
      exact NumberRank.start_times (load (fieldM p 4)) (fieldM p 3)
    rw [start_eval]
    simp only [carry_word,Rep_E_mul_M,Rep_E_add_M,Rep.Term_value,Rep_extract_M,Rep_first_M,
      Rep_second_M,Rep.first,Rep.second,Rep.answer,job_left,job_right,Calc_snd_M,Calc_input_M,start,fstPair,sndPair]
  intro y hy
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure]
  rw [followMul_eval]
  simp only [Rep_via_M,input_fst,Rep.Term_value,Rep_extract_M,Rep_first_M,Rep_second_M,
    Rep.first,Rep.second,Rep.answer,job_left,job_right,Calc_snd_M,Calc_input_M,start,fstPair,sndPair,hy]
#print axioms result_startTimes

theorem result_startCarry (p D : M) (h : fieldM p 0 = lit 3) :
    result (start p D) =
      move (fieldM p 4) (fieldM p 3) (eAddM (fieldM p 3) eZeroM) (lnSymM (lnAddZM (fieldM p 3))) D := by
  apply finish
  refine dispatch_hit_all_M (i:=0) (by rw [kind_eval,start,fstPair,lit_zero]) rfl ?_
  refine dispatch_hit_all_M (i:=3) ((opcode_field ..).trans h) rfl ?_
  unfold startCarryCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [startCarryIn,make]
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure]
  rw [move_eval,Rep_E_add_M,Rep_E_zero_M,Rep.Line_sym,args1_M,Rep.Line_addZ,args1_M]
  simp only [Rep_extract_M,Rep_first_M,Rep_second_M,Rep.first,Rep.second,Rep.answer,job_left,job_right,Calc_snd_M,Calc_input_M,start,fstPair,sndPair]
  rfl
#print axioms result_startCarry
end Linked
end StockSponsor.PRA.Delayed
