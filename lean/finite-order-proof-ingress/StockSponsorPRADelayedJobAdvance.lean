import StockSponsorPRADelayedJobStart

/-!
**Search terms** · advance | plus times carry | exact job recursion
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

theorem result_stepPlus (p v D : M) (h : fieldM p 0 = lit 1) :
    result (advance p v D) =
      stepAdd (fieldM p 4) (fieldM (fieldM p 3) 1) v (result (advance (fieldM p 4) (eAddM (fieldM (fieldM p 3) 1) v) D)) := by
  apply finish
  refine dispatch_hit_all_M (i:=1) (by rw [kind_eval,advance,fstPair,lit_one]) rfl ?_
  refine dispatch_hit_all_M (i:=1) ((opcode_field ..).trans h) rfl ?_
  unfold stepPlusCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [stepPlusIn,make]
  refine clause_bind_all_M (Mid := fun u => u = result (advance (fieldM p 4) (eAddM (fieldM (fieldM p 3) 1) v) D)) ?_ ?_
  · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · rw [step_eval,rank_advance,rank_advance,load_plus p h]
      erw [Rep_extract_M,Rep_first_M,Rep_answer_M,advance,sndPair,fstPair]
      exact NumberRank.step_plus (load (fieldM p 4)) (fieldM p 3)
    rw [step_eval]
    simp only [carry_word,Rep_E_mul_M,Rep_E_add_M,Rep.Term_value,Rep_extract_M,Rep_first_M,
      Rep_second_M,Rep.first,Rep.second,Rep.answer,job_left,job_right,Calc_snd_M,Calc_input_M,advance,fstPair,sndPair]
  intro y hy
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure]
  rw [stepAdd_eval]
  simp only [Rep_via_M,input_fst,Rep.Term_value,Rep_extract_M,Rep_first_M,Rep_second_M,
    Rep.first,Rep.second,Rep.answer,job_left,job_right,Calc_snd_M,Calc_input_M,advance,fstPair,sndPair,hy]
#print axioms result_stepPlus

theorem result_stepTimes (p v D : M) (h : fieldM p 0 = lit 2) :
    result (advance p v D) =
      stepMul (fieldM p 4) (fieldM (fieldM p 3) 1) v (result (work (fieldM p 3) (hold (eMulM (fieldM (fieldM p 3) 1) v) (fieldM p 4)) D)) := by
  apply finish
  refine dispatch_hit_all_M (i:=1) (by rw [kind_eval,advance,fstPair,lit_one]) rfl ?_
  refine dispatch_hit_all_M (i:=2) ((opcode_field ..).trans h) rfl ?_
  unfold stepTimesCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [stepTimesIn,make]
  refine clause_bind_all_M (Mid := fun u => u = result (work (fieldM p 3) (hold (eMulM (fieldM (fieldM p 3) 1) v) (fieldM p 4)) D)) ?_ ?_
  · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · rw [work_eval,work_rank,carry_eval,rank_advance,load_mul p h]
      erw [Rep_extract_M,Rep_first_M,Rep_answer_M,advance,sndPair,fstPair]
      erw [Rep_extract_M,Rep_first_M,Rep_answer_M,sndPair,fstPair]
      exact NumberRank.step_times (load (fieldM p 4)) (fieldM p 3)
    rw [work_eval]
    simp only [carry_word,Rep_E_mul_M,Rep_E_add_M,Rep.Term_value,Rep_extract_M,Rep_first_M,
      Rep_second_M,Rep.first,Rep.second,Rep.answer,job_left,job_right,Calc_snd_M,Calc_input_M,advance,fstPair,sndPair]
  intro y hy
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure]
  rw [stepMul_eval]
  simp only [Rep_via_M,input_fst,Rep.Term_value,Rep_extract_M,Rep_first_M,Rep_second_M,
    Rep.first,Rep.second,Rep.answer,job_left,job_right,Calc_snd_M,Calc_input_M,advance,fstPair,sndPair,hy]
#print axioms result_stepTimes

theorem result_stepCarry (p v D : M) (h : fieldM p 0 = lit 3) :
    result (advance p v D) =
      stepAdd (fieldM p 4) (fieldM p 3) v (result (advance (fieldM p 4) (eAddM (fieldM p 3) v) D)) := by
  apply finish
  refine dispatch_hit_all_M (i:=1) (by rw [kind_eval,advance,fstPair,lit_one]) rfl ?_
  refine dispatch_hit_all_M (i:=3) ((opcode_field ..).trans h) rfl ?_
  unfold stepCarryCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [stepCarryIn,make]
  refine clause_bind_all_M (Mid := fun u => u = result (advance (fieldM p 4) (eAddM (fieldM p 3) v) D)) ?_ ?_
  · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · rw [step_eval,rank_advance,rank_advance,load_carry p h]
      erw [Rep_extract_M,Rep_first_M,Rep_answer_M,advance,sndPair,fstPair]
      exact NumberRank.step_carry (load (fieldM p 4))
    rw [step_eval]
    simp only [carry_word,Rep_E_mul_M,Rep_E_add_M,Rep.Term_value,Rep_extract_M,Rep_first_M,
      Rep_second_M,Rep.first,Rep.second,Rep.answer,job_left,job_right,Calc_snd_M,Calc_input_M,advance,fstPair,sndPair]
  intro y hy
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure]
  rw [stepAdd_eval]
  simp only [Rep_via_M,input_fst,Rep.Term_value,Rep_extract_M,Rep_first_M,Rep_second_M,
    Rep.first,Rep.second,Rep.answer,job_left,job_right,Calc_snd_M,Calc_input_M,advance,fstPair,sndPair,hy]
#print axioms result_stepCarry
end Linked
end StockSponsor.PRA.Delayed
