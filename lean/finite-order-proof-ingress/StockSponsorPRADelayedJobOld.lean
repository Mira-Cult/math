import StockSponsorPRADelayedOldPart

/-!
**Search terms** · runOldCase | numerical job | exact linked descriptor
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

noncomputable section

set_option linter.unusedSimpArgs false

theorem result_old (t p D : M) (h : fieldM t 0 = lit 0) :
    let x := fieldM t 2
    let A := oldAt p x D
    let L := start p (G (startAt p A))
    let R := advance p (indAt p A) (G (stepAt p A))
    result (work t p D) = linkedPart p x (fieldM t 1) (fieldM t 3) D (result L) (result R) := by
  intro x A L R
  apply finish
  refine dispatch_hit_all_M (i:=2) (by rw [kind_eval,work,fstPair]) rfl ?_
  refine dispatch_hit_all_M (i:=0) ((opcode_field ..).trans h) rfl ?_
  unfold runOldCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [runOldIn,make]
  refine clause_bind_all_M (Mid := fun y => y = result L) ?_ ?_
  · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · rw [start_eval,rank_start,work_rank]
      erw [Rep_first_M,Rep_second_M,Rep_answer_M,work,sndPair,sndPair,fstPair]
      exact NumberRank.run_start_step (load p) t
    rw [start_eval,Rep_second_M,startAt_eval,oldAt_eval,Rep_extract_M]
    simp only [Rep.first,Rep.second,Rep.answer,job_left,job_right,Calc_snd_M,Calc_input_M,
      work,fstPair,sndPair]
    <;> rfl
  intro l hl
  refine clause_bind_all_M (Mid := fun y => y = result R) ?_ ?_
  · refine clause_before_all_M ?_
    rw [input_fst,fstPair]
    refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · rw [step_eval,rank_advance,work_rank]
      erw [Rep_first_M,Rep_second_M,Rep_answer_M,work,sndPair,sndPair,fstPair]
      exact NumberRank.run_start_step (load p) t
    rw [step_eval,Rep_second_M,stepAt_eval,indAt_eval,oldAt_eval,Rep_extract_M]
    simp only [Rep.first,Rep.second,Rep.answer,job_left,job_right,Calc_snd_M,Calc_input_M,
      work,fstPair,sndPair]
    <;> rfl
  intro r hr
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure]
  rw [linked_eval]
  simp only [Rep_via_M,Calc_before_M,input_fst,Rep_extract_M,Rep.first,Rep.second,Rep.answer,
    job_left,job_right,Calc_fst_M,Calc_snd_M,Calc_input_M,work,fstPair,sndPair,hl,hr]
  <;> rfl

#print axioms result_old
end
end Linked
end StockSponsor.PRA.Delayed
