import StockSponsorPRADelayedJobResult

/-!
**Search terms** · job result equations | successor case | dependent step context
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

theorem result_succ (t p D : M) (h : fieldM t 0 = lit 2) :
    let a := fieldM t 2
    let y := result (work a p D)
    result (work t p D) = joinPieces y (result (advance p (fieldM a 1) (G y))) := by
  intro a y
  have nz := not_empty h (by decide)
  apply finish
  refine dispatch_hit_all_M (i:=2) (by rw [kind_eval,work,fstPair]) rfl ?_
  refine dispatch_hit_all_M (i:=2) ((opcode_field ..).trans h) rfl ?_
  unfold runSuccCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [runSuccIn,make]
  refine clause_bind_all_M (Mid := fun u => u = y) ?_ ?_
  · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · rw [work_eval,work_rank,work_rank]
      erw [Rep_first_M,Rep_second_M,Rep_answer_M,work,sndPair,sndPair,fstPair,
        Rep_extract_M,Rep_first_M,Rep_answer_M,sndPair,fstPair]
      exact below_succ t (load p) nz
    rw [work_eval,Rep_first_M,Rep_second_M]
    erw [Rep_second_M,Rep_answer_M,work,sndPair,sndPair,fstPair,sndPair,
      Rep_extract_M,Rep_first_M,Rep_answer_M,sndPair,fstPair]
    rfl
  intro l hl
  refine clause_bind_all_M (Mid:=fun u => u = result (advance p (fieldM a 1) (G y))) ?_ ?_
  · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · rw [step_eval,rank_advance,work_rank]
      erw [Rep_via_M,input_fst,fstPair,Rep_first_M,Rep_second_M,Rep_answer_M,work,sndPair,sndPair,fstPair]
      exact NumberRank.run_start_step (load p) t
    rw [step_eval]
    erw [Rep_via_M,Rep_via_M,input_fst,fstPair,Rep.Term_value,Rep_extract_M,Rep_extract_M,
      Rep_first_M,Rep_first_M,Rep_second_M,Rep_answer_M,work,sndPair,sndPair,fstPair,fstPair,
      Rep_second_M,answer_val,sndPair,hl]
  intro r hr
  refine pure_all_M ?_
  erw [join_eval,Rep_via_M,input_fst,answer_val,answer_val,fstPair,sndPair,sndPair,hl,hr]

#print axioms result_succ
end Linked
end StockSponsor.PRA.Delayed
