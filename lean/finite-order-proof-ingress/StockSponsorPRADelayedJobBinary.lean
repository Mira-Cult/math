import StockSponsorPRADelayedJobResult

/-!
**Search terms** · job result equations | stitched contexts | actual descriptor recursion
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

theorem result_add (t p D : M) (h : fieldM t 0 = lit 3) :
    result (work t p D) = result (work (fieldM t 3) (layer 1 (fieldM t 2) p) D) := by
  have nz := not_empty h (by decide)
  apply finish
  refine dispatch_hit_all_M (i:=2) (by rw [kind_eval,work,fstPair]) rfl ?_
  refine dispatch_hit_all_M (i:=3) ((opcode_field ..).trans h) rfl ?_
  unfold runAddCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [runAddIn,make]
  refine invoke_all_M ?_ (fun _ e => e.trans ?_)
  · rw [work_eval,work_rank,plus_eval,work_rank]
    erw [Rep_first_M,Rep_second_M,Rep_answer_M,work,sndPair,sndPair,fstPair,
      Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_answer_M,sndPair,fstPair]
    exact below_add t (load p) nz
  rw [work_eval,plus_word,Rep_first_M,Rep_second_M]
  erw [Rep_second_M,Rep_answer_M,work,sndPair,sndPair,fstPair,sndPair,
    Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_answer_M,sndPair,fstPair]
  rfl

theorem result_mul (t p D : M) (h : fieldM t 0 = lit 4) :
    result (work t p D) = result (work (fieldM t 3) (layer 2 (fieldM t 2) p) D) := by
  have nz := not_empty h (by decide)
  apply finish
  refine dispatch_hit_all_M (i:=2) (by rw [kind_eval,work,fstPair]) rfl ?_
  refine dispatch_hit_all_M (i:=4) ((opcode_field ..).trans h) rfl ?_
  unfold runMulCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [runMulIn,make]
  refine invoke_all_M ?_ (fun _ e => e.trans ?_)
  · rw [work_eval,work_rank,times_eval,work_rank]
    erw [Rep_first_M,Rep_second_M,Rep_answer_M,work,sndPair,sndPair,fstPair,
      Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_answer_M,sndPair,fstPair]
    exact below_mul t (load p) nz
  rw [work_eval,times_word,Rep_first_M,Rep_second_M]
  erw [Rep_second_M,Rep_answer_M,work,sndPair,sndPair,fstPair,sndPair,
    Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_answer_M,sndPair,fstPair]
  rfl

#print axioms result_add
#print axioms result_mul
end Linked
end StockSponsor.PRA.Delayed
