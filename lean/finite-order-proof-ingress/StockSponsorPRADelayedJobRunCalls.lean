import StockSponsorPRADelayedJobCalls

/-!
**Search terms** · job call bounds | actual run dispatch | carry and saved contexts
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

private theorem param {Y : Type} (a b : Y → Nat) (x y : M) :
    at1 (Static.input (fun z => Aperture.Batch.encode (a z) (b z))).fst.pr (pairN x y) = x := by
  rw [Calc_fst_M,Calc_input_M,fstPair]

theorem runOld_calls (t p D : M) :
    Calls runOldCase.box (work t p D) := by
  unfold Calls runOldCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [runOldIn,make]
  refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => ?_)
  · refine invoke_all_M ?_ (fun _ _ => trivial)
    rw [start_eval,rank_start,work_rank]
    erw [Rep_first_M,Rep_second_M,Rep_answer_M,work,sndPair,sndPair,fstPair]
    exact NumberRank.run_start_step (load p) t
  refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M trivial)
  refine clause_before_all_M ?_
  rw [param]
  refine invoke_all_M ?_ (fun _ _ => trivial)
  rw [step_eval,rank_advance,work_rank]
  erw [Rep_first_M,Rep_second_M,Rep_answer_M,work,sndPair,sndPair,fstPair]
  exact NumberRank.run_start_step (load p) t

theorem runZero_calls (t p D : M) :
    Calls runZeroCase.box (work t p D) := by
  unfold Calls runZeroCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [runZeroIn,make]
  refine invoke_all_M ?_ (fun _ _ => trivial)
  rw [start_eval,rank_start,work_rank]
  erw [Rep_first_M,Rep_second_M,Rep_answer_M,work,sndPair,sndPair,fstPair]
  exact NumberRank.run_start_step (load p) t

theorem runSucc_calls (t p D : M) (nz : t ≠ Z) :
    Calls runSuccCase.box (work t p D) := by
  unfold Calls runSuccCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [runSuccIn,make]
  refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => ?_)
  · refine invoke_all_M ?_ (fun _ _ => trivial)
    rw [work_eval,work_rank,work_rank]
    erw [Rep_first_M,Rep_second_M,Rep_answer_M,work,sndPair,sndPair,fstPair,Rep_extract_M,Rep_first_M,Rep_answer_M,sndPair,fstPair]
    exact below_succ t (load p) nz
  refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M trivial)
  refine invoke_all_M ?_ (fun _ _ => trivial)
  rw [step_eval,rank_advance,work_rank]
  erw [Rep_via_M,param,Rep_first_M,Rep_second_M,Rep_answer_M,work,sndPair,sndPair,fstPair]
  exact NumberRank.run_start_step (load p) t

theorem runAdd_calls (t p D : M) (nz : t ≠ Z) :
    Calls runAddCase.box (work t p D) := by
  unfold Calls runAddCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [runAddIn,make]
  refine invoke_all_M ?_ (fun _ _ => trivial)
  rw [work_eval,work_rank,plus_eval,work_rank]
  erw [Rep_first_M,Rep_second_M,Rep_answer_M,work,sndPair,sndPair,fstPair,
    Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_answer_M,sndPair,fstPair]
  exact below_add t (load p) nz

theorem runMul_calls (t p D : M) (nz : t ≠ Z) :
    Calls runMulCase.box (work t p D) := by
  unfold Calls runMulCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [runMulIn,make]
  refine invoke_all_M ?_ (fun _ _ => trivial)
  rw [work_eval,work_rank,times_eval,work_rank]
  erw [Rep_first_M,Rep_second_M,Rep_answer_M,work,sndPair,sndPair,fstPair,
    Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_answer_M,sndPair,fstPair]
  exact below_mul t (load p) nz

#print axioms runOld_calls
#print axioms runSucc_calls
#print axioms runAdd_calls
#print axioms runMul_calls
end Linked
end StockSponsor.PRA.Delayed
