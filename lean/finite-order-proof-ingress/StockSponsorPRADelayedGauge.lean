import StockSponsorPRADelayedGround
import StockSponsorPRADelayedShiftFixed
import StockSponsorPRADelayedNumberOrientation

/-!
**Search terms** · numerical gauges | action column | oriented line | drawn predicate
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

open NumberLocal (argPR linePR score argOnce)
variable {gp : X → Gauge} {line : X → Line}

def fold (xs a : M) := G (score argPR (size xs) xs a)
def top (p : M) := fieldM p 1
def col (p : M) := fieldM p 2
def arg (p a : M) := fold (col p) a
def orient (p d : M) := G (score linePR (size (col p)) (col p) d)
def view (p a : M) := eApM (top p) (arg p a)
def witness (p : M) := cond (col p) (top p) (eAbsM Z (view p (slot 0)))
def endTree (p a : M) := trClashM (top p) (arg p a)

theorem fold_zero (a : M) : fold Z a = a := by
  rw [fold,StockModelOrderedCat.size,lenPR_Z,score,runZ,sndPair]

theorem fold_cons (r xs a : M) : fold (consN r xs) a = fold xs (argOnce r a) := by
  unfold fold score
  rw [StockModelOrderedCat.size_cons,show S (StockModelOrderedCat.size xs) = S Z ⊕ₚ StockModelOrderedCat.size xs by rw [addSucc,addZero],
    run_add,runS,runZ,NumberLocal.fold_one,tailCons,headCons,NumberLocal.arg_eval]

theorem arg_eval (p : Rep u gp) (v : Rep u a) (x : M) :
    at1 (p.Gauge_arg v).out.pr x = arg (at1 p.out.pr x) (at1 v.out.pr x) := by
  unfold Rep.Gauge_arg
  dsimp only
  erw [Rep_foldLeft_M,Rep.Gauge_column,Rep_extract_M]; rfl

theorem orient_eval (p : Rep u gp) (v : Rep u line) (x : M) :
    at1 (p.Gauge_orient v).out.pr x = orient (at1 p.out.pr x) (at1 v.out.pr x) := by
  unfold Rep.Gauge_orient
  dsimp only
  erw [Rep_foldLeft_M,Rep.Gauge_column,Rep_extract_M]; rfl

theorem drawn_eval (p : Rep u gp) (x : M) :
    at1 p.Gauge_drawn.out.pr x = Z ↔ col (at1 p.out.pr x) = Z := by
  unfold Rep.Gauge_drawn Rep.not Rep.uncons
  rw [Calc_change_M,Calc_pick_M,Calc_change_M,Calc_pick_M,Rep.Gauge_column,Rep_extract_M,
      Calc_K_M,Calc_K_M,lit_zero,lit_one]
  unfold col O
  split <;> simp_all only [Equations.nz,ite_false,ite_true,eq_self]

theorem view_eval (p : Rep u gp) (v : Rep u a) (x : M) :
    at1 (p.Gauge_view v).out.pr x = view (at1 p.out.pr x) (at1 v.out.pr x) := by
  change at1 (p.Gauge_head.E_ap (p.Gauge_arg v)).out.pr x = _
  rw [Rep_E_ap_M,arg_eval,Rep.Gauge_head,Rep_extract_M]; rfl

theorem end_eval (p : Rep u gp) (v : Rep u a) (x : M) :
    at1 (p.Gauge_endTree v).out.pr x = endTree (at1 p.out.pr x) (at1 v.out.pr x) := by
  change at1 (p.Gauge_head.Tree_clash (p.Gauge_arg v)).out.pr x = _
  rw [Closing.Tree_clash_val,arg_eval,Rep.Gauge_head,Rep_extract_M]; rfl

theorem witness_eval (p : Rep u gp) (x : M) :
    at1 p.Gauge_witness.out.pr x = witness (at1 p.out.pr x) := by
  rw [Rep.Gauge_witness,Key.bit,drawn_eval,Rep_E_abs_M,view_eval,Numeric.slot_eval,
    Rep_K_M,lit_zero,Rep.Gauge_head,Rep_extract_M,witness]
  split
  · rename_i h; rw [h,condZ]; rfl
  · rename_i h; rw [condNZ h]; rfl

#print axioms fold_cons
#print axioms witness_eval
#print axioms orient_eval
end Linked
end StockSponsor.PRA.Delayed
