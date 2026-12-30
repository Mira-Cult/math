import StockSponsorPRADelayedStepPart
import StockSponsorPRADelayedJobBinary
import StockSponsorPRADelayedJobSucc

/-!
**Search terms** · ground jobs | exact start output | successor proof fragment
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

theorem start_ground (w D : M) : result (start (gauge w) D) = pairN Z D := by
  apply finish
  refine dispatch_hit_all_M (i:=0) (by rw [kind_eval,start,fstPair,lit_zero]) rfl ?_
  refine dispatch_hit_all_M (i:=0) ((opcode_field ..).trans (fieldM_node2_0 ..)) rfl ?_
  exact NumberLocal.start_ground w D _ _

theorem step_ground (w v D : M) : result (advance (gauge w) v D) = stepPart w v D := by
  apply finish
  refine dispatch_hit_all_M (i:=1) (by rw [kind_eval,advance,fstPair,lit_one]) rfl ?_
  refine dispatch_hit_all_M (i:=0) ((opcode_field ..).trans (fieldM_node2_0 ..)) rfl ?_
  unfold stepGroundCase
  dsimp only
  apply uncast rfl rfl
  · funext x; simp only [stepGroundIn,make]
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure]
  rw [stepPart_eval,Rep_first_M,Rep_second_M]
  erw [Rep_second_M,Rep_answer_M,advance,sndPair,sndPair,fstPair,sndPair,
    Rep_extract_M,Rep_first_M,Rep_answer_M,sndPair,fstPair,gauge,fieldM_node2_1]

def Offers (t n D T : M) := Delivers D (eApM (ePM O n) (fieldM t 1)) (result (work t (gauge (ePM O n)) D)) T

theorem zero (t n D T : M) (tag : fieldM t 0 = lit 1) (value : fieldM t 1 = eZeroM)
    (mem : memM (sPosM (eApM (ePM O n) eZeroM)) D = O) :
    Offers t n D T := by
  unfold Offers
  rw [result_zero _ _ _ tag,start_ground,value]
  exact idle _ _ _ mem

theorem succ (t n D T : M) (tag : fieldM t 0 = lit 2)
    (value : fieldM t 1 = eSuccM (fieldM (fieldM t 2) 1))
    (ok : Stable (fieldM (fieldM t 2) 1))
    (main : memM (sPosM (step (ePM O n))) D = O)
    (child : let a := fieldM t 2
             let w := ePM O n
             let y := result (work a (gauge w) D)
             Offers a n D (complete (stepPart w (fieldM a 1) (G y)) T)) :
    Offers t n D T := by
  unfold Offers
  rw [result_succ _ _ _ tag,step_ground,value]
  exact stitch child (step_ok _ _ _ _ ok (child.1.mem main) child.2.1)

theorem accept (t n D : M)
    (neg : memM (sNegM (eApM (ePM O n) (fieldM t 1))) D = O)
    (ok : Offers t n D (trClashM (ePM O n) (fieldM t 1))) :
    treeCheckM (body t (ePM O n) D) D = O := by
  rw [body,actual]
  exact ok.2.2 (check_clash ok.2.1 (ok.1.mem neg))

#print axioms zero
#print axioms succ
#print axioms accept
end Linked
end StockSponsor.PRA.Delayed
