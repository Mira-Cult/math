import StockSponsorPRADelayedIndAt

/-!
**Search terms** · indTree | entering zero and successor | checked continuations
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

theorem start_frame (p D T : M) (hw : Numeric.Safe Z (top p)) (hc : Clean (col p)) :
    let z := startAt p D
    let n := sNegM (eApM (witness p) eZeroM)
    Keeps D (G z) ∧ memM (sNegM (view p eZeroM)) (G z) = O ∧
    (treeCheckM T (G z) = O → treeCheckM (complete z T) (consN n D) = O) := by
  have h := negative_ok p eZeroM _ T hw hc (inside _ D)
  exact ⟨(keeps_push ..).trans h.1,h.2⟩

theorem step_frame (p D T : M) (hw : Numeric.Safe Z (top p)) (hc : Clean (col p)) :
    let z := stepAt p D
    let a := indAt p D
    Keeps D (G z) ∧ memM (sPosM (view p a)) (G z) = O ∧
    memM (sNegM (view p (eSuccM a))) (G z) = O ∧
    (treeCheckM T (G z) = O → treeCheckM (complete z T) (successorFrame p D) = O) := by
  let a := indAt p D
  let H := successorFrame p D
  let l := positive p a H
  let r := negative p (eSuccM a) (G l)
  have keep : Keeps D H := by
    iterate 6 apply Keeps.push
    exact keeps_self _
  have left := positive_ok p a H (complete r T) hw hc (memM_cons_tail (inside ..))
  have right := negative_ok p (eSuccM a) (G l) T hw hc (left.1.mem (inside ..))
  dsimp only [stepAt]
  rw [complete_join,joinPieces,sndPair]
  exact ⟨(keep.trans left.1).trans right.1,right.1.mem left.2.1,right.2.1,
    fun h => left.2.2 (right.2.2 h)⟩

theorem open_raw (w a : M) (hw : Stable w) :
    plugM a Z (raw w) = arrM (eApM w a) (eApM w (eSuccM a)) := by
  rw [raw,hw.2,plug_arr,plug_ap,plug_ap,plug_succ,hw.1.plug]
  erw [slot_self _ 0]

theorem indTree_ok (p D l r : M) (hw : Numeric.Safe Z (top p)) (hc : Clean (col p))
    (neg : memM (sNegM (ind (witness p))) D = O)
    (left : Delivers (G (startAt p D)) (view p eZeroM) l (endTree p eZeroM))
    (right : Delivers (G (stepAt p D)) (view p (eSuccM (indAt p D))) r
      (endTree p (eSuccM (indAt p D)))) :
    treeCheckM (indTree p D l r) D = O := by
  unfold indTree
  dsimp only
  apply check_offer neg
  · have f := start_frame p D (complete l (endTree p eZeroM)) hw hc
    exact f.2.2 (close_view p _ _ _ left f.2.1)
  apply Closing.check_fresh (inside ..) (Closing.bound_ok (inside ..))
  rw [open_raw _ _ (witness_stable p hw hc)]
  apply right_ok _ _ _ _ (inside ..)
  have f := step_frame p D (complete r (endTree p (eSuccM (indAt p D)))) hw hc
  exact f.2.2.2 (close_view p _ _ _ right f.2.2.1)

#print axioms indTree_ok
#print axioms step_frame
end
end Linked
end StockSponsor.PRA.Delayed
