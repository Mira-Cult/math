import StockSponsorPRADelayedMovePart

/-!
**Search terms** · gauge transport | move | action column | tester abstraction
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

def move (p a b d D : M) := movePart (top p) (arg p a) (arg p b) (orient p d) D

theorem move_eval (p : Rep u gp) (q : Rep u a) (r : Rep u b) (d : Rep u line)
    (z : Rep u C) (x : M) :
    at1 (p.Numerals_move q r d z).out.pr x = move (at1 p.out.pr x)
      (at1 q.out.pr x) (at1 r.out.pr x) (at1 d.out.pr x) (at1 z.out.pr x) := by
  change at1 (p.Gauge_head.Numerals_movePart (p.Gauge_arg q) (p.Gauge_arg r)
    (p.Gauge_orient d) z).out.pr x = _
  rw [movePart_eval,arg_eval,arg_eval,orient_eval,Rep.Gauge_head,Rep_extract_M]; rfl

theorem move_ok (p a b d D T : M) (hw : Numeric.Safe Z (top p)) (hc : Clean (col p))
    (ha : Numeric.Safe Z a) (hb : Numeric.Safe Z b)
    (main : memM (sPosM (inv (top p))) D = O) (h : memM (sPosM (view p a)) D = O)
    (ok : lineCheckM d D = O) (ends : lineEndsM d = pairN a b) :
    Delivers D (view p b) (move p a b d D) T := by
  have o := (NumberLocal.every (col p) a b d D ok ends (size (col p))).2.2
  exact movePart_ok _ _ _ _ _ _ (ShiftMode.stable hw) (fold_safe _ _ _ hc ha)
    (fold_safe _ _ _ hc hb) main h o.1 o.2

theorem witness_stable (p : M) (hw : Numeric.Safe Z (top p)) (hc : Clean (col p)) :
    Stable (witness p) := by
  apply ShiftMode.stable
  unfold witness
  by_cases h : col p = Z
  · rw [h,condZ]; exact hw
  rw [condNZ h]
  exact ((hw.mono (leZ (S Z))).ap (fold_safe _ _ _ hc (Numeric.safe_literal 0 1 (by decide)))).abs Z

theorem open_view (p a : M) (hw : Numeric.Safe Z (top p)) (hc : Clean (col p)) :
    plugM a Z (view p (slot 0)) = view p a := by
  unfold view arg
  rw [plug_ap,hw.plug,plug_fold _ _ _ hc]
  erw [slot_self _ 0]

theorem view_plus (t p a : M) :
    view (layer 1 t p) a = view p (eAddM (fieldM t 1) a) := by
  unfold view arg col top layer
  rw [fieldM_node4_1,fieldM_node4_2,fold_cons,argOnce,fstPair,sndPair]
  exact congrArg _ (congrArg _ (condZ ..))

theorem view_times (t p a : M) :
    view (layer 2 t p) a = view p (eMulM (fieldM t 1) a) := by
  unfold view arg col top layer
  rw [fieldM_node4_1,fieldM_node4_2,fold_cons,argOnce,fstPair,sndPair]
  erw [condNZ (Equations.nz Z)]

theorem view_hold (c p a : M) :
    view (hold c p) a = view p (eAddM c a) := by
  unfold view arg col top hold
  rw [fieldM_node4_1,fieldM_node4_2,fold_cons,argOnce,fstPair,sndPair,condZ]

#print axioms move_eval
#print axioms move_ok
#print axioms witness_stable
#print axioms open_view
end Linked
end StockSponsor.PRA.Delayed
