import StockSponsorPRADelayedMove

/-!
**Search terms** · followAdd | followMul | stepAdd | stepMul | reverse arithmetic lines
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
def followAdd (p a z : M) := joinPieces z (move p a (eAddM a eZeroM) (lnSymM (lnAddZM a)) (G z))

theorem followAdd_eval (p : Rep u gp) (q : Rep u a) (z : Rep u s) (x : M) :
    at1 (p.Numerals_followAdd q z).out.pr x =
      followAdd (at1 p.out.pr x) (at1 q.out.pr x) (at1 z.out.pr x) := by
  change at1 (z.Static_stitch (p.Numerals_move q (q.E_add Rep.E_zero) q.Line_addZ.Line_sym z.second)).out.pr x = _
  rw [join_eval,move_eval,Rep_second_M,Rep.Line_sym,args1_M,Rep.Line_addZ,args1_M]
  simp only [Rep_E_zero_M,Rep_E_add_M]
  rfl

theorem followAdd_line (a D : M) :
    lineCheckM (lnSymM (lnAddZM a)) D = O ∧
    lineEndsM (lnSymM (lnAddZM a)) = pairN a (eAddM a eZeroM) := by
  constructor
  all_goals first | rw [lineCheckM_rec] | rw [lineEndsM_rec]
  all_goals simp (config := {decide := true}) only [lnSymM,fieldM_node1_0,fieldM_node1_1,
    StockStackGo.lit_eq,ite_true,ite_false]
  all_goals first | rw [lineCheckM_rec] | rw [lineEndsM_rec]
  all_goals simp (config := {decide := true}) only [lnAddZM,fieldM_node1_0,fieldM_node1_1,
    StockStackGo.lit_eq,ite_true,ite_false,fstPair,sndPair]

#print axioms followAdd_eval
#print axioms followAdd_line

def followMul (p a z : M) := joinPieces z (move p eZeroM (eMulM a eZeroM) (lnSymM (lnMulZM a)) (G z))

theorem followMul_eval (p : Rep u gp) (q : Rep u a) (z : Rep u s) (x : M) :
    at1 (p.Numerals_followMul q z).out.pr x =
      followMul (at1 p.out.pr x) (at1 q.out.pr x) (at1 z.out.pr x) := by
  change at1 (z.Static_stitch (p.Numerals_move Rep.E_zero (q.E_mul Rep.E_zero) q.Line_mulZ.Line_sym z.second)).out.pr x = _
  rw [join_eval,move_eval,Rep_second_M,Rep.Line_sym,args1_M,Rep.Line_mulZ,args1_M]
  simp only [Rep_E_zero_M,Rep_E_mul_M]
  rfl

theorem followMul_line (a D : M) :
    lineCheckM (lnSymM (lnMulZM a)) D = O ∧
    lineEndsM (lnSymM (lnMulZM a)) = pairN eZeroM (eMulM a eZeroM) := by
  constructor
  all_goals first | rw [lineCheckM_rec] | rw [lineEndsM_rec]
  all_goals simp (config := {decide := true}) only [lnSymM,fieldM_node1_0,fieldM_node1_1,
    StockStackGo.lit_eq,ite_true,ite_false]
  all_goals first | rw [lineCheckM_rec] | rw [lineEndsM_rec]
  all_goals simp (config := {decide := true}) only [lnMulZM,fieldM_node1_0,fieldM_node1_1,
    StockStackGo.lit_eq,ite_true,ite_false,fstPair,sndPair]

#print axioms followMul_eval
#print axioms followMul_line

def stepAdd (p a v z : M) := joinPieces z (move p (eSuccM (eAddM a v)) (eAddM a (eSuccM v)) (lnSymM (lnAddSM a v)) (G z))

theorem stepAdd_eval (p : Rep u gp) (q : Rep u a) (r : Rep u b) (z : Rep u s) (x : M) :
    at1 (p.Numerals_stepAdd q r z).out.pr x =
      stepAdd (at1 p.out.pr x) (at1 q.out.pr x) (at1 r.out.pr x) (at1 z.out.pr x) := by
  change at1 (z.Static_stitch (p.Numerals_move (q.E_add r).E_succ (q.E_add r.E_succ) (q.Line_addS r).Line_sym z.second)).out.pr x = _
  rw [join_eval,move_eval,Rep_second_M,Rep.Line_sym,args1_M,Rep.Line_addS,args2_M]
  simp only [Rep_E_succ_M,Rep_E_add_M]
  rfl

theorem stepAdd_line (a v D : M) :
    lineCheckM (lnSymM (lnAddSM a v)) D = O ∧
    lineEndsM (lnSymM (lnAddSM a v)) = pairN (eSuccM (eAddM a v)) (eAddM a (eSuccM v)) := by
  constructor
  all_goals first | rw [lineCheckM_rec] | rw [lineEndsM_rec]
  all_goals simp (config := {decide := true}) only [lnSymM,fieldM_node1_0,fieldM_node1_1,
    StockStackGo.lit_eq,ite_true,ite_false]
  all_goals first | rw [lineCheckM_rec] | rw [lineEndsM_rec]
  all_goals simp (config := {decide := true}) only [lnAddSM,fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,
    StockStackGo.lit_eq,ite_true,ite_false,fstPair,sndPair]

#print axioms stepAdd_eval
#print axioms stepAdd_line

def stepMul (p a v z : M) := joinPieces z (move p (eAddM (eMulM a v) a) (eMulM a (eSuccM v)) (lnSymM (lnMulSM a v)) (G z))

theorem stepMul_eval (p : Rep u gp) (q : Rep u a) (r : Rep u b) (z : Rep u s) (x : M) :
    at1 (p.Numerals_stepMul q r z).out.pr x =
      stepMul (at1 p.out.pr x) (at1 q.out.pr x) (at1 r.out.pr x) (at1 z.out.pr x) := by
  change at1 (z.Static_stitch (p.Numerals_move ((q.E_mul r).E_add q) (q.E_mul r.E_succ) (q.Line_mulS r).Line_sym z.second)).out.pr x = _
  rw [join_eval,move_eval,Rep_second_M,Rep.Line_sym,args1_M,Rep.Line_mulS,args2_M]
  simp only [Rep_E_succ_M,Rep_E_mul_M,Rep_E_add_M]
  rfl

theorem stepMul_line (a v D : M) :
    lineCheckM (lnSymM (lnMulSM a v)) D = O ∧
    lineEndsM (lnSymM (lnMulSM a v)) = pairN (eAddM (eMulM a v) a) (eMulM a (eSuccM v)) := by
  constructor
  all_goals first | rw [lineCheckM_rec] | rw [lineEndsM_rec]
  all_goals simp (config := {decide := true}) only [lnSymM,fieldM_node1_0,fieldM_node1_1,
    StockStackGo.lit_eq,ite_true,ite_false]
  all_goals first | rw [lineCheckM_rec] | rw [lineEndsM_rec]
  all_goals simp (config := {decide := true}) only [lnMulSM,fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,
    StockStackGo.lit_eq,ite_true,ite_false,fstPair,sndPair]

#print axioms stepMul_eval
#print axioms stepMul_line
end Linked
end StockSponsor.PRA.Delayed
