import StockSponsorPRADelayedInvTree

/-!
**Search terms** · indAt | startAt | stepAt | saved induction frames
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

def indAt (p D : M) := ePM Z (brRoofM (consN (sNegM (step (witness p))) D))
def startAt (p D : M) := negative p eZeroM (consN (sNegM (eApM (witness p) eZeroM)) D)
def successorFrame (p D : M) :=
  let w := witness p
  let a := indAt p D
  let x := eApM w a
  let y := eApM w (eSuccM a)
  rightF x y (consN (sNegM (arrM x y)) (consN (sNegM (step w)) D))
def stepAt (p D : M) :=
  let a := indAt p D
  let l := positive p a (successorFrame p D)
  joinPieces l (negative p (eSuccM a) (G l))

theorem indAt_eval (p : Rep u gp) (z : Rep u C) (k : M) :
    at1 (p.Numerals_indAt z).out.pr k = indAt (at1 p.out.pr k) (at1 z.out.pr k) := by
  change at1 ((Rep.K 0).E_p
    (p.Gauge_witness.StockPALeavesSymbolicThree_stepBody.Signed_neg.cons z).RichGentzen_bound).out.pr k = _
  rw [Rep_E_p_M,rep_bound,Rep_cons_M,Rep_Signed_neg_M,step_eq,witness_eval,Rep_K_M]; rfl

theorem startAt_eval (p : Rep u gp) (z : Rep u C) (k : M) :
    at1 (p.Numerals_startAt z).out.pr k = startAt (at1 p.out.pr k) (at1 z.out.pr k) := by
  change at1 (p.Numerals_negative Rep.E_zero
    ((p.Gauge_witness.E_ap Rep.E_zero).Signed_neg.cons z)).out.pr k = _
  rw [negative_eval,Rep_cons_M,Rep_Signed_neg_M,Rep_E_ap_M,witness_eval,Rep_E_zero_M]; rfl

theorem stepAt_eval (p : Rep u gp) (z : Rep u C) (k : M) :
    at1 (p.Numerals_stepAt z).out.pr k = stepAt (at1 p.out.pr k) (at1 z.out.pr k) := by
  let w := p.Gauge_witness
  let a := p.Numerals_indAt z
  let x := w.E_ap a
  let y := w.E_ap a.E_succ
  let D := w.StockPALeavesSymbolicThree_stepBody.Signed_neg.cons z
  let H := x.StockPALeavesSymbolicThree_rightF y ((x.E_arr y).Signed_neg.cons D)
  let l := p.Numerals_positive a H
  change at1 (l.Static_stitch (p.Numerals_negative a.E_succ l.second)).out.pr k = _
  unfold l H D x y a w
  simp only [join_eval,positive_eval,negative_eval,Rep_second_M,rightF_eval,Rep_cons_M,
    Rep_Signed_neg_M,arr_rep,Rep_E_ap_M,Rep_E_succ_M,indAt_eval,step_eq,witness_eval]
  rfl

def indTree (p D l r : M) :=
  let w := witness p
  let a := indAt p D
  let n := brRoofM (consN (sNegM (step w)) D)
  let left := complete (startAt p D) (complete l (endTree p eZeroM))
  let right := complete (stepAt p D) (complete r (endTree p (eSuccM a)))
  trAndFM (eApM w eZeroM) (step w) left
    (trFreshM Z (raw w) n (impF (eApM w a) (eApM w (eSuccM a)) right))

theorem raw_eval (q : Rep u a) (k : M) :
    at1 q.StockPALeavesSymbolicSix_stepRaw.out.pr k = raw (at1 q.out.pr k) := by
  let x := (Rep.K 0).E_up q
  let i := (Rep.K (u:=u) 0).E_slot
  change at1 ((x.E_ap i).E_arr (x.E_ap i.E_succ)).out.pr k = _
  unfold x i
  rw [arr_rep,Rep_E_ap_M,Rep_E_ap_M,Rep_E_succ_M,Numeric.up_eval,Numeric.slot_eval,Rep_K_M]; rfl

theorem indTree_eval {t : X → Piece} (p : Rep u gp) (z : Rep u C) (l : Rep u s)
    (r : Rep u t) (k : M) :
    at1 (p.Numerals_indTree z l r).out.pr k =
      indTree (at1 p.out.pr k) (at1 z.out.pr k) (at1 l.out.pr k) (at1 r.out.pr k) := by
  let w := p.Gauge_witness
  let a := p.Numerals_indAt z
  let x := w.E_ap a
  let y := w.E_ap a.E_succ
  let h := w.StockPALeavesSymbolicThree_stepBody
  let n := (h.Signed_neg.cons z).RichGentzen_bound
  let L := (p.Numerals_startAt z).Static_plugTree (l.Static_plugTree (p.Gauge_endTree Rep.E_zero))
  let R := (p.Numerals_stepAt z).Static_plugTree (r.Static_plugTree (p.Gauge_endTree a.E_succ))
  change at1 ((w.E_ap Rep.E_zero).Tree_andF h L
    ((Rep.K 0).Tree_fresh w.StockPALeavesSymbolicSix_stepRaw n
      (x.StockPALeavesSymbolicThree_impF y R))).out.pr k = _
  unfold L R n h x y a w
  simp only [Closing.Tree_andF_val,Closing.Tree_fresh_val,impF_eval,complete_eval,
    startAt_eval,stepAt_eval,indAt_eval,end_eval,Rep_E_ap_M,Rep_E_zero_M,Rep_E_succ_M,
    rep_bound,Rep_cons_M,Rep_Signed_neg_M,step_eq,raw_eval,Rep_K_M,witness_eval]
  rfl

#print axioms indTree_eval
#print axioms stepAt_eval
end
end Linked
end StockSponsor.PRA.Delayed
