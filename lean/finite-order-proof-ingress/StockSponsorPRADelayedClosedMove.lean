import StockSponsorPRADelayedEnter

/-!
**Search terms** · closedMove | gauge invariance | oriented clash | signed branches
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

def closedMove (p a b d D : M) :=
  let l := positive p a D
  let r := negative p b (G l)
  complete l (complete r (complete (move p a b d (G r)) (endTree p b)))

theorem closed_eval (p : Rep u gp) (q : Rep u a) (r : Rep u b) (d : Rep u line)
    (z : Rep u C) (x : M) :
    at1 (p.Numerals_closedMove q r d z).out.pr x = closedMove (at1 p.out.pr x)
      (at1 q.out.pr x) (at1 r.out.pr x) (at1 d.out.pr x) (at1 z.out.pr x) := by
  let l := p.Numerals_positive q z
  let f := p.Numerals_negative r l.second
  change at1 (l.Static_plugTree (f.Static_plugTree
    ((p.Numerals_move q r d f.second).Static_plugTree (p.Gauge_endTree r)))).out.pr x = _
  unfold f l
  simp only [complete_eval,positive_eval,negative_eval,Rep_second_M,move_eval,end_eval]
  rfl

theorem close_view (p a D z : M) (h : Delivers D (view p a) z (endTree p a))
    (neg : memM (sNegM (view p a)) D = O) : treeCheckM (complete z (endTree p a)) D = O :=
  h.2.2 (check_clash h.2.1 (h.1.mem neg))

theorem closed_ok (p a b d D : M) (hw : Numeric.Safe Z (top p)) (hc : Clean (col p))
    (ha : Numeric.Safe Z a) (hb : Numeric.Safe Z b)
    (main : memM (sPosM (inv (top p))) D = O)
    (pos : memM (sPosM (eApM (witness p) a)) D = O)
    (neg : memM (sNegM (eApM (witness p) b)) D = O)
    (ok : ∀ H, Keeps D H → lineCheckM d H = O ∧ lineEndsM d = pairN a b) :
    treeCheckM (closedMove p a b d D) D = O := by
  unfold closedMove
  dsimp only
  apply (positive_ok p a D _ hw hc pos).2.2
  have l := positive_ok p a D Z hw hc pos
  apply (negative_ok p b _ _ hw hc (l.1.mem neg)).2.2
  have r := negative_ok p b _ Z hw hc (l.1.mem neg)
  have k := l.1.trans r.1
  have e := ok _ k
  exact close_view p b _ _ (move_ok _ _ _ _ _ _ hw hc ha hb (k.mem main)
    (r.1.mem l.2.1) e.1 e.2) r.2.1

theorem sym_hyp {a b D : M} (h : memM (sPosM (eEqM a b)) D = O) :
    lineCheckM (lnSymM (lnHypM a b)) D = O ∧
    lineEndsM (lnSymM (lnHypM a b)) = pairN b a := by
  have e := lineCheck_hyp h
  constructor
  · rw [lineCheckM_rec]
    simp (config := {decide := true}) only [lnSymM,fieldM_node1_0,fieldM_node1_1,
      StockStackGo.lit_eq,ite_true,ite_false,e.1]
  rw [lineEndsM_rec]
  simp (config := {decide := true}) only [lnSymM,fieldM_node1_0,fieldM_node1_1,
    StockStackGo.lit_eq,ite_true,ite_false,e.2,fstPair,sndPair]

#print axioms closed_eval
#print axioms closed_ok
end
end Linked
end StockSponsor.PRA.Delayed
