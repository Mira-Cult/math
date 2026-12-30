import StockSponsorPRADelayedJobAdvance

/-!
**Search terms** · tester entry | positive negative | beta contraction | exact continuation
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

theorem complete_eval {t : X → Tree} (z : Rep u s) (q : Rep u t) (x : M) :
    at1 (z.Static_plugTree q).out.pr x = complete (at1 z.out.pr x) (at1 q.out.pr x) := by
  unfold Rep.Static_plugTree
  rw [Rep_foldRight_M,Rep_first_M]; rfl

noncomputable def positive (p a D : M) := if col p = Z then pairN Z D else
  pairN (consN (node3M 6 Z (view p (slot 0)) a) Z) (consN (sPosM (view p a)) D)

theorem positive_eval (p : Rep u gp) (q : Rep u a) (z : Rep u C) (x : M) :
    at1 (p.Numerals_positive q z).out.pr x =
      positive (at1 p.out.pr x) (at1 q.out.pr x) (at1 z.out.pr x) := by
  change at1 (p.Gauge_drawn.ifBit
    ((((Rep.K 0).Cap_betaT (p.Gauge_view (Rep.K 0).E_slot) q).cons Rep.nil).pair
    ((p.Gauge_view q).Signed_pos.cons z)) (Rep.nil.pair z)).out.pr x = _
  rw [Key.bit,drawn_eval]
  simp only [Rep_pair_M,Rep_nil_M,Rep_cons_M,cap_betaT,Rep_Signed_pos_M,view_eval,
    Numeric.slot_eval,Rep_K_M,lit_zero]
  rfl

theorem positive_ok (p a D T : M) (hw : Numeric.Safe Z (top p)) (hc : Clean (col p))
    (h : memM (sPosM (eApM (witness p) a)) D = O) :
    let z := positive p a D
    Keeps D (G z) ∧ memM (sPosM (view p a)) (G z) = O ∧
      (treeCheckM T (G z) = O → treeCheckM (complete z T) D = O) := by
  unfold witness at h
  unfold positive
  split
  · rename_i e
    rw [e,condZ] at h
    dsimp only
    rw [sndPair,complete_pair,apply_nil,view,arg,e,fold_zero]
    exact ⟨keeps_self _,h,id⟩
  rename_i e
  rw [condNZ e] at h
  dsimp only
  rw [sndPair,complete_pair,apply_cons,apply_nil,wrap_betaT]
  refine ⟨keeps_push ..,inside ..,fun good => treeCheck_betaT h ?_⟩
  rw [open_view _ _ hw hc]
  exact good

#print axioms positive_eval
#print axioms positive_ok

noncomputable def negative (p a D : M) := if col p = Z then pairN Z D else
  pairN (consN (node3M 7 Z (view p (slot 0)) a) Z) (consN (sNegM (view p a)) D)

theorem negative_eval (p : Rep u gp) (q : Rep u a) (z : Rep u C) (x : M) :
    at1 (p.Numerals_negative q z).out.pr x =
      negative (at1 p.out.pr x) (at1 q.out.pr x) (at1 z.out.pr x) := by
  change at1 (p.Gauge_drawn.ifBit
    ((((Rep.K 0).Cap_betaF (p.Gauge_view (Rep.K 0).E_slot) q).cons Rep.nil).pair
    ((p.Gauge_view q).Signed_neg.cons z)) (Rep.nil.pair z)).out.pr x = _
  rw [Key.bit,drawn_eval]
  simp only [Rep_pair_M,Rep_nil_M,Rep_cons_M,cap_betaF,Rep_Signed_neg_M,view_eval,
    Numeric.slot_eval,Rep_K_M,lit_zero]
  rfl

theorem negative_ok (p a D T : M) (hw : Numeric.Safe Z (top p)) (hc : Clean (col p))
    (h : memM (sNegM (eApM (witness p) a)) D = O) :
    let z := negative p a D
    Keeps D (G z) ∧ memM (sNegM (view p a)) (G z) = O ∧
      (treeCheckM T (G z) = O → treeCheckM (complete z T) D = O) := by
  unfold witness at h
  unfold negative
  split
  · rename_i e
    rw [e,condZ] at h
    dsimp only
    rw [sndPair,complete_pair,apply_nil,view,arg,e,fold_zero]
    exact ⟨keeps_self _,h,id⟩
  rename_i e
  rw [condNZ e] at h
  dsimp only
  rw [sndPair,complete_pair,apply_cons,apply_nil,wrap_betaF]
  refine ⟨keeps_push ..,inside ..,fun good => treeCheck_betaF h ?_⟩
  rw [open_view _ _ hw hc]
  exact good

#print axioms negative_eval
#print axioms negative_ok
end Linked
end StockSponsor.PRA.Delayed
