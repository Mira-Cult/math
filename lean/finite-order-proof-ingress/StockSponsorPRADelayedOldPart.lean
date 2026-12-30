import StockSponsorPRADelayedIndTree

/-!
**Search terms** · oldPart | input numeral | guardAt | oldAt | positive predicate entry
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

def guardAt (p x D : M) :=
  let g := base (witness p)
  let a := eApM (witness p) x
  consN (sNegM g) (consN (sNegM (eConjM g (eNegM a))) (consN (sPosM (arrM g a)) D))

def oldAt (p x D : M) := consN (sNegM (ind (witness p))) (guardAt p x D)

theorem old_keep (p x D : M) : Keeps D (oldAt p x D) := by
  iterate 4 apply Keeps.push
  exact keeps_self _

def oldPart (p x D l r : M) :=
  let w := witness p
  let g := base w
  let a := eApM w x
  let H := rightT g a (consN (sPosM (arrM g a)) D)
  let proof := trAndFM (inv w) (ind w) (invTree p (consN (sNegM (inv w)) (guardAt p x D)))
    (indTree p (oldAt p x D) l r)
  let z := positive p x H
  pairN (consN (node3M 4 O (testBody x) w) (consN (node1M 0 (eConjM g (eNegM a)))
    (consN (node3M 3 g (eNegM a) proof) (consN (node1M 1 a) (F z))))) (G z)

theorem guardAt_eval (p : Rep u gp) (q : Rep u a) (z : Rep u C) (k : M) :
    at1 (p.Numerals_guardAt q z).out.pr k =
      guardAt (at1 p.out.pr k) (at1 q.out.pr k) (at1 z.out.pr k) := by
  let w := p.Gauge_witness
  let g := w.E_invariant.E_conj w.E_induct
  let v := w.E_ap q
  change at1 (g.Signed_neg.cons ((g.E_conj v.E_neg).Signed_neg.cons
    ((g.E_arr v).Signed_pos.cons z))).out.pr k = _
  unfold v g w
  simp only [Rep_cons_M,Rep_Signed_neg_M,Rep_Signed_pos_M,Rep_E_conj_M,Rep_E_neg_M,
    arr_rep,Rep_E_ap_M,inv_eq,ind_eq,witness_eval]
  rfl

theorem oldAt_eval (p : Rep u gp) (q : Rep u a) (z : Rep u C) (k : M) :
    at1 (p.Numerals_oldAt q z).out.pr k =
      oldAt (at1 p.out.pr k) (at1 q.out.pr k) (at1 z.out.pr k) := by
  change at1 (p.Gauge_witness.E_induct.Signed_neg.cons (p.Numerals_guardAt q z)).out.pr k = _
  rw [Rep_cons_M,Rep_Signed_neg_M,ind_eq,witness_eval,guardAt_eval]; rfl

theorem oldPart_eval {t : X → Piece} (p : Rep u gp) (q : Rep u a) (z : Rep u C)
    (l : Rep u s) (r : Rep u t) (k : M) :
    at1 (p.Numerals_oldPart q z l r).out.pr k =
      oldPart (at1 p.out.pr k) (at1 q.out.pr k) (at1 z.out.pr k)
        (at1 l.out.pr k) (at1 r.out.pr k) := by
  let w := p.Gauge_witness
  let i := w.E_invariant
  let j := w.E_induct
  let g := i.E_conj j
  let v := w.E_ap q
  let H := g.StockPALeavesSymbolicSix_rightT v ((g.E_arr v).Signed_pos.cons z)
  let L := p.Numerals_invTree (i.Signed_neg.cons (p.Numerals_guardAt q z))
  let R := p.Numerals_indTree (p.Numerals_oldAt q z) l r
  let h := i.Tree_andF j L R
  let y := p.Numerals_positive q H
  let caps := ((Rep.K 1).Cap_allT q.StockPALeavesSymbolicThree_testBody w).cons
    ((g.E_conj v.E_neg).Cap_notT.cons ((g.Cap_andF v.E_neg h).cons (v.Cap_notF.cons y.first)))
  change at1 (caps.pair y.second).out.pr k = _
  unfold caps y h R L H v g j i w
  simp only [Rep_pair_M,Rep_cons_M,Rep_first_M,Rep_second_M,cap_allT,cap_notT,cap_andF,cap_notF,
    Closing.Tree_andF_val,invTree_eval,indTree_eval,guardAt_eval,oldAt_eval,positive_eval,
    rightT_eval,Rep_Signed_neg_M,Rep_Signed_pos_M,arr_rep,Rep_E_conj_M,Rep_E_neg_M,Rep_E_ap_M,
    test_eq,inv_eq,ind_eq,witness_eval,Rep_K_M]
  rfl

theorem test_stable (x w : M) (hx : Stable x) (hw : Stable w) :
    plugM w Z (testBody x) = arrM (base w) (eApM w x) := by
  unfold testBody base inv ind step
  rw [slot_rise,slot_rise,hx.2]
  simp only [plug_arr,Numeric.plug_conj,plug_ap,Numeric.plug_all,Numeric.plug_zero,
    Numeric.plug_eq,plug_succ,hx.1.plug]
  erw [slot_self _ 2,slot_self _ 1,slot_self _ 0,Numeric.slot_unchanged _ 1 2 (by decide),
    Numeric.slot_unchanged _ 0 2 (by decide),Numeric.slot_unchanged _ 0 1 (by decide)]
  rw [hw.2,hw.2]

#print axioms oldPart_eval
#print axioms test_stable

theorem oldPart_ok (p x D l r T : M) (hw : Numeric.Safe Z (top p)) (hc : Clean (col p))
    (hx : Stable x) (main : memM (sPosM (inv (top p))) D = O)
    (guard : memM (sPosM (Numeric.isNat x)) D = O)
    (left : Delivers (G (startAt p (oldAt p x D))) (view p eZeroM) l (endTree p eZeroM))
    (right : let A := oldAt p x D
             let a := eSuccM (indAt p A)
             Delivers (G (stepAt p A)) (view p a) r (endTree p a)) :
    Delivers D (view p x) (oldPart p x D l r) T := by
  let w := witness p
  let a := eApM w x
  let g := base w
  let H := rightT g a (consN (sPosM (arrM g a)) D)
  have keep : Keeps D H := by
    iterate 4 apply Keeps.push
    exact keeps_self _
  have y := positive_ok p x H T hw hc (inside ..)
  have st := witness_stable p hw hc
  dsimp only [Delivers,oldPart]
  rw [sndPair,complete_pair]
  refine ⟨keep.trans y.1,y.2.1,?_⟩
  intro good
  simp only [apply_cons,wrap_allT,wrap_notT,wrap_andF,wrap_notF]
  rw [outer] at guard
  apply check_inst guard ((termOkM_iff ..).mpr st.1)
  rw [test_stable _ _ hx st]
  apply use_imp (inside ..) _ (y.2.2 good)
  apply check_offer (inside ..)
  · apply invTree_ok _ _ hw hc _ (inside ..)
    iterate 4 apply memM_cons_tail
    exact main
  exact indTree_ok p _ _ _ hw hc (inside ..) left right

def linkedPart (p x y d D l r : M) :=
  let s := oldPart p x D l r
  if x = y then s else joinPieces s (move p x y d (G s))

theorem linked_eval {t : X → Piece} (p : Rep u gp) (q : Rep u a) (v : Rep u b)
    (d : Rep u line) (z : Rep u C) (l : Rep u s) (r : Rep u t) (k : M) :
    at1 (p.Numerals_linkedPart q v d z l r).out.pr k =
      linkedPart (at1 p.out.pr k) (at1 q.out.pr k) (at1 v.out.pr k) (at1 d.out.pr k)
        (at1 z.out.pr k) (at1 l.out.pr k) (at1 r.out.pr k) := by
  let h := p.Numerals_oldPart q z l r
  change at1 (q.ifE v h (h.Static_stitch (p.Numerals_move q v d h.second))).out.pr k = _
  unfold h Rep.ifE Rep.pick
  rw [Calc_change_M,Calc_pick_M,join_eval,move_eval,Rep_second_M,oldPart_eval]
  rfl

#print axioms oldPart_ok
#print axioms linked_eval
end
end Linked
end StockSponsor.PRA.Delayed
