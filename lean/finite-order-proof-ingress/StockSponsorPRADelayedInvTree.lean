import StockSponsorPRADelayedClosedMove

/-!
**Search terms** · invTree | two fresh parameters | signed implications | invariant tester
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

-- Same constructor expansion as ExtWire.impF and ExtWire.rightF, using Linked's words.
theorem impF_eval {t : X → Tree} (ha : Rep u a) (hb : Rep u b) (hp : Rep u t) (z : M) :
    at1 (ha.StockPALeavesSymbolicThree_impF hb hp).out.pr z =
      impF (at1 ha.out.pr z) (at1 hb.out.pr z) (at1 hp.out.pr z) := by
  change at1 ((ha.E_conj hb.E_neg).Tree_notF (ha.Tree_andT hb.E_neg (hb.Tree_notT hp))).out.pr z = _
  rw [Rep.Tree_notF,args2_M,Rep.Tree_andT,args3_M,Rep.Tree_notT,args2_M,Rep_E_conj_M,Rep_E_neg_M]
  rfl

theorem rightF_eval (ha : Rep u a) (hb : Rep u b) (hc : Rep u C) (z : M) :
    at1 (ha.StockPALeavesSymbolicThree_rightF hb hc).out.pr z =
      rightF (at1 ha.out.pr z) (at1 hb.out.pr z) (at1 hc.out.pr z) := by
  change at1 (hb.Signed_neg.cons (ha.Signed_pos.cons
    (hb.E_neg.Signed_pos.cons ((ha.E_conj hb.E_neg).Signed_pos.cons hc)))).out.pr z = _
  simp only [Rep_cons_M,Rep_Signed_neg_M,Rep_Signed_pos_M,Rep_E_neg_M,Rep_E_conj_M,rightF]

def invTree (p D : M) :=
  let w := witness p
  let i := matrix w
  let a := ePM Z (brRoofM D)
  let j := plugM a O i
  let A := consN (sNegM (eAllM Z j)) D
  let b := ePM Z (brRoofM A)
  let x := eApM w a
  let y := eApM w b
  let f := arrM x y
  let g := arrM y x
  let e := eEqM a b
  let u := eConjM f g
  let R := rightF e u (consN (sNegM (arrM e u)) A)
  let l := rightF x y (consN (sNegM f) R)
  let r := rightF y x (consN (sNegM g) R)
  trFreshM Z (eAllM Z i) (brRoofM D) (trFreshM Z j (brRoofM A)
    (impF e u (trAndFM f g (impF x y (closedMove p a b (lnHypM a b) l))
      (impF y x (closedMove p b a (lnSymM (lnHypM a b)) r)))))

theorem invTree_ok (p D : M) (hw : Numeric.Safe Z (top p)) (hc : Clean (col p))
    (main : memM (sPosM (inv (top p))) D = O)
    (neg : memM (sNegM (inv (witness p))) D = O) : treeCheckM (invTree p D) D = O := by
  change memM (sNegM (eAllM Z (eAllM Z (matrix (witness p))))) D = O at neg
  unfold invTree
  dsimp only
  apply Closing.check_fresh neg (Closing.bound_ok neg)
  rw [Numeric.plug_all]
  apply Closing.check_fresh (inside ..) (Closing.bound_ok (inside ..))
  erw [open_matrix _ _ _ (witness_stable _ hw hc) (Numeric.safe_p ..)]
  apply right_ok _ _ _ _ (inside ..)
  apply check_offer (inside ..)
  all_goals
    apply right_ok _ _ _ _ (inside ..)
    refine closed_ok _ _ _ _ _ hw hc (Numeric.safe_p ..) (Numeric.safe_p ..) ?_
      (memM_cons_tail (inside ..)) (inside ..) ?_
  · iterate 11 apply memM_cons_tail
    exact main
  · intro H h
    apply lineCheck_hyp
    apply h.mem
    iterate 6 apply memM_cons_tail
    exact inside ..
  · iterate 11 apply memM_cons_tail
    exact main
  · intro H h
    apply sym_hyp
    apply h.mem
    iterate 6 apply memM_cons_tail
    exact inside ..

#print axioms invTree_ok

theorem invTree_eval (p : Rep u gp) (z : Rep u C) (k : M) :
    at1 (p.Numerals_invTree z).out.pr k = invTree (at1 p.out.pr k) (at1 z.out.pr k) := by
  let w := p.Gauge_witness
  let i := w.StockPALeavesSymbolicThree_invMatrix
  let o := Rep.K (u:=u) 0
  let a := o.E_p z.RichGentzen_bound
  let j := a.E_plug (Rep.K 1) i
  let A := (o.E_all j).Signed_neg.cons z
  let b := o.E_p A.RichGentzen_bound
  let x := w.E_ap a
  let y := w.E_ap b
  let f := x.E_arr y
  let g := y.E_arr x
  let e := a.E_eq b
  let u := f.E_conj g
  let R := e.StockPALeavesSymbolicThree_rightF u ((e.E_arr u).Signed_neg.cons A)
  let l := x.StockPALeavesSymbolicThree_rightF y (f.Signed_neg.cons R)
  let r := y.StockPALeavesSymbolicThree_rightF x (g.Signed_neg.cons R)
  let L := x.StockPALeavesSymbolicThree_impF y (p.Numerals_closedMove a b (a.Line_hyp b) l)
  let B := y.StockPALeavesSymbolicThree_impF x (p.Numerals_closedMove b a (a.Line_hyp b).Line_sym r)
  change at1 (o.Tree_fresh (o.E_all i) z.RichGentzen_bound (o.Tree_fresh j A.RichGentzen_bound
    (e.StockPALeavesSymbolicThree_impF u (f.Tree_andF g L B)))).out.pr k = _
  unfold L B l r R u e f g x y b A j a o i w
  simp only [Closing.Tree_fresh_val,impF_eval,Closing.Tree_andF_val,closed_eval,rightF_eval,
    Rep_cons_M,Rep_Signed_neg_M,arr_rep,Rep_E_ap_M,Rep_E_eq_M,Rep_E_all_M,Rep_E_plug_M,
    Rep_E_p_M,rep_bound,Rep_E_conj_M,Rep_K_M,matrix_eval,witness_eval,Closing.Line_hyp_val,
    Rep.Line_sym]
  rw [args1_M,Closing.Line_hyp_val]
  simp only [Rep_E_p_M,rep_bound,Rep_cons_M,Rep_Signed_neg_M,Rep_E_all_M,Rep_E_plug_M,
    Rep_K_M,matrix_eval,witness_eval]
  rfl

#print axioms invTree_eval
end
end Linked
end StockSponsor.PRA.Delayed
