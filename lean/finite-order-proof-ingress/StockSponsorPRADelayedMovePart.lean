import StockSponsorPRADelayedGaugeStable

/-!
**Search terms** · movePart | equality transport | invariant matrix | signed continuation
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


open Numeric (Safe plug_eq plug_conj slot_unchanged plug_all)
def matrix (w : M) :=
  let k := liftSlot (liftSlot w)
  let a := eApM k (slot 1)
  let b := eApM k (slot 0)
  arrM (eEqM (slot 1) (slot 0)) (eConjM (arrM a b) (arrM b a))

theorem matrix_eval (p : Rep u w) (x : M) :
    at1 p.StockPALeavesSymbolicThree_invMatrix.out.pr x = matrix (at1 p.out.pr x) := by
  let z := Rep.K (u:=u) 0
  let i := z.E_slot
  let j := (Rep.K (u:=u) 1).E_slot
  let k := z.E_up (z.E_up p)
  let v := k.E_ap j
  let b := k.E_ap i
  change at1 ((j.E_eq i).E_arr ((v.E_arr b).E_conj (b.E_arr v))).out.pr x = _
  unfold v b k i j z
  simp only [arr_rep,Rep_E_conj_M,Rep_E_ap_M,Rep_E_eq_M,Numeric.up_eval,Numeric.slot_eval,Rep_K_M]
  rfl

theorem open_matrix (w a b : M) (hw : Stable w) (ha : Numeric.Safe Z a) :
    plugM b Z (plugM a O (matrix w)) = arrM (eEqM a b)
      (eConjM (arrM (eApM w a) (eApM w b)) (arrM (eApM w b) (eApM w a))) := by
  unfold matrix
  rw [hw.2, hw.2]
  simp only [plug_arr, plug_eq, plug_ap, plug_conj, hw.1.plug, (hw.1.mono (leZ O)).plug]
  erw [slot_self _ 1,slot_unchanged _ 0 1 (by decide)]
  rw [ha.plug]
  erw [slot_self _ 0]

def movePart (w a b d C : M) :=
  let x := eApM w a
  let y := eApM w b
  let ab := arrM x y
  let ba := arrM y x
  let both := eConjM ab ba
  let e := eEqM a b
  let i := matrix w
  let j := plugM a O i
  let D := consN (sPosM (arrM e both)) (consN (sPosM (eAllM Z j)) C)
  let H := consN (sPosM ab) (consN (sPosM ba) (rightT e both D))
  pairN (consN (node3M 4 Z (eAllM Z i) a) (consN (node3M 4 Z j b)
    (consN (node1M 0 (eConjM e (eNegM both))) (consN (node3M 3 e (eNegM both) (trClashEM d))
    (consN (node1M 1 both) (consN (node2M 2 ab ba) (consN (node1M 0 (eConjM x (eNegM y)))
    (consN (node3M 3 x (eNegM y) (trClashM w a)) (consN (node1M 1 y) Z)))))))))
    (rightT x y H)

theorem movePart_ok (w a b d D T : M) (hw : Stable w) (ha : Numeric.Safe Z a) (hb : Numeric.Safe Z b)
    (main : memM (sPosM (inv w)) D = O) (arg : memM (sPosM (eApM w a)) D = O)
    (ok : lineCheckM d D = O) (ends : lineEndsM d = pairN a b) :
    Delivers D (eApM w b) (movePart w a b d D) T := by
  dsimp only [Delivers,movePart]
  rw [sndPair,complete_pair]
  refine ⟨?_,inside ..,?_⟩
  · repeat apply Keeps.push
    exact keeps_self _
  intro good
  simp only [apply_cons,apply_nil,wrap_allT,wrap_notT,wrap_andF,wrap_notF,wrap_andT]
  change memM (sPosM (eAllM Z (eAllM Z (matrix w)))) D = O at main
  apply check_inst main ((termOkM_iff ..).mpr ha)
  rw [plug_all]
  apply check_inst (inside ..) ((termOkM_iff ..).mpr hb)
  change treeCheckM _ (consN (sPosM (plugM b Z (plugM a O (matrix w)))) _) = O
  rw [open_matrix _ _ _ hw ha]
  apply use_imp (inside ..)
  · apply Closing.check_equal
    · exact lineCheckM_cons_C (lineCheckM_cons_C (lineCheckM_cons_C (lineCheckM_cons_C ok)))
    · rw [ends,fstPair,sndPair]
      exact inside ..
  apply check_split (inside ..)
  apply use_imp (inside ..) _ good
  apply check_clash _ (inside ..)
  repeat first | exact arg | apply memM_cons_tail

#print axioms movePart_ok

theorem movePart_eval {b : X → E} {l : X → Line} (p : Rep u w) (q : Rep u a)
    (r : Rep u b) (d : Rep u l) (z : Rep u C) (x : M) :
    at1 (p.Numerals_movePart q r d z).out.pr x = movePart (at1 p.out.pr x)
      (at1 q.out.pr x) (at1 r.out.pr x) (at1 d.out.pr x) (at1 z.out.pr x) := by
  let A := p.E_ap q
  let B := p.E_ap r
  let ab := A.E_arr B
  let ba := B.E_arr A
  let both := ab.E_conj ba
  let e := q.E_eq r
  let i := p.StockPALeavesSymbolicThree_invMatrix
  let j := q.E_plug (Rep.K 1) i
  let k := Rep.K (u:=u) 0
  let D := (e.E_arr both).Signed_pos.cons ((k.E_all j).Signed_pos.cons z)
  let H := ab.Signed_pos.cons (ba.Signed_pos.cons (e.StockPALeavesSymbolicSix_rightT both D))
  let t := (A.E_conj B.E_neg).Cap_notT.cons
    ((A.Cap_andF B.E_neg (p.Tree_clash q)).cons (B.Cap_notF.cons Rep.nil))
  let s := (k.Cap_allT (k.E_all i) q).cons ((k.Cap_allT j r).cons
    ((e.E_conj both.E_neg).Cap_notT.cons ((e.Cap_andF both.E_neg d.Tree_clashE).cons
      (both.Cap_notF.cons ((ab.Cap_andT ba).cons t)))))
  change at1 (s.pair (A.StockPALeavesSymbolicSix_rightT B H)).out.pr x = _
  unfold s t H D j i e both ab ba A B k
  simp only [Rep_pair_M,rightT_eval,Rep_cons_M,cap_allT,cap_notT,cap_andF,cap_notF,cap_andT,
    Rep_nil_M,Rep_Signed_pos_M,Closing.Tree_clash_val,Closing.Tree_clashE_val,arr_rep,
    Rep_E_conj_M,Rep_E_neg_M,Rep_E_ap_M,Rep_E_all_M,Rep_E_eq_M,Rep_E_plug_M,matrix_eval,Rep_K_M]
  rfl

#print axioms movePart_eval
end Linked
end StockSponsor.PRA.Delayed
