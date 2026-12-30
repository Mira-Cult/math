import StockSponsorPRADelayedJobRoot

/-!
**Search terms** · Numerals.number | testBody | rightF | signed numerical frame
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

open Numeric (slot slot_eval up_eval liftSlot lift_slot)

def inv (w : M) :=
  let k := liftSlot (liftSlot w)
  let a := eApM k (slot 1)
  let b := eApM k (slot 0)
  eAllM Z (eAllM Z (arrM (eEqM (slot 1) (slot 0)) (eConjM (arrM a b) (arrM b a))))
def step (w : M) :=
  eAllM Z (arrM (eApM (liftSlot w) (slot 0)) (eApM (liftSlot w) (eSuccM (slot 0))))
def ind (w : M) := eConjM (eApM w eZeroM) (step w)
def base (w : M) := eConjM (inv w) (ind w)
def testBody (v : M) := arrM (base (slot 0)) (eApM (slot 0) (liftSlot v))

theorem inv_eq (p : Rep u w) (x : M) : at1 p.E_invariant.out.pr x = inv (at1 p.out.pr x) := by
  let z := Rep.K (u:=u) 0
  let i := z.E_slot
  let j := (Rep.K (u:=u) 1).E_slot
  let k := z.E_up (z.E_up p)
  let v := k.E_ap j
  let b := k.E_ap i
  change at1 (z.E_all (z.E_all ((j.E_eq i).E_arr ((v.E_arr b).E_conj (b.E_arr v))))).out.pr x = _
  unfold v b k i j z
  simp only [Rep_E_all_M,arr_rep,Rep_E_conj_M,Rep_E_ap_M,Rep_E_eq_M,up_eval,slot_eval,Rep_K_M]
  rfl

theorem step_eq (p : Rep u w) (x : M) :
    at1 p.StockPALeavesSymbolicThree_stepBody.out.pr x = step (at1 p.out.pr x) := by
  let z := Rep.K (u:=u) 0
  let i := z.E_slot
  change at1 (z.E_all (((z.E_up p).E_ap i).E_arr ((z.E_up p).E_ap i.E_succ))).out.pr x = _
  unfold i z
  simp only [Rep_E_all_M,arr_rep,Rep_E_ap_M,Rep_E_succ_M,up_eval,slot_eval,Rep_K_M]
  rfl

theorem ind_eq (p : Rep u w) (x : M) : at1 p.E_induct.out.pr x = ind (at1 p.out.pr x) := by
  change at1 ((p.E_ap Rep.E_zero).E_conj p.StockPALeavesSymbolicThree_stepBody).out.pr x = _
  simp only [Rep_E_conj_M,Rep_E_ap_M,Rep_E_zero_M,step_eq]
  rfl

theorem test_eq (p : Rep u w) (x : M) :
    at1 p.StockPALeavesSymbolicThree_testBody.out.pr x = testBody (at1 p.out.pr x) := by
  let z := Rep.K (u:=u) 0
  let i := z.E_slot
  change at1 ((i.E_invariant.E_conj i.E_induct).E_arr (i.E_ap (z.E_up p))).out.pr x = _
  unfold i z
  simp only [arr_rep,Rep_E_conj_M,Rep_E_ap_M,inv_eq,ind_eq,up_eval,slot_eval,Rep_K_M]
  rfl

def rightF (a b D : M) := consN (sNegM b) (consN (sPosM a)
  (consN (sPosM (eNegM b)) (consN (sPosM (eConjM a (eNegM b))) D)))

def impF (a b t : M) := trNotFM (eConjM a (eNegM b)) (trAndTM a (eNegM b) (trNotTM b t))
def context (w v D : M) :=
  let g := base w
  let b := eApM w v
  consN (sPosM (eApM w eZeroM)) (consN (sPosM (step w)) (consN (sPosM (inv w))
    (consN (sPosM (ind w)) (rightF g b (consN (sNegM (arrM g b)) D)))))

def tree (t D : M) :=
  let v := fieldM t 1
  let n := brRoofM D
  let w := ePM O n
  trFreshM O (testBody v) n
    (impF (base w) (eApM w v) (trAndTM (inv w) (ind w) (trAndTM (eApM w eZeroM) (step w)
      (body t w (context w v D)))))

theorem tree_eval (h : Rep u t) (z : Rep u C) (x : M) :
    at1 (h.Numerals_number z).out.pr x = tree (at1 h.out.pr x) (at1 z.out.pr x) := by
  let n := z.RichGentzen_bound
  let Q := (Rep.K 1).E_p n
  let i := Q.E_invariant
  let j := Q.E_induct
  let g := i.E_conj j
  let v := h.Term_value
  let b := Q.E_ap v
  let a := Q.E_ap Rep.E_zero
  let d := Q.StockPALeavesSymbolicThree_stepBody
  let r := b.Signed_neg.cons (g.Signed_pos.cons (b.E_neg.Signed_pos.cons
    ((g.E_conj b.E_neg).Signed_pos.cons ((g.E_arr b).Signed_neg.cons z))))
  let F := a.Signed_pos.cons (d.Signed_pos.cons (i.Signed_pos.cons (j.Signed_pos.cons r)))
  let t := i.Tree_andT j (a.Tree_andT d (h.Numerals_body Q F))
  change at1 ((Rep.K 1).Tree_fresh v.StockPALeavesSymbolicThree_testBody n
    ((g.E_conj b.E_neg).Tree_notF (g.Tree_andT b.E_neg (b.Tree_notT t)))).out.pr x = _
  unfold t F r d a b v g j i Q n
  rw [Rep.Tree_fresh,args4_M,Rep.Tree_notF,args2_M,Rep.Tree_andT,args3_M,Rep.Tree_notT,args2_M,
    Rep.Tree_andT,args3_M,Rep.Tree_andT,args3_M]
  simp only [body_eval,Rep_cons_M,Rep_Signed_pos_M,Rep_Signed_neg_M,Rep_E_conj_M,Rep_E_neg_M,Rep_E_ap_M,
    Rep_E_zero_M,Rep_E_p_M,arr_rep,inv_eq,ind_eq,step_eq,test_eq,rep_bound,Rep_K_M,
    Rep.Term_value,Rep_extract_M]
  rfl

#print axioms tree_eval
end Linked
end StockSponsor.PRA.Delayed
