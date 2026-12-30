import StockSponsorPRADelayedPAClosed

/-!
**Search terms** · higher sort equality | structural recursion on level | equation program call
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

namespace Numeric
open Static (Rep)
open Static.NumFold (step)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockIndexedSourcePRScope (srcTag srcField testTag)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockModelEmptyGuardRoster (binary_m)


open RichGentzen (E)
open Static (Pack)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockIndexedUnifiedPRScaffold (lookupPR)
open StockRawAppend (app app_cons app_zero)
open Aperture.Code (eqIf left right constant)

variable {X : Type} {u : X → Nat} {l : X → Static.Scope} {s : X → Z3Source.SortTy}

open Static (Task Calc Clause Branch)
open Template (numWord tmWord shift)
open Z3Source (NumTm Tm)

open Static.EqProgram (equation Data zero higher)
open Static (code)
open StockD4BotRender (menu)
open StockD4OldRootSigned (FmPR)


open Aperture.Code (chooseZero pred)
open Static (join)
open Static.EqProgram (upper lower result)

def rankEq := (Rep.ofInput (id : Data → Data)).first.out.pr

theorem rank_eq (x : M) : at1 rankEq x = Aperture.PRA.F x := by
  rw [rankEq,Rep_first_M,Rep_ofInput_M]

theorem branch_lo {flag : PR 1} {p q : Branch} {x : M} {pre out : M → Prop} {post : M → M → Prop}
    (e : at1 flag x = Z) (l : BranchAllM p x pre post out) :
    BranchAllM (Branch.either flag p q) x pre post out := by
  have h : at1 (Branch.either flag p q).entry x = pairN Z (at1 p.entry x) := by
    unfold at1 Branch.either; rw [chooseE]
    change cond (at1 flag x) (eval (pair (constant 0) p.entry) (push x Fin.elim0)) _ = _
    rw [e,condZ,pairE,constE,lit_zero]
  unfold BranchAllM
  rw [h]
  exact (branch_left_all_M (flag:=flag) (l:=p) (q:=q) l).weaken (fun _ h => h)
    (fun _ _ h => h) (fun _ h => h) (Nat.le_max_left _ _)

theorem branch_hi {flag : PR 1} {p q : Branch} {x : M} {pre out : M → Prop} {post : M → M → Prop}
    (e : at1 flag x ≠ Z) (r : BranchAllM q x pre post out) :
    BranchAllM (Branch.either flag p q) x pre post out := by
  have h : at1 (Branch.either flag p q).entry x = pairN O (at1 q.entry x) := by
    unfold at1 Branch.either; rw [chooseE]
    change cond (at1 flag x) _ (eval (pair (constant 1) q.entry) (push x Fin.elim0)) = _
    rw [condNZ e,pairE,constE,lit_one]
  unfold BranchAllM
  rw [h]
  exact (branch_right_all_M (flag:=flag) (l:=p) (q:=q) r).weaken (fun _ h => h)
    (fun _ _ h => h) (fun _ h => h) (Nat.le_max_right _ _)

def callEq : PR 1 :=
  let z := Rep.ofInput upper
  let k : Rep (fun x => code (upper x)) (fun x => x.1) :=
    ⟨z.first.out.map pred (fun x => by rw [Aperture.Code.runPred]; exact Nat.add_sub_cancel _ _)⟩
  (k.pair (((Rep.K 1).E_slot).pair (Rep.K 0).E_slot)).out.pr

def finishEq : PR 1 :=
  let v := fun x => Aperture.Batch.encode (code (upper x)) (result (lower x))
  let z : Rep v upper := ⟨(Static.input v).fst (w:=fun x => result (lower x))⟩
  let j : Rep v (fun x => E.equality x.1 (.slot 1) (.slot 0)) :=
    ⟨(Static.input v).snd (v:=fun x => code (upper x))⟩
  let k : Rep (fun x => code (upper x)) (fun x => x.1) :=
    ⟨(Rep.ofInput upper).first.out.map pred (fun x => by rw [Aperture.Code.runPred]; exact Nat.add_sub_cancel _ _)⟩
  let s := (k.via id ((Static.input v).fst (w:=fun x => result (lower x)))).level
  let up := fun {a : Data → E} (r : Rep v a) => (Rep.K 0).E_up ((Rep.K 0).E_up r)
  let a := (up z.second.first).E_ap (Rep.K 1).E_slot
  let b := (up z.second.second).E_ap (Rep.K 0).E_slot
  (s.E_all (s.E_all (j.E_arr ((a.E_arr b).E_conj (b.E_arr a))))).out.pr

def upperRaw : Branch :=
  let i : PR 1 := .proj 0
  let turn := chooseZero (left i) (pair (constant 0) (right i)) (pair (left i) (constant 0))
  ⟨pair (constant 0) (pair i (inc callEq)),join turn finishEq (pair (constant 0) (left i)),1⟩

set_option maxHeartbeats 1000000 in
theorem upper_bytes : higher.box = upperRaw := rfl

theorem call_eq (x : M) : at1 callEq x =
    pairN (Aperture.PRA.P (Aperture.PRA.F x)) (pairN (slot 1) (slot 0)) := by
  unfold callEq
  rw [Rep_pair_M,Rep_pair_M,Calc_map_M,Rep_first_M,Rep_ofInput_M,slot_eval,slot_eval,Rep_K_M,Rep_K_M]
  rw [predE]; rfl

def liftTwice (x : M) := liftSlot (liftSlot x)
def iffM (x y : M) := eConjM (arrM x y) (arrM y x)
def stepEq (s a b q : M) :=
  eAllM s (eAllM s (arrM q (iffM (eApM (liftTwice a) (slot 1)) (eApM (liftTwice b) (slot 0)))))

theorem finish_eq (s a b q : M) :
    at1 finishEq (pairN (pairN (S s) (pairN a b)) q) = stepEq s a b q := by
  unfold finishEq
  simp only [Rep_E_all_M,level_val,Rep_via_M,Calc_map_M,Rep_first_M,Rep_ofInput_M,predE,
    arr_rep,Rep_E_conj_M,Rep_E_ap_M,up_eval,Rep_second_M,slot_eval,Rep_K_M,Calc_snd_M,
    Calc_fst_M,Calc_input_M,fstPair,sndPair,predS]
  rfl

#print axioms finish_eq
#print axioms upper_bytes
#print axioms call_eq
end Numeric
end StockSponsor.PRA.Delayed
