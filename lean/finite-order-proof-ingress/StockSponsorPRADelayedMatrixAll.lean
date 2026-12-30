import StockSponsorPRADelayedMatrixExtend

/-!
**Search terms** · EqSubst | Matrix quantifier | emitted tree | universal guard | fresh extension
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.Bridge (PR)
open Aperture.PRA
open Aperture.Code (inc)
open Static (Rep Branch)
open Static.Matrix (rules View)
open StockD4BotRender (entryTag)
open Z3Source (Fm SortTy Tm)
open RichGentzen (E Br Tree)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {v : X → View} {f : X → Fm} {c : X → Br}

open Static (Task Clause Calc)
open StockNatMatrixCov (Cell)
open Static.Matrix (Slot)
open StockIndexedUnifiedPRRawPaintRows (mapVec)

open Numeric (held)
open StockModelOrderedCat (size)
open StockModelEmptyGuardRoster (binary_m)
variable {s : X → SortTy} {a : X → E} {i : X → Nat}

open Numeric (bindScope guard slot guard_rep bind_eval level_val slot_eval)
open Linked (rightF rightT impF applyT rightF_eval rightT_eval impF_eval)
open Closing (proof)

def argL (s f v : M) := render f (bindScope s (lscope v))
def argR (s f v : M) := render f (bindScope s (rscope v))
def issued (s C : M) := ePM s (brRoofM C)
def rightAll (s f v C : M) :=
  let w := issued s C
  let g := guard s w
  let l := plugM w Z (argL s f v)
  let r := plugM w Z (argR s f v)
  consN (sPosM (arrM g l)) (rightF g r (consN (sNegM (arrM g r)) C))
def allFrame (s f v C : M) :=
  let w := issued s C
  rightT (guard s w) (plugM w Z (argL s f v)) (rightAll s f v C)

def allTree (s f v C t : M) :=
  let w := issued s C
  let g := guard s w
  let l := plugM w Z (argL s f v)
  let r := plugM w Z (argR s f v)
  let j := guard s (slot 0)
  let H := consN (sNegM g) (consN (sNegM (eConjM g (eNegM l))) (rightAll s f v C))
  trFreshM s (arrM j (argR s f v)) (brRoofM C) (impF g r
    (trAllTM s (arrM j (argL s f v)) w (applyT g l (proof g Z H) t)))

theorem all_eq (s f v C : M) :
    let H := allFrame s f v C
    build (node2M 7 s f) v C = allTree s f v C (build f (extend v s (issued s C) H (lit 5)) H) := by
  intro H
  apply finish
  unfold table menu
  refine dispatch_hit_all_M (i:=7) ((fm_tag (node2M 7 s f) (pairN v C)).trans (fieldM_node2_0 ..)) rfl ?_
  refine clause_bind_all_M (Mid := fun a => a = build f (extend v s (issued s C) H (lit 5)) H) ?_ ?_
  · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 2
    · erw [Rep_pair_M,Rep_pair_M,extend_eval]
      simp only [rightT_eval,rightF_eval,Rep_cons_M,Rep_Signed_pos_M,Rep_Signed_neg_M,
        arr_rep,Rep_E_plug_M,guard_rep,Rep_E_p_M,level_val,rep_bound,Rep_K_M,expression,bind_eval,
        left,right,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,
        fieldM_node2_1,fieldM_node2_2]
      rfl
  intro t ht
  refine pure_all_M ?_
  erw [Closing.Tree_fresh_val]
  simp only [id,impF_eval,Closing.Tree_allT_val,IndMoveClose.actualImpT,Pin.identity_val,
    Linked.ReadNat.floor_eval,rightF_eval,Rep_cons_M,Rep_Signed_pos_M,Rep_Signed_neg_M,
    arr_rep,Rep_E_plug_M,guard_rep,Rep_E_p_M,level_val,rep_bound,slot_eval,Rep_K_M,expression,
    bind_eval,left,right,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,Rep_via_M,
    Calc_fst_M,Calc_input_M,Rep_answer_M,fstPair,sndPair,fieldM_node2_1,fieldM_node2_2,ht]
  rfl

#print axioms all_eq
end StockSponsor.PRA.Delayed.Covariance
