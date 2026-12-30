import StockSponsorPRADelayedMatrixAll

/-!
**Search terms** · EqSubst | Matrix quantifier | emitted tree | existential guard | fresh extension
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

def univ (s a : M) := eAllM s (eNegM (eConjM (guard s (slot 0)) a))
def negLeft (s f v C : M) := consN (sNegM (univ s (argL s f v))) C
def exFrame (s f v C : M) :=
  let B := negLeft s f v C
  let w := issued s B
  let g := guard s w
  let l := plugM w Z (argL s f v)
  let r := plugM w Z (argR s f v)
  let L := eConjM g l
  let R := eConjM g r
  let F := consN (sPosM g) (consN (sPosM l) (consN (sPosM L) (consN (sNegM (eNegM L)) B)))
  consN (sNegM r) (consN (sNegM R) (consN (sPosM (eNegM R))
    (consN (sPosM (univ s (argR s f v))) F)))

def exTree (s f v C t : M) :=
  let B := negLeft s f v C
  let w := issued s B
  let g := guard s w
  let l := plugM w Z (argL s f v)
  let r := plugM w Z (argR s f v)
  let L := eConjM g l
  let R := eConjM g r
  let F := consN (sPosM g) (consN (sPosM l) (consN (sPosM L) (consN (sNegM (eNegM L)) B)))
  let D := consN (sNegM R) (consN (sPosM (eNegM R)) (consN (sPosM (univ s (argR s f v))) F))
  let j := guard s (slot 0)
  trNotTM (univ s (argL s f v)) (trFreshM s (eNegM (eConjM j (argL s f v))) (brRoofM B)
    (trNotFM L (trAndTM g l (trNotFM (univ s (argR s f v))
      (trAllTM s (eNegM (eConjM j (argR s f v))) w
        (trNotTM R (trAndFM g r (proof g Z (consN (sNegM g) D)) t)))))))

theorem ex_eq (s f v C : M) :
    let H := exFrame s f v C
    build (node2M 8 s f) v C = exTree s f v C (build f (extend v s (issued s (negLeft s f v C)) H (lit 4)) H) := by
  intro H
  apply finish
  unfold table menu
  refine dispatch_hit_all_M (i:=8) ((fm_tag (node2M 8 s f) (pairN v C)).trans (fieldM_node2_0 ..)) rfl ?_
  refine clause_bind_all_M (Mid := fun a => a = build f (extend v s (issued s (negLeft s f v C)) H (lit 4)) H) ?_ ?_
  · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 2
    · erw [Rep_pair_M,Rep_pair_M,extend_eval]
      simp only [Rep_E_all_M,Rep_E_conj_M,Rep_E_neg_M,slot_eval,Rep_cons_M,Rep_Signed_pos_M,Rep_Signed_neg_M,
        Rep_E_plug_M,guard_rep,Rep_E_p_M,level_val,rep_bound,Rep_K_M,expression,bind_eval,
        left,right,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,
        fieldM_node2_1,fieldM_node2_2]
      rfl
  intro t ht
  refine pure_all_M ?_
  erw [Closing.Tree_notT_val]
  simp only [id,Closing.Tree_fresh_val,Closing.Tree_allT_val,Closing.Tree_andT_val,
    Closing.Tree_notT_val,Closing.Tree_notF_val,Closing.Tree_andF_val,Pin.identity_val,
    Rep_cons_M,Rep_Signed_pos_M,Rep_Signed_neg_M,Rep_E_all_M,Rep_E_conj_M,Rep_E_neg_M,
    Rep_E_plug_M,guard_rep,Rep_E_p_M,level_val,rep_bound,slot_eval,Rep_K_M,expression,
    bind_eval,left,right,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,Rep_via_M,
    Calc_fst_M,Calc_input_M,Rep_answer_M,fstPair,sndPair,fieldM_node2_1,fieldM_node2_2,ht]
  rfl

#print axioms ex_eq
end StockSponsor.PRA.Delayed.Covariance
