import StockSponsorPRADelayedMatrixView

/-!
**Search terms** · EqSubst | matrix equation | two recursive calls | logical variance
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

theorem imp_eq (f g v C : M) :
  let l := render f (lscope v)
  let r := render g (lscope v)
  let x := render f (rscope v)
  let y := render g (rscope v)
  let A := eConjM l (eNegM r)
  let B := eConjM x (eNegM y)
  let H := consN (sPosM x) (consN (sPosM (eNegM y))
    (consN (sPosM B) (consN (sNegM A) C)))
  let p := build f (reverse (node2M 4 f g) v C) (consN (sNegM l) H)
  let q := build g v (consN (sNegM y) (consN (sPosM r) (consN (sNegM (eNegM r)) H)))
  build (node2M 4 f g) v C = trNotTM A (trNotFM B (trAndTM x (eNegM y)
    (trAndFM l (eNegM r) p (trNotFM r (trNotTM y q))))) := by
  intro l r x y A B H p q
  apply finish
  unfold table menu
  refine dispatch_hit_all_M (i:=4) ((fm_tag (node2M 4 f g) (pairN v C)).trans (fieldM_node2_0 ..)) rfl ?_
  refine clause_bind_all_M (Mid := fun a => a = p) ?_ ?_
  · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 1
    · erw [Rep_pair_M,Rep_first_M,Rep_pair_M,fstPair]
      simp only [Rep_pair_M,Rep_first_M,Rep_second_M,Rep_cons_M,Rep_Signed_pos_M,
        Rep_Signed_neg_M,expression,left,right,Rep_extract_M,Rep_ofInput_M,
        fstPair,sndPair,fieldM_node2_1,fieldM_node2_2,Rep_E_conj_M,Rep_E_neg_M,reversed]
      rfl
  intro a ha
  refine clause_bind_all_M (Mid := fun b => b = q) ?_ ?_
  · refine clause_before_all_M ?_
    rw [input_fst,fstPair]
    refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 2
    · erw [Rep_pair_M,Rep_second_M,Rep_pair_M,sndPair]
      simp only [Rep_pair_M,Rep_first_M,Rep_second_M,Rep_cons_M,Rep_Signed_pos_M,
        Rep_Signed_neg_M,expression,left,right,Rep_extract_M,Rep_ofInput_M,
        fstPair,sndPair,fieldM_node2_1,fieldM_node2_2,Rep_E_conj_M,Rep_E_neg_M]
      rfl
  intro b hb
  refine pure_all_M ?_
  erw [Closing.Tree_notT_val]
  simp only [id,Closing.Tree_notT_val,Closing.Tree_notF_val,Closing.Tree_andT_val,Closing.Tree_andF_val,
    expression,left,right,Rep_via_M,Rep_answer_M,Calc_before_M,Calc_fst_M,Calc_input_M,
    Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,fieldM_node2_1,fieldM_node2_2,
    Rep_E_conj_M,Rep_E_neg_M,ha,hb]
  rfl

#print axioms imp_eq

theorem conj_eq (f g v C : M) :
  let l := render f (lscope v)
  let r := render g (lscope v)
  let x := render f (rscope v)
  let y := render g (rscope v)
  let H := consN (sPosM l) (consN (sPosM r) C)
  let p := build f v (consN (sNegM x) H)
  let q := build g v (consN (sNegM y) H)
  build (node2M 5 f g) v C = trAndTM l r (trAndFM x y p q) := by
  intro l r x y H p q
  apply finish
  unfold table menu
  refine dispatch_hit_all_M (i:=5) ((fm_tag (node2M 5 f g) (pairN v C)).trans (fieldM_node2_0 ..)) rfl ?_
  refine clause_bind_all_M (Mid := fun a => a = p) ?_ ?_
  · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 1
    · erw [Rep_pair_M,Rep_first_M,Rep_pair_M,fstPair]
      simp only [Rep_pair_M,Rep_first_M,Rep_second_M,Rep_cons_M,Rep_Signed_pos_M,
        Rep_Signed_neg_M,expression,left,right,Rep_extract_M,Rep_ofInput_M,
        fstPair,sndPair,fieldM_node2_1,fieldM_node2_2]
      rfl
  intro a ha
  refine clause_bind_all_M (Mid := fun b => b = q) ?_ ?_
  · refine clause_before_all_M ?_
    rw [input_fst,fstPair]
    refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 2
    · erw [Rep_pair_M,Rep_second_M,Rep_pair_M,sndPair]
      simp only [Rep_pair_M,Rep_first_M,Rep_second_M,Rep_cons_M,Rep_Signed_pos_M,
        Rep_Signed_neg_M,expression,left,right,Rep_extract_M,Rep_ofInput_M,
        fstPair,sndPair,fieldM_node2_1,fieldM_node2_2]
      rfl
  intro b hb
  refine pure_all_M ?_
  erw [Closing.Tree_andT_val]
  simp only [id,Closing.Tree_andF_val,
    expression,left,right,Rep_via_M,Rep_answer_M,Calc_before_M,Calc_fst_M,Calc_input_M,
    Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,fieldM_node2_1,fieldM_node2_2,
    ha,hb]
  rfl

#print axioms conj_eq

theorem disj_eq (f g v C : M) :
  let l := render f (lscope v)
  let r := render g (lscope v)
  let x := render f (rscope v)
  let y := render g (rscope v)
  let A := eConjM (eNegM l) (eNegM r)
  let B := eConjM (eNegM x) (eNegM y)
  let H := consN (sPosM (eNegM x)) (consN (sPosM (eNegM y))
    (consN (sPosM B) (consN (sNegM A) C)))
  let p := build f v (consN (sNegM x) (consN (sPosM l) (consN (sNegM (eNegM l)) H)))
  let q := build g v (consN (sNegM y) (consN (sPosM r) (consN (sNegM (eNegM r)) H)))
  build (node2M 6 f g) v C = trNotTM A (trNotFM B (trAndTM (eNegM x) (eNegM y)
    (trAndFM (eNegM l) (eNegM r) (trNotFM l (trNotTM x p)) (trNotFM r (trNotTM y q))))) := by
  intro l r x y A B H p q
  apply finish
  unfold table menu
  refine dispatch_hit_all_M (i:=6) ((fm_tag (node2M 6 f g) (pairN v C)).trans (fieldM_node2_0 ..)) rfl ?_
  refine clause_bind_all_M (Mid := fun a => a = p) ?_ ?_
  · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 1
    · erw [Rep_pair_M,Rep_first_M,Rep_pair_M,fstPair]
      simp only [Rep_pair_M,Rep_first_M,Rep_second_M,Rep_cons_M,Rep_Signed_pos_M,
        Rep_Signed_neg_M,expression,left,right,Rep_extract_M,Rep_ofInput_M,
        fstPair,sndPair,fieldM_node2_1,fieldM_node2_2,Rep_E_conj_M,Rep_E_neg_M]
      rfl
  intro a ha
  refine clause_bind_all_M (Mid := fun b => b = q) ?_ ?_
  · refine clause_before_all_M ?_
    rw [input_fst,fstPair]
    refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 2
    · erw [Rep_pair_M,Rep_second_M,Rep_pair_M,sndPair]
      simp only [Rep_pair_M,Rep_first_M,Rep_second_M,Rep_cons_M,Rep_Signed_pos_M,
        Rep_Signed_neg_M,expression,left,right,Rep_extract_M,Rep_ofInput_M,
        fstPair,sndPair,fieldM_node2_1,fieldM_node2_2,Rep_E_conj_M,Rep_E_neg_M]
      rfl
  intro b hb
  refine pure_all_M ?_
  erw [Closing.Tree_notT_val]
  simp only [id,Closing.Tree_notT_val,Closing.Tree_notF_val,Closing.Tree_andT_val,Closing.Tree_andF_val,
    expression,left,right,Rep_via_M,Rep_answer_M,Calc_before_M,Calc_fst_M,Calc_input_M,
    Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,fieldM_node2_1,fieldM_node2_2,
    Rep_E_conj_M,Rep_E_neg_M,ha,hb]
  rfl

#print axioms disj_eq
end StockSponsor.PRA.Delayed.Covariance
