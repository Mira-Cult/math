import StockSponsorPRADelayedPathFlip
/-!
**Search terms** · EqSubst | historical Relate | set equality | MOVE | ordered Link | hereditary substitution
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Paths
open Aperture.PRA
open StockD4NominalSourceLegal (nominalScope cons_iff)
open StockModelOrderedCat (size size_cons size_zero)
open StockPairRaw (cons_eta)
open Numeric
variable {M : Type} [Ops M] [Model M]

open Aperture.Bridge (PR)
open StockIndexedSourcePRScope (formPR formStep natPR termPR testTag compareCoord)
open StockIndexedSourcePRWell (wfPR depthTest depthTestStep)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockStackGo (lit_eq)
attribute [local instance] Classical.propDecidable


open StockIndexedUnifiedPRTable (priorPR)
open StockIndexedSourcePRScope (srcField)
open StockIndexedUnifiedPRRawRoles (big)
open Aperture.Code (inc)

open Aperture.Code (one two left right constant add chooseZero)
open StockIndexedUnifiedPRBadTest (times)
open Static (period tick)
open RelateCodeModel (rawAsk rawMove)
open ExtDiagonalLink (linkM descriptor)
open ReadDispatch (historical)

open Static (Calc Rep closeBound)
open Static.Relate (Job Link Need clauses D weight ht_le)
open RelateCodeModel (calc_mul calc_scale solve_eval)
variable {X : Type} {u : X → Nat} {l : X → Bool} {s : X → Z3Source.SortTy}
variable {v : X → Link} {a : X → Need} {d : X → D}


open Linked (flag Terms termRow Keeps pairTerm)
open Aperture.Code (pair first second)

variable {P R : M → M → Prop}
variable {C H d e x y z t : M}

open Static (endRules exposureRules)
open Static.Relate (Exposure)
open DRecWire (menu caseList tagAt)

open Linked (readRoof openPartM readAsk_eval readPart_eval job_left job_right complete Delivers
  keeps_self keeps_push joinPieces join_eval stitch)
open Closing (inside)
open ExtDiagonalMoves (selected read_tag flipWord bothWord)
variable {a b q rev T : M}

open ReadDispatch (selected_left selected_right)
def onward (s d a b q rev C : M) := G (answer (move s d a b q rev C))

theorem chain_forth (s d e a b q rev C : M) (dir : rev = Z)
    (one : Done (move s d a b q rev C))
    (two : Done (move s e b b (both q) rev (onward s d a b q rev C))) :
    Done (move s (node2M 6 d e) a b q rev C) ∧
    answer (move s (node2M 6 d e) a b q rev C) =
      joinPieces (answer (move s d a b q rev C)) (answer (move s e b b (both q) rev (onward s d a b q rev C))) := by
  have lt₁ : at1 pathRank (move s d a b q rev C) <ₚ
      at1 pathRank (move s (node2M 6 d e) a b q rev C) := by
    rw [rank_move,rank_move]
    apply sub_move
    · rw [ht_chain]; exact leSucc (le_maxM_left ..)
    exact leTrans (leStep _) (leStep _)
  have lt₂ : at1 pathRank (move s e b b (both q) rev (onward s d a b q rev C)) <ₚ
      at1 pathRank (move s (node2M 6 d e) a b q rev C) := by
    rw [rank_move,rank_move]
    apply sub_move
    · rw [ht_chain]; exact leSucc (le_maxM_right ..)
    rw [both,ht_both]; exact leR _
  apply finish
  apply selected (i:=6) s (node2M 6 d e) Z (ExtDiagonalLink.linkM a b q rev C) (by rw [node2M,headCons]) rfl
  apply selected_left
  · simp only [Rep.Link_rev,Rep.fieldsLink,Rep.first,Rep.second,Closing.answer_val,job_left,job_right,
      rawMove,ExtDiagonalLink.linkM,fstPair,sndPair]
    exact dir
  refine clause_bind_all_M (Mid:=fun x => x = answer (move s d a b q rev C)) ?_ ?_
  · refine invoke_all_M ?_ (fun _ h => h.trans ?_)
    all_goals
      erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,Rep_pair_M]
      simp only [Rep.first,Rep.second,Rep_extract_M,Closing.answer_val,job_left,job_right,
        rawMove,ExtDiagonalLink.linkM,fstPair,sndPair,fieldM_node2_1]
    · exact ⟨lt₁,one⟩
    rfl
  intro x hx
  refine clause_bind_all_M (Mid:=fun y => y = answer (move s e b b (both q) rev (onward s d a b q rev C))) ?_ ?_
  · refine invoke_all_M ?_ (fun _ h => h.trans ?_)
    all_goals
      erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,Rep_pair_M,there_eval]
      simp only [Rep.Link_b,Rep.Link_q,Rep.Link_rev,Rep.fieldsLink,Rep.first,Rep.second,
        Rep_via_M,Rep_extract_M,Closing.answer_val,job_left,job_right,Calc_fst_M,Calc_input_M,
        rawMove,ExtDiagonalLink.linkM,fstPair,sndPair,fieldM_node2_2,hx]
    · exact ⟨lt₂,two⟩
    rfl
  intro y hy
  refine pure_all_M ?_
  erw [join_eval]
  simp only [Rep_via_M,Rep_answer_M,Calc_fst_M,Calc_input_M,sndPair,fstPair,hx,hy]

theorem chain_back (s d e a b q rev C : M) (dir : rev ≠ Z)
    (one : Done (move s e b b (both q) rev C))
    (two : Done (move s d a b q rev (onward s e b b (both q) rev C))) :
    Done (move s (node2M 6 d e) a b q rev C) ∧
    answer (move s (node2M 6 d e) a b q rev C) =
      joinPieces (answer (move s e b b (both q) rev C)) (answer (move s d a b q rev (onward s e b b (both q) rev C))) := by
  have lt₁ : at1 pathRank (move s e b b (both q) rev C) <ₚ
      at1 pathRank (move s (node2M 6 d e) a b q rev C) := by
    rw [rank_move,rank_move]
    apply sub_move
    · rw [ht_chain]; exact leSucc (le_maxM_right ..)
    rw [both,ht_both]; exact leR _
  have lt₂ : at1 pathRank (move s d a b q rev (onward s e b b (both q) rev C)) <ₚ
      at1 pathRank (move s (node2M 6 d e) a b q rev C) := by
    rw [rank_move,rank_move]
    apply sub_move
    · rw [ht_chain]; exact leSucc (le_maxM_left ..)
    exact leTrans (leStep _) (leStep _)
  apply finish
  apply selected (i:=6) s (node2M 6 d e) Z (ExtDiagonalLink.linkM a b q rev C) (by rw [node2M,headCons]) rfl
  apply selected_right
  · simp only [Rep.Link_rev,Rep.fieldsLink,Rep.first,Rep.second,Closing.answer_val,job_left,job_right,
      rawMove,ExtDiagonalLink.linkM,fstPair,sndPair]
    exact dir
  refine clause_bind_all_M (Mid:=fun x => x = answer (move s e b b (both q) rev C)) ?_ ?_
  · refine invoke_all_M ?_ (fun _ h => h.trans ?_)
    all_goals
      erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,Rep_pair_M,there_eval]
      simp only [Rep.Link_b,Rep.Link_q,Rep.Link_rev,Rep.Link_roof,Rep.fieldsLink,
        Rep.first,Rep.second,Rep_extract_M,Closing.answer_val,job_left,job_right,
        rawMove,ExtDiagonalLink.linkM,fstPair,sndPair,fieldM_node2_2]
    · exact ⟨lt₁,one⟩
    rfl
  intro x hx
  refine clause_bind_all_M (Mid:=fun y => y = answer (move s d a b q rev (onward s e b b (both q) rev C))) ?_ ?_
  · refine invoke_all_M ?_ (fun _ h => h.trans ?_)
    all_goals
      erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,Rep_pair_M,old_eval]
      simp only [Rep.Link_a,Rep.Link_b,Rep.Link_q,Rep.Link_rev,Rep.fieldsLink,Rep.first,Rep.second,
        Rep_via_M,Rep_extract_M,Closing.answer_val,job_left,job_right,Calc_fst_M,Calc_input_M,
        rawMove,ExtDiagonalLink.linkM,fstPair,sndPair,fieldM_node2_1,hx]
    · exact ⟨lt₂,two⟩
    rfl
  intro y hy
  refine pure_all_M ?_
  erw [join_eval]
  simp only [Rep_via_M,Rep_answer_M,Calc_fst_M,Calc_input_M,sndPair,fstPair,hx,hy]

#print axioms chain_back
#print axioms chain_forth
end StockSponsor.PRA.Delayed.Paths
