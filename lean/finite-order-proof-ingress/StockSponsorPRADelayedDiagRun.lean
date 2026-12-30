import StockSponsorPRADelayedDiagPoint
/-!
**Search terms** · Extensionality | diagonal | historical Relate | set equality | MOVE | ordered Link | hereditary substitution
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

namespace Diag
open ReadDispatch (selected_left selected_right)

def openJob (s x a b q C : M) := ask s q (readRoof s x x a b C)
def pointJob (s x y b q C : M) := Upper.flagged s (both q) O (pointRoof s x y b C)
noncomputable def openVal (s x a b q rev C : M) :=
  openPartM s x x a b rev C (answer (openJob s x a b q C))
noncomputable def pointVal (s x y b q rev C : M) :=
  part s x y b rev C (answer (pointJob s x y b q C))

theorem open_lt (s x y a b q rev C D : M) :
    at1 pathRank (openJob s x a b q D) <ₚ at1 pathRank (move s (node2M 4 x y) a b q rev C) := by
  rw [openJob,rank_ask,rank_move]; exact ask_to_read ..

theorem point_lt (s x y a b q rev C D : M) :
    at1 pathRank (pointJob s x y b q D) <ₚ at1 pathRank (move s (node2M 4 x y) a b q rev C) := by
  rw [pointJob,Upper.flag_rank,rank_move]
  exact leTrans (ask_to_read s (node2M 0 x y) (both q))
    (leTrans (leStep _) (sub_move _ (by rw [ht_diag,ht_read]; exact leR _) (by rw [both,ht_both]; exact leR _)))

set_option linter.unusedSimpArgs false in
theorem forward_run (s x y a b q rev C : M) (dir : rev = Z)
    (one : Done (openJob s x a b q C))
    (two : Done (pointJob s x y b q (G (openVal s x a b q rev C)))) :
    Done (move s (node2M 4 x y) a b q rev C) ∧
    answer (move s (node2M 4 x y) a b q rev C) =
      joinPieces (openVal s x a b q rev C) (pointVal s x y b q rev (G (openVal s x a b q rev C))) := by
  have lt₁ := open_lt s x y a b q rev C C
  have lt₂ := point_lt s x y a b q rev C (G (openVal s x a b q rev C))
  apply finish
  apply selected (i:=4) s (node2M 4 x y) Z (ExtDiagonalLink.linkM a b q rev C) (by rw [node2M,headCons]) rfl
  apply selected_left
  · simp only [Rep.Link_rev,Rep.fieldsLink,Rep.first,Rep.second,Closing.answer_val,job_left,job_right,
      rawMove,ExtDiagonalLink.linkM,fstPair,sndPair]
    exact dir
  refine clause_bind_all_M (Mid:=fun x' => x' = openVal s x a b q rev C) ?_ ?_
  · refine clause_bind_all_M (Mid:=fun z => z = answer (openJob s x a b q C)) ?_ ?_
    · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
      all_goals
        erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,readAsk_eval]
        simp only [Rep.Link_a,Rep.Link_b,Rep.Link_q,Rep.Link_rev,Rep.Link_roof,Rep.fieldsLink,Rep.first,Rep.second,
              Rep_via_M,Rep_extract_M,Closing.answer_val,job_left,job_right,Calc_fst_M,Calc_input_M,
              rawMove,ExtDiagonalLink.linkM,fstPair,sndPair,fieldM_node2_1,fieldM_node2_2,there_eval,old_eval]
      · exact ⟨lt₁,one⟩
      rfl
    intro z hz
    refine pure_all_M ?_
    erw [readPart_eval]
    simp only [Rep.Link_a,Rep.Link_b,Rep.Link_q,Rep.Link_rev,Rep.Link_roof,Rep.fieldsLink,Rep.first,Rep.second,
              Rep_via_M,Rep_extract_M,Closing.answer_val,job_left,job_right,Calc_fst_M,Calc_input_M,
              rawMove,ExtDiagonalLink.linkM,fstPair,sndPair,fieldM_node2_1,fieldM_node2_2,there_eval,old_eval,hz]
    rfl
  intro x' hx
  refine clause_bind_all_M (Mid:=fun y' => y' = pointVal s x y b q rev (G (openVal s x a b q rev C))) ?_ ?_
  · refine clause_bind_all_M (Mid:=fun z => z = answer (pointJob s x y b q (G (openVal s x a b q rev C)))) ?_ ?_
    · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
      all_goals
        erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,pointAsk_eval]
        simp only [Rep.Link_a,Rep.Link_b,Rep.Link_q,Rep.Link_rev,Rep.Link_roof,Rep.fieldsLink,Rep.first,Rep.second,
              Rep_via_M,Rep_extract_M,Closing.answer_val,job_left,job_right,Calc_fst_M,Calc_input_M,
              rawMove,ExtDiagonalLink.linkM,fstPair,sndPair,fieldM_node2_1,fieldM_node2_2,there_eval,old_eval,hx]
      · exact ⟨lt₂,two⟩
      rfl
    intro z hz
    refine pure_all_M ?_
    erw [pointPart_eval]
    simp only [Rep.Link_a,Rep.Link_b,Rep.Link_q,Rep.Link_rev,Rep.Link_roof,Rep.fieldsLink,Rep.first,Rep.second,
              Rep_via_M,Rep_extract_M,Closing.answer_val,job_left,job_right,Calc_fst_M,Calc_input_M,
              rawMove,ExtDiagonalLink.linkM,fstPair,sndPair,fieldM_node2_1,fieldM_node2_2,there_eval,old_eval,hz,hx]
    rfl
  intro y' hy
  refine pure_all_M ?_
  erw [join_eval]
  simp only [Rep_via_M,Rep_answer_M,Calc_fst_M,Calc_input_M,sndPair,fstPair,hx,hy]

set_option linter.unusedSimpArgs false in
theorem reverse_run (s x y a b q rev C : M) (dir : rev ≠ Z)
    (one : Done (pointJob s x y b q C))
    (two : Done (openJob s x a b q (G (pointVal s x y b q rev C)))) :
    Done (move s (node2M 4 x y) a b q rev C) ∧
    answer (move s (node2M 4 x y) a b q rev C) =
      joinPieces (pointVal s x y b q rev C) (openVal s x a b q rev (G (pointVal s x y b q rev C))) := by
  have lt₁ := point_lt s x y a b q rev C C
  have lt₂ := open_lt s x y a b q rev C (G (pointVal s x y b q rev C))
  apply finish
  apply selected (i:=4) s (node2M 4 x y) Z (ExtDiagonalLink.linkM a b q rev C) (by rw [node2M,headCons]) rfl
  apply selected_right
  · simp only [Rep.Link_rev,Rep.fieldsLink,Rep.first,Rep.second,Closing.answer_val,job_left,job_right,
      rawMove,ExtDiagonalLink.linkM,fstPair,sndPair]
    exact dir
  refine clause_bind_all_M (Mid:=fun x' => x' = pointVal s x y b q rev C) ?_ ?_
  · refine clause_bind_all_M (Mid:=fun z => z = answer (pointJob s x y b q C)) ?_ ?_
    · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
      all_goals
        erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,pointAsk_eval]
        simp only [Rep.Link_a,Rep.Link_b,Rep.Link_q,Rep.Link_rev,Rep.Link_roof,Rep.fieldsLink,Rep.first,Rep.second,
              Rep_via_M,Rep_extract_M,Closing.answer_val,job_left,job_right,Calc_fst_M,Calc_input_M,
              rawMove,ExtDiagonalLink.linkM,fstPair,sndPair,fieldM_node2_1,fieldM_node2_2,there_eval,old_eval]
      · exact ⟨lt₁,one⟩
      rfl
    intro z hz
    refine pure_all_M ?_
    erw [pointPart_eval]
    simp only [Rep.Link_a,Rep.Link_b,Rep.Link_q,Rep.Link_rev,Rep.Link_roof,Rep.fieldsLink,Rep.first,Rep.second,
              Rep_via_M,Rep_extract_M,Closing.answer_val,job_left,job_right,Calc_fst_M,Calc_input_M,
              rawMove,ExtDiagonalLink.linkM,fstPair,sndPair,fieldM_node2_1,fieldM_node2_2,there_eval,old_eval,hz]
    rfl
  intro x' hx
  refine clause_bind_all_M (Mid:=fun y' => y' = openVal s x a b q rev (G (pointVal s x y b q rev C))) ?_ ?_
  · refine clause_bind_all_M (Mid:=fun z => z = answer (openJob s x a b q (G (pointVal s x y b q rev C)))) ?_ ?_
    · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
      all_goals
        erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,readAsk_eval]
        simp only [Rep.Link_a,Rep.Link_b,Rep.Link_q,Rep.Link_rev,Rep.Link_roof,Rep.fieldsLink,Rep.first,Rep.second,
              Rep_via_M,Rep_extract_M,Closing.answer_val,job_left,job_right,Calc_fst_M,Calc_input_M,
              rawMove,ExtDiagonalLink.linkM,fstPair,sndPair,fieldM_node2_1,fieldM_node2_2,there_eval,old_eval,hx]
      · exact ⟨lt₂,two⟩
      rfl
    intro z hz
    refine pure_all_M ?_
    erw [readPart_eval]
    simp only [Rep.Link_a,Rep.Link_b,Rep.Link_q,Rep.Link_rev,Rep.Link_roof,Rep.fieldsLink,Rep.first,Rep.second,
              Rep_via_M,Rep_extract_M,Closing.answer_val,job_left,job_right,Calc_fst_M,Calc_input_M,
              rawMove,ExtDiagonalLink.linkM,fstPair,sndPair,fieldM_node2_1,fieldM_node2_2,there_eval,old_eval,hz,hx]
    rfl
  intro y' hy
  refine pure_all_M ?_
  erw [join_eval]
  simp only [Rep_via_M,Rep_answer_M,Calc_fst_M,Calc_input_M,sndPair,fstPair,hx,hy]

#print axioms forward_run
#print axioms reverse_run
end Diag
end StockSponsor.PRA.Delayed.Paths
