import StockSponsorPRADelayedPathBase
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

theorem rank_ask (t d C : M) : at1 pathRank (ask t d C) = askRank t d := by
  rw [ask,path_ask,fstPair]
theorem rank_move (t d a b q r C : M) : at1 pathRank (move t d a b q r C) = moveRank t d q := by
  rw [move,path_move,ExtDiagonalLink.descriptor,ExtDiagonalLink.linkM,sndPair,sndPair,fstPair]

theorem read_run (s x y a b q rev D : M)
    (done : Done (ask s q (readRoof s x y a b D))) :
    Done (move s (node2M 0 x y) a b q rev D) ∧
    answer (move s (node2M 0 x y) a b q rev D) =
      openPartM s x y a b rev D (answer (ask s q (readRoof s x y a b D))) := by
  have lt : at1 pathRank (ask s q (readRoof s x y a b D)) <ₚ
      at1 pathRank (move s (node2M 0 x y) a b q rev D) := by
    rw [rank_ask,rank_move]
    exact ask_to_read ..
  apply finish
  apply selected (i:=0) s (node2M 0 x y) Z (ExtDiagonalLink.linkM a b q rev D) (by rw [node2M,headCons]) rfl
  refine clause_bind_all_M (Mid := fun u => u = answer (ask s q (readRoof s x y a b D))) ?_ ?_
  · refine invoke_all_M ?_ (fun u h => h.trans ?_)
    · erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,readAsk_eval]
      simp only [Rep.Link_a,Rep.Link_b,Rep.Link_q,Rep.Link_roof,Rep.fieldsLink,
        Rep.first,Rep.second,Rep_extract_M,Closing.answer_val,job_left,job_right,move,rawMove,ExtDiagonalLink.linkM,
        fstPair,sndPair,fieldM_node2_1,fieldM_node2_2]
      exact ⟨lt,done⟩
    · erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,readAsk_eval]
      simp only [Rep.Link_a,Rep.Link_b,Rep.Link_q,Rep.Link_roof,Rep.fieldsLink,
        Rep.first,Rep.second,Rep_extract_M,Closing.answer_val,job_left,job_right,rawMove,ExtDiagonalLink.linkM,
        fstPair,sndPair,fieldM_node2_1,fieldM_node2_2]
      rfl
  intro u h
  refine pure_all_M ?_
  erw [readPart_eval]
  simp only [Rep.Link_a,Rep.Link_b,Rep.Link_rev,Rep.Link_roof,Rep.fieldsLink,
    Rep.first,Rep.second,Rep_extract_M,Closing.answer_val,job_left,job_right,rawMove,ExtDiagonalLink.linkM,
    Rep_via_M,Calc_fst_M,Calc_input_M,fstPair,sndPair,fieldM_node2_1,fieldM_node2_2,h]


open Linked (relMatrix open_relation useIffM methodM readAt rightT complete_pair apply_cons apply_nil wrap_allT wrap_notT
  wrap_andF wrap_notF wrap_andT use_imp)
open Closing (check_inst check_split check_clash)

theorem delivers_read (s x y a b rev D p T : M) (hx : Stable x) (hy : Stable y)
    (ha : Stable a) (hb : Stable b)
    (main : memM (sPosM (eqAt (S s) x y)) D = O)
    (child : treeCheckM p (readRoof s x y a b D) = O)
    (arg : memM (sPosM (fromAtom x y a b rev)) D = O) :
    Delivers D (toAtom x y a b rev) (openPartM s x y a b rev D p) T := by
  have aux : Keeps D (G (openPartM s x y a b rev D p)) ∧
      memM (sPosM (toAtom x y a b rev)) (G (openPartM s x y a b rev D p)) = O := by
    by_cases h : rev = Z <;>
      simp only [openPartM,useIffM,methodM,toAtom,readAt,rightT,sndPair,h,ite_true,ite_false] <;>
      constructor
    all_goals first | exact inside .. | repeat first | apply Keeps.push | exact keeps_self _
  refine ⟨aux.1,aux.2,?_⟩
  intro ok
  unfold fromAtom at arg
  rw [eq_succ] at main
  change memM (sPosM (eAllM s (eAllM s (relMatrix s x y)))) D = O at main
  unfold openPartM useIffM at ok ⊢
  simp only [sndPair] at ok
  simp only [fstPair,complete_pair,apply_cons,wrap_allT,wrap_notT,wrap_andF,wrap_notF,wrap_andT]
  apply check_inst main ((termOkM_iff ..).mpr ha.1)
  rw [plug_all]
  apply check_inst (inside ..) ((termOkM_iff ..).mpr hb.1)
  change treeCheckM _ (consN (sPosM (plugM b Z (plugM a O (relMatrix s x y)))) _) = O
  rw [open_relation _ _ _ _ _ hx hy ha hb]
  apply use_imp (inside ..) child
  apply check_split (inside ..)
  by_cases h : rev = Z <;>
    simp only [h,ite_true,ite_false,methodM,fstPair,apply_cons,apply_nil,wrap_notT,
      wrap_andF,wrap_notF] at arg ok ⊢
  all_goals simp only [sndPair] at ok
  · apply use_imp (inside ..)
    · apply check_clash _ (inside ..)
      repeat first | exact arg | apply memM_cons_tail
    · exact ok
  · apply use_imp (memM_cons_tail (inside ..))
    · apply check_clash _ (inside ..)
      repeat first | exact arg | apply memM_cons_tail
    · exact ok

theorem read_step (h : Rules P R) (w : memM (sPosM (eqAt (S t) x y)) C = O)
    (hx : Stable x) (hy : Stable y)
    (ih : Solve R t q (readRoof t x y a b C)) : Travel R t (node2M 0 x y) a b q rev C T := by
  intro _ v arg
  have ext : Keeps C (readRoof t x y a b C) :=
    ((((keeps_self C).push _).push _).push _).push _
  obtain ⟨ha,hb⟩ := v.stable h
  obtain ⟨done,ok⟩ := ih (v.weaken h ext).1 (by rw [v.2,fstPair,sndPair]; exact inside ..)
  obtain ⟨fin,e⟩ := read_run t x y a b q rev C done
  rw [ends,Numeric.ends_read,fstPair,sndPair] at arg ⊢
  refine ⟨fin,?_⟩
  rw [e]
  exact delivers_read _ _ _ _ _ _ _ _ _ hx hy ha hb w ok arg

#print axioms read_run
#print axioms delivers_read
#print axioms read_step
end StockSponsor.PRA.Delayed.Paths
