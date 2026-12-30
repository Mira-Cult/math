import StockSponsorPRADelayedPathRead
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

open ExtDiagonalLink (mk)
open Static.Relate (flipCase chainCase)
noncomputable def toggle (r : M) : M := if r = Z then O else Z
def both (q : M) := node2M 6 (node1M 5 q) q

theorem swap_eval (p : Rep u v) (z : M) :
    at1 p.Link_swap.out.pr z =
      ExtDiagonalLink.linkM (at1 p.Link_b.out.pr z) (at1 p.Link_a.out.pr z)
        (node1M 5 (at1 p.Link_q.out.pr z)) (toggle (at1 p.Link_rev.out.pr z))
        (at1 p.Link_roof.out.pr z) := by
  change at1 (p.Link_b.Link_mk p.Link_a p.Link_q.D_flip p.Link_rev.not p.Link_roof).out.pr z = _
  rw [mk,ExtDiagonalLink.flip,Rep.not,Calc_change_M,Calc_pick_M,Calc_K_M,Calc_K_M,lit_one,lit_zero]
  rfl

theorem there_eval {c : X → RichGentzen.Br} (p : Rep u v) (g : Rep u c) (z : M) :
    at1 (p.Link_there g).out.pr z =
      ExtDiagonalLink.linkM (at1 p.Link_b.out.pr z) (at1 p.Link_b.out.pr z)
        (both (at1 p.Link_q.out.pr z)) (at1 p.Link_rev.out.pr z) (at1 g.out.pr z) := by
  change at1 (p.Link_b.Link_mk p.Link_b p.Link_q.D_both p.Link_rev g).out.pr z = _
  rw [mk,ExtDiagonalLink.both]
  rfl

theorem old_eval {c : X → RichGentzen.Br} (p : Rep u v) (g : Rep u c) (z : M) :
    at1 (p.Link_old g).out.pr z =
      ExtDiagonalLink.linkM (at1 p.Link_a.out.pr z) (at1 p.Link_b.out.pr z)
        (at1 p.Link_q.out.pr z) (at1 p.Link_rev.out.pr z) (at1 g.out.pr z) := by
  change at1 (p.Link_a.Link_mk p.Link_b p.Link_q p.Link_rev g).out.pr z = _
  rw [mk]

theorem flip_run (s d a b q rev C : M)
    (done : Done (move s d b a (node1M 5 q) (toggle rev) C)) :
    Done (move s (node1M 5 d) a b q rev C) ∧
    answer (move s (node1M 5 d) a b q rev C) =
      answer (move s d b a (node1M 5 q) (toggle rev) C) := by
  have lt : at1 pathRank (move s d b a (node1M 5 q) (toggle rev) C) <ₚ
      at1 pathRank (move s (node1M 5 d) a b q rev C) := by
    rw [rank_move,rank_move]
    exact sub_move _ (by rw [ht_flip]; exact leR _) (by rw [ht_flip]; exact leStep _)
  apply finish
  apply selected (i:=5) s (node1M 5 d) Z (ExtDiagonalLink.linkM a b q rev C) (by rw [node1M,headCons]) rfl
  refine invoke_all_M ?_ (fun _ h => h.trans ?_)
  unfold move
  all_goals
    erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,Rep_pair_M,swap_eval]
    simp only [Rep.Link_a,Rep.Link_b,Rep.Link_q,Rep.Link_rev,Rep.Link_roof,Rep.fieldsLink,
      Rep.first,Rep.second,Rep_extract_M,Closing.answer_val,job_left,job_right,rawMove,
      ExtDiagonalLink.linkM,fstPair,sndPair,fieldM_node1_1]
  · exact ⟨lt,done⟩
  rfl

theorem flip_step (h : Rules P R) (u : R (pairN (S t) C) d)
    (ih : Travel R t d b a (node1M 5 q) (toggle rev) C T) :
    Travel R t (node1M 5 d) a b q rev C T := by
  intro _ v arg
  rw [ends_flip,fstPair,sndPair] at arg ⊢
  have ea : fromAtom (F (ends d)) (G (ends d)) b a (toggle rev) =
      fromAtom (G (ends d)) (F (ends d)) a b rev := by
    by_cases e : rev = Z <;> simp only [fromAtom,toggle,e,ite_true,ite_false,oneNeZero]
  have eb : toAtom (F (ends d)) (G (ends d)) b a (toggle rev) =
      toAtom (G (ends d)) (F (ends d)) a b rev := by
    by_cases e : rev = Z <;> simp only [toAtom,toggle,e,ite_true,ite_false,oneNeZero]
  obtain ⟨done,ok⟩ := ih u (v.flip h) (by rw [ea]; exact arg)
  obtain ⟨fin,f⟩ := flip_run _ _ _ _ _ _ _ done
  rw [f,← eb]
  exact ⟨fin,ok⟩

#print axioms flip_run
#print axioms flip_step
end StockSponsor.PRA.Delayed.Paths
