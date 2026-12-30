import StockSponsorPRADelayedPathStitch
/-!
**Search terms** · Extensionality | guard request | EqSubst | historical Relate | set equality | MOVE | ordered Link | hereditary substitution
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

namespace Upper
open Linked.ReadSet (pack L collect left_eval right_eval collect_eval)
open Z3Source (SortTy)
open ReadDispatch (requests selected_left selected_right kind_model sort_model)

def source (s d C : M) := pack s (F (ends d)) (G (ends d)) C
def freshA (w : M) := Linked.ReadSet.first w
def freshB (w : M) := Linked.ReadSet.second w
def call (s d w rev H : M) :=
  move s d (freshA w) (freshB w) (node2M 0 (freshA w) (freshB w)) rev H
def leftMove (s d C : M) := call s d (source s d C) Z (L (source s d C))
def rightMove (s d C : M) := call s d (source s d C) O (Linked.ReadSet.R (source s d C))

theorem cover {n : X → Static.Relate.Need} (g : Rep u s) (r : Rep u n) (z : M) :
    at1 (g.Relate_cover r).out.pr z = source (at1 g.out.pr z) (at1 r.Need_d.out.pr z)
      (at1 r.Need_roof.out.pr z) := by
  change at1 (g.pair (r.Need_d.D_ends.first.pair (r.Need_d.D_ends.second.pair r.Need_roof))).out.pr z = _
  have e : at1 r.Need_d.D_ends.out.pr z = ends (at1 r.Need_d.out.pr z) := by
    rw [Rep.D_ends,Static.DRec.applyAt,Rep_ofCode_M,Rep_pair_M,Rep_K_M,lit_zero]; rfl
  simp only [Rep_pair_M,Rep_first_M,Rep_second_M,e]
  rfl

def flagged (s d g C : M) := rawAsk s Z (pairN d (pairN g C))

theorem flag_rank (s d g C : M) : at1 pathRank (flagged s d g C) = askRank s d := by
  rw [flagged,path_ask,fstPair]

theorem drops (g s d C w rev H : M) : at1 pathRank (call s d w rev H) <ₚ at1 pathRank (flagged (S s) d g C) := by
  rw [call,rank_move,flag_rank]
  exact move_to_set ..
theorem scheduleFlag (g s d D : M)
    (hl : Done (leftMove s d D)) (hr : Done (rightMove s d D)) :
    Done (flagged (S s) d g D) ∧
    answer (flagged (S s) d g D) = collect (source s d D)
      (answer (leftMove s d D)) (answer (rightMove s d D)) := by
  let z : Rep (fun w => Static.code (Static.Relate.setIn w))
      (fun w => (SortTy.set w.1,w.2)) := Rep.answer (fun _ => 0) _
  let t : Rep (fun w => Static.code (Static.Relate.setIn w)) (fun w => w.1) :=
    ⟨(z.first.out.minus (Static.K 1)).change (fun _ => Nat.add_sub_cancel _ _)⟩
  let a := z.second.second
  let u := flagged (S s) d g D
  have ht : at1 t.out.pr u = s := by
    unfold t z u
    erw [Calc_change_M,Calc_minus_M,Rep_first_M,Closing.answer_val,Calc_K_M,flagged,rawAsk,
      sndPair,fstPair,show (lit 1 : M) = S Z from rfl,subS,subZ,predS]
    exact fun _ => Nat.add_sub_cancel _ _
  have hd : at1 a.Need_d.out.pr u = d := by
    unfold a z u Rep.Need_d Rep.fieldsNeed
    erw [Rep_first_M,Rep_second_M,Rep_second_M,Closing.answer_val,flagged,rawAsk,sndPair,
      sndPair,sndPair,fstPair]
  have hc : at1 (t.Relate_cover a).out.pr u = source s d D := by
    rw [cover,hd,ht]
    unfold a z u Rep.Need_roof Rep.fieldsNeed
    erw [Rep_second_M,Rep_second_M,Rep_second_M,Rep_second_M,Closing.answer_val,flagged,
      rawAsk,sndPair,sndPair,sndPair,sndPair,sndPair]
  have ho : at1 z.second.first.out.pr u = Z := by
    unfold z u
    erw [Rep_first_M,Rep_second_M,Closing.answer_val,flagged,rawAsk,sndPair,sndPair,fstPair]
  apply finish
  unfold historical requests
  apply selected_left (by rw [kind_model,flagged,rawAsk,fstPair])
  apply selected_right (by rw [sort_model,flagged,rawAsk,sndPair,fstPair]; exact Equations.nz _)
  refine clause_bind_all_M (Mid := fun q => q = answer (leftMove s d D)) ?_ ?_
  · refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,Rep_pair_M,left_eval,hd,ht,ho,hc]
      exact ⟨drops g s d D (source s d D) Z _,hl⟩
    · erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,Rep_pair_M,left_eval,hd,ht,ho,hc]
      rfl
  intro p hp
  refine clause_bind_all_M (Mid := fun q => q = answer (rightMove s d D)) ?_ ?_
  · refine clause_before_all_M ?_
    erw [Calc_fst_M,Calc_input_M,fstPair]
    refine invoke_all_M ?_ (fun _ e => e.trans ?_)
    · erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,Rep_pair_M,right_eval,hd,ht,ho,hc]
      exact ⟨drops g s d D (source s d D) O _,hr⟩
    · erw [Calc_zip_M,Calc_K_M,Rep_pair_M,Rep_pair_M,Rep_pair_M,right_eval,hd,ht,ho,hc]
      rfl
  intro q hq
  refine pure_all_M ?_
  erw [collect_eval,Rep_via_M,Calc_before_M]
  simp only [Calc_fst_M,Calc_input_M,fstPair,Rep_via_M,Closing.answer_val,sndPair,hp,hq]
  erw [hc]


theorem schedule (s d D : M)
    (hl : Done (leftMove s d D)) (hr : Done (rightMove s d D)) :
    Done (ask (S s) d D) ∧
    answer (ask (S s) d D) = collect (source s d D)
      (answer (leftMove s d D)) (answer (rightMove s d D)) := by
  exact scheduleFlag Z s d D hl hr

#print axioms scheduleFlag
#print axioms schedule
end Upper
end StockSponsor.PRA.Delayed.Paths
