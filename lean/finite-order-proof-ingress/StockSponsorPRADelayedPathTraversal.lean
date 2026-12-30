import StockSponsorPRADelayedPathTotal
/-!
**Search terms** · EqSubst | historical Relate | descriptor height | move and ask bounds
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

open DRecWire (menu tagAt caseList rankPR runAt)
open Static (Pack endRules exposureRules)
variable {J B : Type} [Pack J] [Pack B] {f : D → J → B}


open ExtDiagonalMoves (flip_tag)
def ends (d : M) := at1 (Static.DRec.run endRules).out.pr (pairN d Z)
def expose (d : M) := at1 (Static.DRec.run exposureRules).out.pr (pairN d Z)

theorem ends_flip (d : M) :
    ends (node1M 5 d) = pairN (G (ends d)) (F (ends d)) := by
  apply drec_finish _ ends_total
  unfold menu caseList
  refine dispatch_hit_all_M (i:=5) ?_ rfl ?_
  · rw [tagAt,fstPair,node1M,headCons]
  refine clause_bind_all_M (Mid:=fun x => x = ends d) ?_ ?_
  · refine invoke_all_M ?_ (fun _ h => h.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node1M_ne_zero _ _) 1
    · erw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,
        fstPair,sndPair,fieldM_node1_1]
      rfl
  intro a ha
  refine pure_all_M ?_
  erw [Rep_pair_M]
  simp only [Rep_first_M,Rep_second_M,Rep_answer_M,sndPair,ha]

theorem ends_chain (d e : M) :
    ends (node2M 6 d e) = pairN (F (ends d)) (G (ends e)) := by
  apply drec_finish _ ends_total
  unfold menu caseList
  refine dispatch_hit_all_M (i:=6) ?_ rfl ?_
  · rw [tagAt,fstPair,node2M,headCons]
  refine clause_bind_all_M (Mid:=fun x => x = ends d) ?_ ?_
  · refine invoke_all_M ?_ (fun _ h => h.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 1
    · erw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,
        fstPair,sndPair,fieldM_node2_1]
      rfl
  intro a ha
  refine clause_bind_all_M (Mid:=fun x => x = ends e) ?_ ?_
  · refine clause_before_all_M ?_
    rw [input_fst,fstPair]
    refine invoke_all_M ?_ (fun _ h => h.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 2
    · erw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,
        fstPair,sndPair,fieldM_node2_2]
      rfl
  intro b hb
  refine pure_all_M ?_
  erw [Rep_pair_M]
  simp only [Rep_first_M,Rep_second_M,Rep_via_M,Calc_fst_M,Calc_input_M,Rep_answer_M,sndPair,fstPair,hb,ha]

open StockRawAppend (app)
open Static.Relate (Exposure)

def swap (p : M) :=
  pairN (F p) (pairN (F (G (G p))) (pairN (F (G p)) (lnSymM (G (G (G p))))))

def combine (p q : M) :=
  pairN (pairN (app (F (F p)) (F (F q))) (app (G (F q)) (G (F p))))
    (pairN (F (G p)) (pairN (F (G (G q))) (lnTransM (G (G (G p))) (G (G (G q))))))

theorem swap_val {a : X → Exposure} (p : Rep u a) (z : M) :
    at1 p.Relate_flipView.out.pr z = swap (at1 p.out.pr z) := by
  unfold Rep.Relate_flipView
  simp only [id,Rep_pair_M,Rep.Line_sym,args1_M,Rep_first_M,Rep_second_M]
  rfl

theorem combine_val {a b : X → Exposure} (p : Rep u a) (q : Rep u b) (z : M) :
    at1 (p.Relate_sequence q).out.pr z = combine (at1 p.out.pr z) (at1 q.out.pr z) := by
  unfold Rep.Relate_sequence
  simp only [id,Rep_pair_M,Rep.Line_trans,args2_M,Rep_append_M,Rep_first_M,Rep_second_M]
  rfl

theorem expose_flip (d : M) :
    expose (node1M 5 d) = swap (expose d) := by
  apply drec_finish _ expose_total
  unfold menu caseList
  refine dispatch_hit_all_M (i:=5) ?_ rfl ?_
  · rw [tagAt,fstPair,node1M,headCons]
  refine clause_bind_all_M (Mid:=fun x => x = expose d) ?_ ?_
  · refine invoke_all_M ?_ (fun _ h => h.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node1M_ne_zero _ _) 1
    · erw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,
        fstPair,sndPair,fieldM_node1_1]
      rfl
  intro a ha
  refine pure_all_M ?_
  erw [swap_val]
  simp only [Rep_answer_M,sndPair,ha]

theorem expose_chain (d e : M) :
    expose (node2M 6 d e) = combine (expose d) (expose e) := by
  apply drec_finish _ expose_total
  unfold menu caseList
  refine dispatch_hit_all_M (i:=6) ?_ rfl ?_
  · rw [tagAt,fstPair,node2M,headCons]
  refine clause_bind_all_M (Mid:=fun x => x = expose d) ?_ ?_
  · refine invoke_all_M ?_ (fun _ h => h.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 1
    · erw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,
        fstPair,sndPair,fieldM_node2_1]
      rfl
  intro a ha
  refine clause_bind_all_M (Mid:=fun x => x = expose e) ?_ ?_
  · refine clause_before_all_M ?_
    rw [input_fst,fstPair]
    refine invoke_all_M ?_ (fun _ h => h.trans ?_)
    · rw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,fstPair]
      exact fieldM_lt_any (node2M_ne_zero _ _ _) 2
    · erw [Rep_pair_M,Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,
        fstPair,sndPair,fieldM_node2_2]
      rfl
  intro b hb
  refine pure_all_M ?_
  erw [combine_val]
  simp only [Rep_via_M,Calc_fst_M,Calc_input_M,Rep_answer_M,sndPair,fstPair,hb,ha]

#print axioms ends_flip
#print axioms ends_chain
#print axioms expose_flip
#print axioms expose_chain
end StockSponsor.PRA.Delayed.Paths
