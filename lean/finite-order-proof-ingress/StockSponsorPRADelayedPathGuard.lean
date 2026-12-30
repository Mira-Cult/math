import StockSponsorPRADelayedPathUpper
/-!
**Search terms** · Extensionality | guard request | historical Relate | set equality | MOVE | ordered Link | hereditary substitution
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

open Upper (flagged)
namespace Base
open StockRawAppend (app app_cons app_zero)
open Linked (complete complete_eval bit_eval tree tree_eval)
open Linked.ReadNat (front old old_word old_eval)
open Static.Relate (View Aid)
open RichGentzen (E Br)
variable {a b : X → E} {c : X → Br} {rev : X → Bool}


noncomputable def guarded (d C : M) :=
  complete (F (expose d)) (supply (F (G (G (expose d)))) (G (ends d)) (roof d C))

theorem finish_guard {v : X → View} (g : Rep u rev) (p : Rep u a) (q : Rep u b)
    (c : Rep u c) (r : Rep u v) (z : M)
    (hg : at1 g.out.pr z = O) :
    at1 (g.Relate_finish p q c r).out.pr z =
      supply (F (G (at1 r.out.pr z))) (at1 q.out.pr z) (at1 c.out.pr z) := by
  unfold Rep.Relate_finish
  erw [bit_eval,hg,ite_eq_right oneNeZero,supply_eval,Rep_first_M,Rep_second_M]

theorem nat_guard {d : X → D} {g : X → Bool} (l : Rep u rev) (f : Rep u g) (h : Rep u d)
    (c : Rep u c) (z : M) (hl : at1 l.out.pr z = Z) (hf : at1 f.out.pr z = O) :
    at1 (l.Relate_nat f h c).out.pr z = guarded (at1 h.out.pr z) (at1 c.out.pr z) := by
  have he : at1 (h.Relate_showNat l).out.pr z = expose (at1 h.out.pr z) := by
    rw [Rep.Relate_showNat,Static.DRec.applyAt,Rep_ofCode_M,Rep_pair_M,hl]; rfl
  have ep : at1 h.D_ends.out.pr z = ends (at1 h.out.pr z) := by
    rw [Rep.D_ends,Static.DRec.applyAt,Rep_ofCode_M,Rep_pair_M,Rep_K_M,lit_zero]; rfl
  unfold Rep.Relate_nat
  dsimp only
  rw [complete_eval,finish_guard _ _ _ _ _ z hf]
  simp only [Rep_append_M,Rep_second_M,Rep_first_M,he,ep]
  rfl

open ReadDispatch (requests selected_left kind_model sort_model)
open Linked (job_left job_right)

theorem schedule_guard (d C : M) : Done (flagged Z d O C) ∧ answer (flagged Z d O C) = guarded d C := by
  apply Paths.finish
  unfold historical requests
  apply selected_left (by rw [kind_model,flagged,rawAsk,fstPair])
  apply selected_left (by rw [sort_model,flagged,rawAsk,sndPair,fstPair])
  refine pure_all_M ?_
  erw [nat_guard]
  all_goals
    simp only [Rep.Need_roof,Rep.Need_d,Rep.Need_good,Rep.fieldsNeed,Rep.first,Rep.second,
      job_left,job_right,Closing.answer_val,flagged,rawAsk,fstPair,sndPair]


end Base

theorem guard_checked (h : Rules P R) (k : Checked R) (r : Route R t C d b b)
    (neg : memM (sNegM (guard t b)) C = O) :
    Done (flagged t d O C) ∧ treeCheckM (answer (flagged t d O C)) C = O := by
  by_cases e : t = Z
  · subst t
    rw [Numeric.guard,condZ] at neg
    obtain ⟨fin,out⟩ := Base.schedule_guard d C
    refine ⟨fin,?_⟩
    rw [out,Base.guarded,r.2,sndPair]
    have a := Base.gives h d C (Base.supply (F (G (G (expose d)))) b (Base.roof d C)) r.1
    rw [r.2,sndPair] at a
    exact a.2.2 (a.2.1.2.1.ok h.digits (keeps_self _) (r.stable h).2 (a.1.mem neg))
  rw [← pos e] at r neg ⊢
  rw [Numeric.guard,condS] at neg
  exact Upper.successorFlag O h _ d C (k.travel _ _ _ _ _ _ _ _) (k.travel _ _ _ _ _ _ _ _) r.1
    (by rw [r.2,fstPair,sndPair]; exact neg)

#print axioms Base.schedule_guard
#print axioms guard_checked
end StockSponsor.PRA.Delayed.Paths
