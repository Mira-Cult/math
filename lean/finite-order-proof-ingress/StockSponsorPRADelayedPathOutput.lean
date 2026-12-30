import StockSponsorPRADelayedPathExpose
/-!
**Search terms** · EqSubst | historical Relate | natural equality | nonlegacy exposure | term support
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

namespace Base
open StockRawAppend (app app_cons app_zero)
open Linked (complete complete_eval bit_eval tree tree_eval)
open Linked.ReadNat (front old old_word old_eval)
open Static.Relate (View Aid)
open RichGentzen (E Br)
variable {a b : X → E} {c : X → Br} {rev : X → Bool}

noncomputable def supply (v x C : M) :=
  if G (G v) = Z then old (F v) (F (G v)) x C
  else tree (Aperture.PRA.P (G (G v))) C

theorem supply_eval {v : X → Aid} (p : Rep u v) (k : Rep u b) (c : Rep u c) (z : M) :
    at1 (p.Relate_supply k c).out.pr z = supply (at1 p.out.pr z) (at1 k.out.pr z) (at1 c.out.pr z) := by
  change at1 (p.second.second.isSome.ifBit
    ((p.second.second.getD Rep.Term_zero).Numerals_number c)
    (p.first.Relate_useOld p.second.first k c)).out.pr z = _
  rw [bit_eval,old_eval,tree_eval]
  unfold Rep.isSome
  rw [Calc_change_M,Calc_pick_M,Calc_K_M,Calc_K_M]
  simp only [Rep_first_M,Rep_second_M,lit_zero,lit_one,supply]
  split
  · rw [ite_eq_left rfl]
  rename_i e
  rw [ite_eq_right oneNeZero,getD_val _ _ _ _ (by rw [Rep_second_M,Rep_second_M,pos e])]

noncomputable def tailTree (x y H v : M) :=
  let n := isNat x
  let m := isNat y
  let e := eEqM x y
  trAndFM n (eConjM m e) (supply (F v) x (consN (sNegM n) H))
    (trAndFM m e (supply (F (G v)) y (consN (sNegM m)
      (consN (sNegM (eConjM m e)) H))) (trClashEM (G (G v))))

theorem finish_eval {v : X → View} (g : Rep u rev) (p : Rep u a) (q : Rep u b)
    (c : Rep u c) (r : Rep u v) (z : M)
    (hg : at1 g.out.pr z = Z) :
    at1 (g.Relate_finish p q c r).out.pr z = tailTree (at1 p.out.pr z)
      (at1 q.out.pr z) (at1 c.out.pr z) (at1 r.out.pr z) := by
  let n := p.E_number
  let m := q.E_number
  let e := p.E_eq q
  let a := r.first.Relate_supply p (n.Signed_neg.cons c)
  let b := r.second.first.Relate_supply q (m.Signed_neg.cons ((m.E_conj e).Signed_neg.cons c))
  change at1 (g.ifBit (r.second.first.Relate_supply q c)
    (n.Tree_andF (m.E_conj e) a (m.Tree_andF e b r.second.second.Tree_clashE))).out.pr z = _
  unfold a b e m n
  rw [bit_eval,hg,ite_eq_left rfl,Closing.Tree_andF_val,Closing.Tree_andF_val,
    supply_eval,supply_eval]
  simp only [Closing.Tree_clashE_val,Rep_second_M,Rep_first_M,Rep_cons_M,Rep_Signed_neg_M,
    Rep_E_conj_M,Rep_E_eq_M,isNat_eval]
  rfl

def roof (d C : M) := app (G (F (expose d))) C
noncomputable def output (d C : M) :=
  complete (F (expose d)) (tailTree (F (ends d)) (G (ends d)) (roof d C) (G (expose d)))

theorem nat_eval {d : X → D} {g : X → Bool} (l : Rep u rev) (f : Rep u g) (h : Rep u d)
    (c : Rep u c) (z : M) (hl : at1 l.out.pr z = Z) (hf : at1 f.out.pr z = Z) :
    at1 (l.Relate_nat f h c).out.pr z = output (at1 h.out.pr z) (at1 c.out.pr z) := by
  have he : at1 (h.Relate_showNat l).out.pr z = expose (at1 h.out.pr z) := by
    rw [Rep.Relate_showNat,Static.DRec.applyAt,Rep_ofCode_M,Rep_pair_M,hl]; rfl
  have ep : at1 h.D_ends.out.pr z = ends (at1 h.out.pr z) := by
    rw [Rep.D_ends,Static.DRec.applyAt,Rep_ofCode_M,Rep_pair_M,Rep_K_M,lit_zero]; rfl
  unfold Rep.Relate_nat
  dsimp only
  rw [complete_eval,finish_eval _ _ _ _ _ z hf]
  simp only [Rep_append_M,Rep_second_M,Rep_first_M,he,ep]
  rfl

open ReadDispatch (requests selected_left kind_model sort_model)
open Linked (job_left job_right)

theorem schedule (d C : M) : Done (ask Z d C) ∧ answer (ask Z d C) = output d C := by
  apply Paths.finish
  unfold historical requests
  apply selected_left (by rw [kind_model,ask,rawAsk,fstPair])
  apply selected_left (by rw [sort_model,ask,rawAsk,sndPair,fstPair])
  refine pure_all_M ?_
  erw [nat_eval]
  all_goals
    simp only [Rep.Need_roof,Rep.Need_d,Rep.Need_good,Rep.fieldsNeed,Rep.first,Rep.second,
      job_left,job_right,Closing.answer_val,ask,rawAsk,fstPair,sndPair]

#print axioms supply_eval
#print axioms schedule
end Base
end StockSponsor.PRA.Delayed.Paths
