import StockSponsorPRADelayedReadValues

/-!
**Search terms** · openAsk | openPart | recursive child frame | signed link job
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Linked
open Aperture.Bridge (PR)
open Aperture.PRA
open StockIndexedUnifiedPRScaffold (lookupPR dropPR tailPR)
open StockModelOrderedCat (size len_map)
open StockModelEmptyGuardRoster (binary_m)
open StockWordFields (nth)
open StockIndexedSourcePRScope (natPR)
open Static (Rep)
open RichGentzen (E Br Line)
open Z3Source (Ctx SortTy NumTm Tm)
open StockNatMatrixCov (NumPlan NatPair)
open Numeric (readName describePR)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {l : X → Static.Scope} {c : X → Ctx}
variable {t : X → NumTm} {h : X → Tm} {a : X → E} {s : X → SortTy} {C : X → Br}
variable {plan : X → NumPlan} {np : X → NatPair}

open Static.Occurrence (target inferAt)
open StockD4SourceRoofFactor (neg_cons)
open StockD4NominalSourceLegal (nominalScope)
open Closing (inside)
open StockModelCutInference (seqM)
open StockD4OldRootSigned (rootG)

open Static.Provider (make0 make1 make2 make3 make4)
open StockModelSourceSetRefl (rule varCode)
open RelateCodeModel.ReadRank (askJob)
open Static (tick period)
open Static.Relate (clauses)
open Numeric (eqAt)

open Numeric

open Static.Relate (Link)
open RichGentzen (Tree)
variable {b y w : X → E} {rev : X → Bool} {p : X → Tree} {v : X → Link}

theorem iffBody_eval (h : Rep u w) (i : Rep u a) (k : Rep u y) (j : Rep u b) (x : M) :
    at1 (h.Relate_iffBody i k j).out.pr x =
      iffM (eApM (at1 h.out.pr x) (at1 i.out.pr x)) (eApM (at1 k.out.pr x) (at1 j.out.pr x)) := by
  let A := h.E_ap i
  let B := k.E_ap j
  change at1 ((A.E_arr B).E_conj (B.E_arr A)).out.pr x = _
  unfold A B
  simp only [Rep_E_conj_M,arr_rep,Rep_E_ap_M]
  rfl

theorem readAt_eval (g : Rep u s) (h : Rep u w) (k : Rep u y) (l : Rep u v) (x : M) :
    at1 (g.Relate_openAt h k l).out.pr x =
      readAt (at1 g.out.pr x) (at1 h.out.pr x) (at1 k.out.pr x)
        (at1 l.Link_a.out.pr x) (at1 l.Link_b.out.pr x) (at1 l.Link_roof.out.pr x) := by
  unfold Rep.Relate_openAt
  simp only [id,Rep_cons_M,Rep_Signed_pos_M,arr_rep,eq_eval_rep,iffBody_eval,
    Rep_E_all_M,level_val,Rep_E_plug_M,Rep_K_M,rel_eval]
  rfl

theorem readAsk_eval (g : Rep u s) (h : Rep u w) (k : Rep u y) (l : Rep u v) (x : M) :
    at1 (g.Relate_openAsk h k l).out.pr x =
      pairN (at1 l.Link_q.out.pr x) (pairN Z
        (readRoof (at1 g.out.pr x) (at1 h.out.pr x) (at1 k.out.pr x)
          (at1 l.Link_a.out.pr x) (at1 l.Link_b.out.pr x) (at1 l.Link_roof.out.pr x))) := by
  let e := g.E_equality l.Link_a l.Link_b
  let i := h.Relate_iffBody l.Link_a k l.Link_b
  let D := g.Relate_openAt h k l
  change at1 (l.Link_q.pair ((Rep.K 0).pair
    (e.Signed_neg.cons ((e.E_conj i.E_neg).Signed_neg.cons D)))).out.pr x = _
  unfold e i D
  simp only [Rep_pair_M,Rep_K_M,Rep_cons_M,Rep_Signed_neg_M,Rep_E_conj_M,Rep_E_neg_M,
    eq_eval_rep,iffBody_eval,readAt_eval]
  rfl

theorem readPart_eval (g : Rep u s) (h : Rep u w) (k : Rep u y) (l : Rep u v)
    (t : Rep u p) (x : M) :
    at1 (g.Relate_openPart h k l t).out.pr x =
      openPartM (at1 g.out.pr x) (at1 h.out.pr x) (at1 k.out.pr x)
        (at1 l.Link_a.out.pr x) (at1 l.Link_b.out.pr x) (at1 l.Link_rev.out.pr x)
        (at1 l.Link_roof.out.pr x) (at1 t.out.pr x) := by
  unfold Rep.Relate_openPart
  simp only [id,Rep_pair_M,Rep_cons_M,cap_allT,Rep_E_all_M,level_val,Rep_E_plug_M,
    Rep_K_M,rel_eval,Rep_first_M,Rep_second_M,useIff_eval,eq_eval_rep,readAt_eval]
  rfl

#print axioms readAsk_eval
#print axioms readPart_eval
end StockSponsor.PRA.Delayed.Linked
