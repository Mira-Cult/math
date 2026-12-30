import StockSponsorPRADelayedPathGuard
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
open Linked
open RichGentzen (E Tree)
variable {w y : X → E} {p : X → Tree}

def matrix (s x y : M) :=
  arrM (Numeric.guard s (slot 0)) (iffM (eApM (liftSlot x) (slot 0)) (eApM (liftSlot y) (slot 0)))

def atPoint (s x y b D : M) :=
  consN (sPosM (arrM (Numeric.guard s b) (iffM (eApM x b) (eApM y b)))) D

def pointRoof (s x y b D : M) :=
  let z := Numeric.guard s b
  let I := iffM (eApM x b) (eApM y b)
  consN (sNegM z) (consN (sNegM (eConjM z (eNegM I))) (atPoint s x y b D))

noncomputable def part (s x y b rev D p : M) :=
  let r := useIffM (Numeric.guard s b) x b y b rev (atPoint s x y b D) p
  pairN (consN (node3M 4 s (matrix s x y) b) (F r)) (G r)

theorem atPoint_eval (g : Rep u s) (h : Rep u w) (k : Rep u y) (l : Rep u v) (x : M) :
    at1 (g.Relate_pointAt h k l).out.pr x =
      atPoint (at1 g.out.pr x) (at1 h.out.pr x) (at1 k.out.pr x)
        (at1 l.Link_b.out.pr x) (at1 l.Link_roof.out.pr x) := by
  unfold Rep.Relate_pointAt
  simp only [id,Rep_cons_M,Rep_Signed_pos_M,arr_rep,guard_rep,iffBody_eval]
  rfl

theorem pointAsk_eval (g : Rep u s) (h : Rep u w) (k : Rep u y) (l : Rep u v) (x : M) :
    at1 (g.Relate_pointAsk h k l).out.pr x =
      pairN (at1 l.Link_q.out.pr x) (pairN O
        (pointRoof (at1 g.out.pr x) (at1 h.out.pr x) (at1 k.out.pr x)
          (at1 l.Link_b.out.pr x) (at1 l.Link_roof.out.pr x))) := by
  let e := g.E_guard l.Link_b
  let i := h.Relate_iffBody l.Link_b k l.Link_b
  let D := g.Relate_pointAt h k l
  change at1 (l.Link_q.pair ((Rep.K 1).pair
    (e.Signed_neg.cons ((e.E_conj i.E_neg).Signed_neg.cons D)))).out.pr x = _
  unfold e i D
  simp only [Rep_pair_M,Rep_K_M,Rep_cons_M,Rep_Signed_neg_M,Rep_E_conj_M,Rep_E_neg_M,
    guard_rep,iffBody_eval,atPoint_eval]
  rfl

theorem open_matrix (s x y b : M) (hx : Stable x) (hy : Stable y) (hb : Stable b) :
    plugM b Z (matrix s x y) =
      arrM (Numeric.guard s b) (iffM (eApM x b) (eApM y b)) := by
  rw [matrix,hx.2,hy.2,plug_arr,open_guard _ _ hb.2,plug_iff,plug_ap,plug_ap,hx.1.plug,hy.1.plug]
  erw [slot_self b 0]

theorem iff_eval (h : Rep u w) (k : Rep u y) (x : M) :
    at1 (h.E_iff k).out.pr x = iffM (at1 h.out.pr x) (at1 k.out.pr x) := by
  change at1 ((h.E_arr k).E_conj (k.E_arr h)).out.pr x = _
  rw [Rep_E_conj_M,arr_rep,arr_rep]
  rfl

theorem pointPart_eval (g : Rep u s) (h : Rep u w) (k : Rep u y) (l : Rep u v)
    (t : Rep u p) (x : M) :
    at1 (g.Relate_pointPart h k l t).out.pr x =
      part (at1 g.out.pr x) (at1 h.out.pr x) (at1 k.out.pr x)
        (at1 l.Link_b.out.pr x) (at1 l.Link_rev.out.pr x)
        (at1 l.Link_roof.out.pr x) (at1 t.out.pr x) := by
  unfold Rep.Relate_pointPart
  simp only [id,Rep_pair_M,Rep_cons_M,cap_allT,iff_eval,level_val,
    Rep_K_M,arr_rep,Rep_E_ap_M,up_eval,slot_eval,Rep_first_M,Rep_second_M,useIff_eval,guard_rep,atPoint_eval]
  rfl


#print axioms pointAsk_eval
#print axioms pointPart_eval
end Diag
end StockSponsor.PRA.Delayed.Paths
