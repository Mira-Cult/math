import StockSponsorPRADelayedDiagMove
import StockSponsorPRADelayedExtFullWord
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

theorem checked (h : Rules P R) (k : Checked R) (hx : Stable x) (hy : Stable y)
    (self : memM (sPosM (eqAt (S t) x x)) C = O)
    (main : memM (sPosM (eAllM t (matrix t x y))) C = O)
    (neg : memM (sNegM (eqAt (S t) x y)) C = O) :
    Done (ask (S t) (node2M 4 x y) C) ∧
    treeCheckM (answer (ask (S t) (node2M 4 x y) C)) C = O := by
  apply Upper.byMoves Z h t (node2M 4 x y) C
  · rw [ends_diag,fstPair]; exact hx
  · rw [ends_diag,sndPair]; exact hy
  · intro w keep link arg
    rw [ends_diag,fstPair,sndPair] at arg ⊢
    exact travel_diag h k link hx hy (keep.mem self) (keep.mem main) arg _
  · intro w keep link arg
    rw [ends_diag,fstPair,sndPair] at arg ⊢
    exact travel_diag h k link hx hy (keep.mem self) (keep.mem main) arg _
  rw [ends_diag,fstPair,sndPair]; exact neg

open ExtShell (afterX afterY rightFM)
open ExtFullWord (actualChild)

theorem child (h : Rules P R) (k : Checked R) (s yy gx gy dg eq C : M)
    (X : x = ePM (S s) (brRoofM C))
    (Y : y = ePM (S s) (brRoofM (afterX (S s) yy gx C)))
    (g : gx = eqAt (S s) x x)
    (m : dg = eAllM s (matrix s x y))
    (e : eq = eqAt (S s) x y) :
    treeCheckM (actualChild (S s) yy gx gy dg eq C)
      (rightFM dg eq (afterY gy dg eq (afterX (S s) yy gx C))) = O := by
  let H := rightFM dg eq (afterY gy dg eq (afterX (S s) yy gx C))
  have hx : Stable x := by rw [X]; exact ⟨safe_p ..,lift_p ..⟩
  have hy : Stable y := by rw [Y]; exact ⟨safe_p ..,lift_p ..⟩
  obtain ⟨done,ok⟩ := checked (C:=H) h k hx hy
    (by rw [← g]; iterate 10 apply memM_cons_tail
        exact inside ..)
    (by rw [← m]; exact memM_cons_tail (inside ..))
    (by rw [← e]; exact inside ..)
  unfold actualChild
  dsimp only
  rw [← X,← Y]
  erw [padded done (by rw [rank_ask]; exact budget_ask ..)]
  exact ok

#print axioms checked
#print axioms child
end Diag
end StockSponsor.PRA.Delayed.Paths
