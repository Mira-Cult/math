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
open Linked (relMatrix open_relation useIffM methodM rightT complete_pair apply_cons apply_nil wrap_allT wrap_notT
  wrap_andF wrap_notF wrap_andT use_imp)
open Closing (check_inst check_split check_clash)

theorem delivers_point (s x y b rev D p T : M) (hx : Stable x) (hy : Stable y)
    (hb : Stable b)
    (main : memM (sPosM (eAllM s (matrix s x y))) D = O)
    (child : treeCheckM p (pointRoof s x y b D) = O)
    (arg : memM (sPosM (fromAtom x y b b rev)) D = O) :
    Delivers D (toAtom x y b b rev) (part s x y b rev D p) T := by
  have aux : Keeps D (G (part s x y b rev D p)) ∧
      memM (sPosM (toAtom x y b b rev)) (G (part s x y b rev D p)) = O := by
    by_cases h : rev = Z <;>
      simp only [part,useIffM,methodM,toAtom,atPoint,rightT,sndPair,h,ite_true,ite_false] <;>
      constructor
    all_goals first | exact inside .. | repeat first | apply Keeps.push | exact keeps_self _
  refine ⟨aux.1,aux.2,?_⟩
  intro ok
  unfold fromAtom at arg
  unfold part useIffM at ok ⊢
  simp only [sndPair] at ok
  simp only [fstPair,complete_pair,apply_cons,wrap_allT,wrap_notT,wrap_andF,wrap_notF,wrap_andT]
  apply check_inst main ((termOkM_iff ..).mpr hb.1)
  rw [open_matrix _ _ _ _ hx hy hb]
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

#print axioms delivers_point
end Diag
end StockSponsor.PRA.Delayed.Paths
