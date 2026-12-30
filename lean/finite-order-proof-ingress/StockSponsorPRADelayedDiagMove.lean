import StockSponsorPRADelayedDiagRun
import StockSponsorPRADelayedDiagCheck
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

theorem ends_diag (x y : M) : ends (node2M 4 x y) = pairN x y := by
  refine DRecWire.noCalls endRules _ _ (i:=4) ?_ rfl ?_
  · rw [fstPair,node2M,headCons]
  refine pure_all_M ?_
  erw [Rep_pair_M,Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,
    fieldM_node2_1,fieldM_node2_2]

theorem open_step (h : Rules P R) (k : Checked R) (link : Route R t C q a b) (hx : Stable x)
    (main : memM (sPosM (eqAt (S t) x x)) C = O)
    (arg : memM (sPosM (fromAtom x x a b rev)) C = O) (T : M) :
    Done (openJob t x a b q C) ∧ Delivers C (toAtom x x a b rev) (openVal t x a b q rev C) T := by
  have ext : Keeps C (readRoof t x x a b C) :=
    ((((keeps_self C).push _).push _).push _).push _
  obtain ⟨done,ok⟩ := k.eq (link.weaken h ext) (inside ..)
  obtain ⟨ha,hb⟩ := link.stable h
  exact ⟨done,delivers_read _ _ _ _ _ _ _ _ _ hx hx ha hb main ok arg⟩

theorem point_step (h : Rules P R) (k : Checked R) (link : Route R t C q a b) (hx : Stable x) (hy : Stable y)
    (main : memM (sPosM (eAllM t (matrix t x y))) C = O)
    (arg : memM (sPosM (fromAtom x y b b rev)) C = O) (T : M) :
    Done (pointJob t x y b q C) ∧ Delivers C (toAtom x y b b rev) (pointVal t x y b q rev C) T := by
  have ext : Keeps C (pointRoof t x y b C) :=
    (((keeps_self C).push _).push _).push _
  obtain ⟨done,ok⟩ := guard_checked h k ((link.there h).weaken h ext) (inside ..)
  exact ⟨done,delivers_point _ _ _ _ _ _ _ _ hx hy (link.stable h).2 main ok arg⟩

theorem travel_diag (h : Rules P R) (k : Checked R) (link : Route R t C q a b)
    (hx : Stable x) (hy : Stable y) (self : memM (sPosM (eqAt (S t) x x)) C = O)
    (main : memM (sPosM (eAllM t (matrix t x y))) C = O)
    (arg : memM (sPosM (fromAtom x y a b rev)) C = O) (T : M) :
    Done (move t (node2M 4 x y) a b q rev C) ∧
    Delivers C (toAtom x y a b rev) (answer (move t (node2M 4 x y) a b q rev C)) T := by
  by_cases dir : rev = Z
  · rw [fromAtom,ite_eq_left dir] at arg
    obtain ⟨fin,p⟩ := open_step (rev:=rev) h k link hx self (by rw [fromAtom,ite_eq_left dir]; exact arg)
      (complete (pointVal t x y b q rev (G (openVal t x a b q rev C))) T)
    have next := p.2.1
    rw [toAtom,ite_eq_left dir] at next
    obtain ⟨done,u⟩ := point_step (rev:=rev) h k (link.weaken h p.1) hx hy (p.1.mem main)
      (by rw [fromAtom,ite_eq_left dir]; exact next) T
    obtain ⟨all,e⟩ := forward_run _ _ _ _ _ _ _ _ dir fin done
    rw [e,toAtom,ite_eq_left dir]
    rw [toAtom,ite_eq_left dir] at u
    exact ⟨all,stitch p u⟩
  rw [fromAtom,ite_eq_right dir] at arg
  obtain ⟨fin,p⟩ := point_step (rev:=rev) h k link hx hy main (by rw [fromAtom,ite_eq_right dir]; exact arg)
    (complete (openVal t x a b q rev (G (pointVal t x y b q rev C))) T)
  have next := p.2.1
  rw [toAtom,ite_eq_right dir] at next
  obtain ⟨done,u⟩ := open_step (rev:=rev) h k (link.weaken h p.1) hx (p.1.mem self)
    (by rw [fromAtom,ite_eq_right dir]; exact next) T
  obtain ⟨all,e⟩ := reverse_run _ _ _ _ _ _ _ _ dir fin done
  rw [e,toAtom,ite_eq_right dir]
  rw [toAtom,ite_eq_right dir] at u
  exact ⟨all,stitch p u⟩

#print axioms ends_diag
#print axioms travel_diag
end Diag
end StockSponsor.PRA.Delayed.Paths
