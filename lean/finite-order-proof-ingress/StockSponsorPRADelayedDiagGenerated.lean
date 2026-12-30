import StockSponsorPRADelayedDiagBytes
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
open ExtFormulaSource (termVar iffWord coreWord)
open Covariance (digit_form set_form)

open RichGentzen (E Br)
open Z3Source (SortTy)
variable {g : X → SortTy} {i : X → Nat} {m n : X → E} {c : X → Br}

open ExtShell (shell afterX afterY rightFM)
open ExtFullWord (actualChild)
open ExtBoundPR (rep_bound)
open ExtDiagonalInput (actualSolve)

def generated (s C : M) :=
  let j := S s
  let x := ePM j (brRoofM C)
  let yy := inner s x
  let gx := eqAt j x x
  let D := afterX j yy gx C
  let y := ePM j (brRoofM D)
  let gy := eqAt j y y
  let dg := eAllM s (matrix s x y)
  let eq := eqAt j x y
  shell j (outer s) yy gx gy dg eq C (actualChild j yy gx gy dg eq C)

theorem yy_eval (s n : M) :
    plugM (ePM (S s) n) O (inner s (slot 1)) = inner s (ePM (S s) n) := by
  let x := ePM (S s) n
  unfold inner
  rw [plug_arr]
  erw [plug_guard_below _ _ Z,core_plug s (opens_hit x O (lift_p ..)) (opens_slot x O Z (leR _))]
  rfl

theorem make_eval {l : X → Static.Scope} (scope : Rep u l) (elem : Rep u g) (roof : Rep u c) (z : M) :
    at1 (Rep.Provider_ext scope elem roof).out.pr z =
      generated (at1 elem.out.pr z) (at1 roof.out.pr z) := by
  rw [← Static.ExtStencil.samePR]
  unfold Static.ExtStencil.emit
  have raw : at1 (((scope.Scope_bind elem.sortSet).Scope_bind elem.sortSet).Scope_expression
      elem.StockBucketTheoryKits_extCore).out.pr z = core (at1 elem.out.pr z) (slot 1) (slot 0) := by
    rw [Covariance.expression,bind_eval,bind_eval,ExtWire.sortSet,core_eval,rendered]
  have yy : at1 ((elem.sortSet.level.E_p roof.RichGentzen_bound).E_plug (Rep.K 1)
      ((elem.sortSet.E_guard (Rep.K 0).E_slot).E_arr
        (((scope.Scope_bind elem.sortSet).Scope_bind elem.sortSet).Scope_expression
          elem.StockBucketTheoryKits_extCore))).out.pr z =
        inner (at1 elem.out.pr z) (ePM (S (at1 elem.out.pr z)) (brRoofM (at1 roof.out.pr z))) := by
    rw [Rep_E_plug_M,Rep_E_p_M,ExtWire.level,ExtWire.sortSet,rep_bound,Rep_K_M,lit_one,
      arr_rep,guard_rep,ExtWire.sortSet,slot_eval,Rep_K_M,raw]
    exact yy_eval _ _
  simp only [ExtWire.fresh,ExtWire.impF,ExtWire.level,ExtWire.sortSet,rep_bound,ExtWire.rightF,
    arr_rep,Rep_E_all_M,Rep_E_p_M,Rep_Signed_neg_M,Rep_cons_M,actualSolve,yy,raw,
    guard_rep,slot_eval,Rep_K_M,diagonal_eval,eq_eval_rep,condS,Numeric.guard]
  unfold generated outer inner Numeric.guard
  simp only [condS]
  rfl

theorem generated_ok (h : Rules P R) (k : Checked R) (s C : M)
    (own : memM (sNegM (eAllM (S s) (outer s))) C = O) :
    treeCheckM (generated s C) C = O := by
  apply ExtShell.shellOwned own
  · exact first s _ ⟨safe_p ..,lift_p ..⟩
  · exact second s _ _ ⟨safe_p ..,lift_p ..⟩ ⟨safe_p ..,lift_p ..⟩
  exact child h k _ _ _ _ _ _ _ rfl rfl rfl rfl rfl

#print axioms make_eval
#print axioms generated_ok
end Diag
end StockSponsor.PRA.Delayed.Paths
