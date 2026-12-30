import StockSponsorPRADelayedDiagScope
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

theorem variable_eval (p : Rep u g) (z : M) :
    at1 p.Tm_var0.out.pr z = termVar (at1 p.out.pr z) := by
  unfold Rep.Tm_var0 Rep.ifSort Rep.pick
  rw [Rep_change_M,Calc_change_M,Calc_pick_M,Rep.sortNat,Calc_K_M,lit_zero]
  unfold Rep.Tm_num Rep.NumTm_var Rep.Tm_setVar Rep.Static_below
  simp only [Calc_change_M,args1_M,args2_M,Rep_K_M,Calc_minus_M,Calc_K_M,lit_zero,lit_one]
  unfold termVar
  split
  · rename_i e; rw [e,condZ]
  · rename_i e; rw [condNZ e,O,subS,subZ]

theorem core_eval (p : Rep u g) (z : M) :
    at1 p.StockBucketTheoryKits_extCore.out.pr z = coreWord (at1 p.out.pr z) := by
  let x := p.Tm_setVar (Rep.K 1)
  let y := p.Tm_setVar (Rep.K 0)
  let a := p.Fm_mem p.Tm_var0 x
  let b := p.Fm_mem p.Tm_var0 y
  change at1 ((p.Fm_all ((a.Fm_imp b).Fm_and (b.Fm_imp a))).Fm_imp (p.sortSet.Fm_eq x y)).out.pr z = _
  unfold a b x y Rep.Fm_all Rep.Fm_and Rep.Fm_imp Rep.Fm_eq Rep.Fm_mem Rep.Tm_setVar
  simp only [Calc_change_M,args2_M,args3_M,variable_eval,Rep_K_M,lit_zero,lit_one,ExtWire.sortSet]
  rfl

theorem diagonal_eval (p : Rep u g) (h : Rep u m) (k : Rep u n) (z : M) :
    at1 (p.StockSealedRelationTermSelf_diagonal h k).out.pr z =
      eAllM (at1 p.out.pr z) (matrix (at1 p.out.pr z) (at1 h.out.pr z) (at1 k.out.pr z)) := by
  unfold Rep.StockSealedRelationTermSelf_diagonal
  simp only [id,Rep_E_all_M,ExtWire.level,arr_rep,guard_rep,iff_eval,Rep_E_ap_M,up_eval,
    slot_eval,Rep_K_M]
  rfl

#print axioms core_eval
#print axioms diagonal_eval
end Diag
end StockSponsor.PRA.Delayed.Paths
