import StockSponsorPRADelayedDiagChild
import StockSponsorPRADelayedExtFormulaSource
import StockSponsorPRADelayedExtOriginal
import StockSponsorPRADelayedAfterSubstitution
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

def core (s x y : M) := arrM (eAllM s (matrix s x y)) (eqAt (S s) x y)
def inner (s x : M) := arrM (Numeric.guard (S s) (slot 0)) (core s x (slot 0))
def outer (s : M) := arrM (Numeric.guard (S s) (slot 0)) (eAllM (S s) (inner s (slot 1)))

theorem current (s b : M) : term (termVar s) (bindScope s b) = slot 0 := by
  unfold termVar
  by_cases z : s = Z
  · rw [z,condZ,digit_form,num_var,bind_zero]; rfl
  rw [condNZ z,set_form,pos z,bind_zero]; rfl

theorem rendered (s b : M) :
    render (coreWord s) (bindScope (S s) (bindScope (S s) b)) = core s (slot 1) (slot 0) := by
  have ne : s ≠ S s := by
    intro e
    apply notLT s
    change S s ≤ₚ s
    conv => rhs; rw [e]
    exact leR _
  simp only [coreWord,iffWord,render_imp,render_forall,render_and,render_mem,render_equal,current,
    set_form,bind_ne _ _ _ _ ne,O,bind_succ,bind_zero,core,matrix,slot,lift_slot]
  rfl

theorem core_plug {v d x x' y y' : M} (s : M) (p : Opens v d x x') (q : Opens v d y y') :
    plugM v d (core s x y) = core s x' y' := by
  have keep : plugM v (S d) (slot 0) = slot 0 :=
    (opens_slot v (S d) Z (leSucc (leZ _))).1
  rw [core,core,plug_arr,p.equal q,plug_all,matrix,matrix,plug_arr,plug_guard_below,
    plug_iff,plug_ap,plug_ap,p.2.1,q.2.1,keep]

theorem first (s x : M) (hx : Stable x) :
    plugM x Z (outer s) = arrM (eqAt (S s) x x) (eAllM (S s) (inner s x)) := by
  rw [outer,plug_arr,open_guard _ _ hx.2,Numeric.guard,condS,plug_all,inner,inner,plug_arr,
    plug_guard_below]
  exact congrArg (fun a => arrM (eqAt (S s) x x)
    (eAllM (S s) (arrM (Numeric.guard (S s) (slot 0)) a)))
      (core_plug s (opens_hit x O hx.2) (opens_slot x O Z (leR _)))

theorem second (s x y : M) (hx : Stable x) (hy : Stable y) :
    plugM y Z (inner s x) = arrM (eqAt (S s) y y) (core s x y) := by
  have p : Opens y Z x x := by
    unfold Opens liftTwice
    simp only [hx.2,hx.1.plug,(hx.1.mono (leZ (S Z))).plug,(hx.1.mono (leZ (S (S Z)))).plug,and_self]
  rw [inner,plug_arr,open_guard _ _ hy.2,Numeric.guard,condS]
  exact congrArg (arrM (eqAt (S s) y y)) (core_plug s p (opens_hit y Z hy.2))

#print axioms rendered
#print axioms first
#print axioms second
end Diag
end StockSponsor.PRA.Delayed.Paths
