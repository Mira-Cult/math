import StockSponsorPRADelayedMatrixEx

/-!
**Search terms** · EqSubst | Matrix quantifier | signed frame inheritance | universal and existential openings
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.Bridge (PR)
open Aperture.PRA
open Aperture.Code (inc)
open Static (Rep Branch)
open Static.Matrix (rules View)
open StockD4BotRender (entryTag)
open Z3Source (Fm SortTy Tm)
open RichGentzen (E Br Tree)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {v : X → View} {f : X → Fm} {c : X → Br}

open Static (Task Clause Calc)
open StockNatMatrixCov (Cell)
open Static.Matrix (Slot)
open StockIndexedUnifiedPRRawPaintRows (mapVec)

open Numeric (held)
open StockModelOrderedCat (size)
open StockModelEmptyGuardRoster (binary_m)
variable {s : X → SortTy} {a : X → E} {i : X → Nat}

open Numeric (bindScope guard slot guard_rep bind_eval level_val slot_eval)
open Linked (rightF rightT impF applyT rightF_eval rightT_eval impF_eval)
open Closing (proof)

open Closing (check_fresh bound_ok param_ok check_inst inside check_deny check_affirm
  check_split check_offer)
open Numeric (plug_arr plug_neg plug_conj open_guard lift_p render_forall render_exists)

def Signed (x y C : M) := memM (sPosM x) C = O ∧ memM (sNegM y) C = O
def Own (f v C : M) := Signed (render f (lscope v)) (render f (rscope v)) C

theorem guard_id (s n D : M) (pos : memM (sPosM (guard s (ePM s n))) D = O)
    (neg : memM (sNegM (guard s (ePM s n))) D = O) :
    treeCheckM (proof (guard s (ePM s n)) Z D) D = O := by
  obtain ⟨j,a,h,f,g⟩ := Closing.guard_shape s s n
  rw [h] at pos neg ⊢
  exact Linked.ReadNat.identity_ok (Numeric.Safe.all f j) (Closing.form_12 _ _ g) pos neg

def SubOwn (s f v w H : M) := Signed (plugM w Z (argL s f v)) (plugM w Z (argR s f v)) H

theorem all_check (s f v C t : M) (own : Own (node2M 7 s f) v C)
    (child : let H := allFrame s f v C
             SubOwn s f v (issued s C) H → treeCheckM t H = O) :
    treeCheckM (allTree s f v C t) C = O := by
  obtain ⟨p,n⟩ := own
  rw [render_forall] at p n
  apply check_fresh n (bound_ok n)
  rw [plug_arr,open_guard _ _ (lift_p ..)]
  apply Linked.right_ok _ _ _ _ (inside ..)
  apply check_inst _ (param_ok ..)
  · rw [plug_arr,open_guard _ _ (lift_p ..)]
    apply Linked.use_imp (inside ..)
    · apply guard_id _ _ _ _ (inside ..)
      iterate 4 apply memM_cons_tail
      exact inside ..
    apply child
    refine ⟨inside ..,?_⟩
    iterate 4 apply memM_cons_tail
    exact inside ..
  · iterate 5 apply memM_cons_tail
    exact p

theorem ex_check (s f v C t : M) (own : Own (node2M 8 s f) v C)
    (child : let H := exFrame s f v C
             SubOwn s f v (issued s (negLeft s f v C)) H → treeCheckM t H = O) :
    treeCheckM (exTree s f v C t) C = O := by
  obtain ⟨p,n⟩ := own
  rw [render_exists] at p n
  apply check_deny p
  apply check_fresh (inside ..) (bound_ok (inside ..))
  rw [plug_neg,plug_conj,open_guard _ _ (lift_p ..)]
  apply check_affirm (inside ..)
  apply check_split (inside ..)
  apply check_affirm _
  · apply check_inst (inside ..) (param_ok ..)
    rw [plug_neg,plug_conj,open_guard _ _ (lift_p ..)]
    apply check_deny (inside ..)
    apply check_offer (inside ..)
    · apply guard_id _ _ _ _ (inside ..)
      iterate 4 apply memM_cons_tail
      exact inside ..
    apply child
    refine ⟨?_,inside ..⟩
    iterate 5 apply memM_cons_tail
    exact inside ..
  · iterate 5 apply memM_cons_tail
    exact n

#print axioms all_check
#print axioms ex_check
end StockSponsor.PRA.Delayed.Covariance
